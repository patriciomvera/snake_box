import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (.fork (leaf 58638879653990817760051331) (leaf 7147429601283)) (.fork (leaf 20342374440963) (leaf 37935634227203))) (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 7231862348606289805445) (leaf 1105927)) (.fork (leaf 39033266823171) (leaf 39033669476355))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 92919001325701)))) (.fork (.fork (.fork (leaf 110511187370117) (leaf 92919001391241)) (.fork (leaf 110512261243017) (leaf 1138699))) (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (leaf 41234571812867))))) (.fork (.fork (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (.fork (leaf 1155085) (leaf 81000834017453136196747268)) (.fork (leaf 95118293082253) (leaf 95118293049477)))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 1171471)) (.fork (leaf 25840603766799) (leaf 96217938927759))) (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 44533509398543) (leaf 82208726765350394861289480))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 114910844690577) (leaf 6493974569610265067656))) (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)))) (.fork (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 14844950634499) (leaf 82814444134824463330082835))) (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 98416291111043) (leaf 116008477155459))))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 116008879808643) (leaf 7748434236364146507923))) (.fork (.fork (leaf 1220629) (leaf 29138736029715)) (.fork (leaf 46732801122323) (leaf 29138736029701)))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 83418980732527781374738436)) (.fork (leaf 86321931657363) (leaf 99516339626131))) (.fork (.fork (leaf 117108525670547) (leaf 86321931657349)) (.fork (leaf 99516339658901) (leaf 117108525703317))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 99516339626117) (leaf 117108525670533))) (.fork (.fork (leaf 117110136348821) (leaf 1237015)) (.fork (leaf 47830836371475) (leaf 84023517546404981246148614)))) (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301523)) (.fork (leaf 100615582834835) (leaf 118207768879251))) (.fork (.fork (leaf 100615985504407) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118208171532435))))) (.fork (.fork (.fork (.fork (leaf 118209782210711) (leaf 7895918115861830975622)) (.fork (leaf 1253401) (leaf 84626873552489231146975240))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 88520954929301) (leaf 84122774184073)))) (.fork (.fork (.fork (leaf 119307280507029) (leaf 101715631349909)) (.fork (leaf 119307280490633) (leaf 119307817394313))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (.fork (leaf 85232590957988797898440714) (leaf 87421711769747)) (.fork (leaf 102815008792731) (leaf 120407194837147)))) (.fork (.fork (.fork (leaf 102814874558611) (leaf 120409073885339)) (.fork (leaf 102815008776339) (leaf 120407194820755))) (.fork (.fork (leaf 120409073901723) (leaf 120409073868947)) (.fork (leaf 1286173) (leaf 51129237069845))))) (.fork (.fork (.fork (.fork (leaf 88521223397517) (leaf 121506840682651)) (.fork (leaf 86322065875085) (leaf 121506572230805))) (.fork (.fork (leaf 121506572230797) (leaf 88521223348365)) (.fork (leaf 103914654638229) (leaf 121508719763613)))) (.fork (.fork (.fork (leaf 121508719730837) (leaf 6936696433977169445004)) (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732))) (.fork (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316)) (.fork (leaf 8117414157133615890572) (leaf 1302559))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52229017165839) (leaf 86440483642843358226989070)) (.fork (leaf 86441664234464075638292494) (leaf 86441664369572614550798358))) (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 86441664369572064459407374) (leaf 122608365609119)))) (.fork (.fork (.fork (leaf 122608365592719) (leaf 7010483411371519295630)) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))) (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (leaf 35736342749209))))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 35736342749201)) (.fork (leaf 53328528793617) (leaf 53330676293663))) (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (leaf 53330676293649)))) (.fork (.fork (.fork (leaf 88521357631641) (leaf 88521357631633)) (.fork (leaf 88521357598865) (leaf 88521223381137))) (.fork (.fork (leaf 8265006124671624741008) (leaf 1335331)) (.fork (leaf 23642117529603) (leaf 94019318472835))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 94019452690563)) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))) (.fork (.fork (leaf 1351717) (leaf 55528894275619)) (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)))) (.fork (.fork (.fork (leaf 95119098552483) (leaf 99517145063587)) (.fork (leaf 99517413499043) (leaf 99517413531813))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (leaf 125906229469349))))) (.fork (.fork (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (leaf 125906229436549))) (.fork (.fork (leaf 8412526040113556504708) (leaf 1368103)) (.fork (leaf 88859811120682653817520134) (leaf 96218610196643)))) (.fork (.fork (.fork (leaf 100616656707747) (leaf 100617059377319)) (.fork (leaf 127005338443943) (leaf 127005875314855))) (.fork (.fork (leaf 100617059360931) (leaf 127005875298467)) (.fork (leaf 127005875364007) (leaf 97318121824421))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128104447402149) (leaf 101716705222823)) (.fork (leaf 128104447402121) (leaf 101716705222821))) (.fork (.fork (leaf 128104447385737) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)))) (.fork (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (leaf 1400875))) (.fork (.fork (leaf 102816082665643) (leaf 102815948431523)) (.fork (leaf 129204227498147) (leaf 129205167038635))))) (.fork (.fork (.fork (.fork (leaf 102816082649251) (leaf 129205167055019)) (.fork (leaf 129205167022243) (leaf 8633859947400709554314))) (.fork (.fork (leaf 130304007577771) (leaf 95119232770189)) (.fork (leaf 130303739125925) (leaf 130303739125901)))) (.fork (.fork (.fork (leaf 97318390243469) (leaf 130304007577741)) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564))) (.fork (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (leaf 1433647))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 61026184060943) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 97318524510375) (leaf 131403384971431)))) (.fork (.fork (.fork (leaf 131403384971407) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 1450033) (leaf 35737416622097)) (.fork (leaf 62126769446959) (leaf 62125695688721))))) (.fork (.fork (.fork (.fork (leaf 62126769446929) (leaf 97318524526761)) (.fork (leaf 97318524526737) (leaf 97318524493969))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132503030833297) (leaf 63225475784739)))) (.fork (.fork (.fork (leaf 63225475784723) (leaf 133602945179827)) (.fork (leaf 133603213615283) (leaf 133602810945699))) (.fork (.fork (leaf 133602810945683) (leaf 133603213631667)) (.fork (leaf 133602945163427) (leaf 133602945163411))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 1482805) (leaf 93089501971846011145191444))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028))) (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 1499191) (leaf 93694038668630720082395158))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 105015777091751)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))) (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 101717107974313) (leaf 101717107974297))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136901614297269) (leaf 101717107875993)) (.fork (leaf 136901614297257) (leaf 136901614297241))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (leaf 136901614182553)))) (.fork (.fork (.fork (leaf 1531963) (leaf 94905178124558541550665770)) (.fork (leaf 103916399648939) (leaf 105015911276699))) (.fork (.fork (leaf 105015911211163) (leaf 102816351084699)) (.fork (leaf 138001260044443) (leaf 7010609527555859234970))))) (.fork (.fork (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))) (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 68723839311931) (leaf 68723839311925)))) (.fork (.fork (.fork (leaf 95509714816837451367415836) (leaf 103916399665325)) (.fork (leaf 103916399665309) (leaf 139100906021045))) (.fork (.fork (leaf 103916399599773) (leaf 139100906021037)) (.fork (leaf 139100906021021) (leaf 103915996946589))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139100905971869) (leaf 139100905906333)) (.fork (leaf 1564735) (leaf 35738356244527))) (.fork (.fork (leaf 69823350956091) (leaf 35738356211743)) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 69823216607263)) (.fork (leaf 105015911309487) (leaf 105015911309471))) (.fork (.fork (leaf 140200551866551) (leaf 105015911243935)) (.fork (leaf 140200551866543) (leaf 140200551866527))))) (.fork (.fork (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 140200551768223))) (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)))) (.fork (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 55531042054213) (leaf 55531042086981))) (.fork (.fork (leaf 55531042021381) (leaf 125907840344261)) (.fork (leaf 112713432342661) (leaf 125908377215173))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412670170696942895236) (leaf 70)))) (.fork (.fork (.fork (leaf 198) (leaf 5302198343)) (.fork (leaf 4899528711) (leaf 6912860231))) (.fork (.fork (leaf 5839052807) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (leaf 13893181639))))) (.fork (.fork (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 13490512007) (leaf 14430101703))) (.fork (.fork (leaf 15503843527) (leaf 15503909063)) (.fork (leaf 14430036103) (leaf 15503777927)))) (.fork (.fork (.fork (leaf 69521130762156212991049862) (leaf 57730333745223)) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 110514274869385) (leaf 128107132035271)) (.fork (leaf 128107668906183) (leaf 8560262142083443753096))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411))) (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 15772278987)))) (.fork (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))) (.fork (.fork (leaf 1679437) (leaf 44535388921869)) (.fork (leaf 59929625469003) (leaf 114912724082885))))) (.fork (.fork (.fork (.fork (leaf 121510062301387) (leaf 114912724082829)) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (.fork (leaf 130306960629963) (leaf 130305886871693)) (.fork (leaf 8707854109071898083468) (leaf 1695823)))) (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 62128917192781)) (.fork (leaf 53331750395921) (leaf 62128917192721))) (.fork (.fork (leaf 132505178579089) (leaf 8855446076609906966728)) (.fork (leaf 8265082710607389065360) (leaf 8855446076609906933904)))) (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605361377491))) (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (leaf 1744981))))) (.fork (.fork (.fork (.fork (leaf 51132995625029) (leaf 51132995510293)) (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 119311307415701)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)))) (.fork (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (.fork (leaf 1761367) (leaf 119311441748167)) (.fork (leaf 135804250415303) (leaf 119311441649815))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122609976631495) (leaf 118211661586583)) (.fork (leaf 122609976533143) (leaf 135804116066455))) (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 53332287348821) (leaf 66526426882133)))) (.fork (.fork (.fork (leaf 53332287348761) (leaf 66526426882073)) (.fork (leaf 53332287332425) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865689)) (.fork (leaf 66526963769417) (leaf 53332287234073))))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (.fork (leaf 136903762043033) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649)))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 9150593986187843240136)) (.fork (leaf 8265118743802991411352) (leaf 1794139))) (.fork (.fork (leaf 52233044189259) (leaf 51133398212635)) (.fork (leaf 122610245066955) (leaf 122610245001371))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 53332555817045))) (.fork (.fork (leaf 68725987057755) (leaf 68725718605909)) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (.fork (leaf 68725987057741) (leaf 68725718556749)) (.fork (leaf 105180088500219139439820828) (leaf 139103053766869))) (.fork (.fork (leaf 121510733455517) (leaf 139103053766813)) (.fork (leaf 121510330736797) (leaf 139103053717661))))) (.fork (.fork (.fork (.fork (leaf 139103053652125) (leaf 9298167940976811344076)) (.fork (leaf 1826911) (leaf 69825498701915))) (.fork (.fork (leaf 53332690034719) (leaf 69825498701855)) (.fork (leaf 69825364418591) (leaf 122610245099679)))) (.fork (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766))) (.fork (.fork (leaf 9371954918371161129118) (leaf 9371954918370892693662)) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (leaf 63228831637603))) (.fork (.fork (leaf 63229100073059) (leaf 63228697403427)) (.fork (leaf 133606166798563) (leaf 133606435234019)))) (.fork (.fork (.fork (leaf 133606032564387) (leaf 133606435250403)) (.fork (leaf 133606435217571) (leaf 8634112179769926238370))) (.fork (.fork (leaf 1876069) (leaf 107598678076773038304280612)) (.fork (leaf 107598678076773038304034852) (leaf 128108474425541))))) (.fork (.fork (.fork (.fork (leaf 125909316706469) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))) (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 61029942616135)))) (.fork (.fork (.fork (leaf 128108608413863) (leaf 127008828350631)) (.fork (leaf 131407143297191) (leaf 9076870068535266394278))) (.fork (.fork (leaf 1908841) (leaf 62129454243941)) (.fork (leaf 66528037642343) (leaf 66528037642341))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 66528037642313)) (.fork (leaf 108807751456828358694338600) (leaf 132506789404901))) (.fork (.fork (leaf 136904835916005) (leaf 128108608659625)) (.fork (leaf 136905372803303) (leaf 136904835915945)))) (.fork (.fork (.fork (leaf 132506789388489) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 136904835670185) (leaf 9150666052579048063176))))) (.fork (.fork (.fork (.fork (leaf 61030211084363) (leaf 61030076604459)) (.fork (leaf 131407546245323) (leaf 130307900137643))) (.fork (.fork (leaf 131407411962059) (leaf 131407411765419)) (.fork (leaf 129207851638955) (leaf 138004481532075)))) (.fork (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 68727060930667) (leaf 68726792478821))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 68727060930637) (leaf 68726792429645))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507057873125) (leaf 139104127639781)) (.fork (leaf 139104127639725) (leaf 132507057823949))) (.fork (.fork (leaf 139104396091565) (leaf 139104127590605)) (.fork (leaf 139104127590573) (leaf 139104127393965)))) (.fork (.fork (.fork (leaf 9298240007368016167116) (leaf 8855504637150434525356)) (.fork (leaf 9298240007368015970476) (leaf 1957999))) (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 110621361574202983892762670) (leaf 140203907735787))))) (.fork (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203773485287) (leaf 140203773485231))) (.fork (.fork (leaf 140203773452463) (leaf 8855513644349823500462)) (.fork (leaf 9372026984762365821102) (leaf 9372026984762097385646)))) (.fork (.fork (.fork (leaf 9372022478413690945710) (leaf 1974385)) (.fork (leaf 62129856946281) (leaf 62129856946225))) (.fork (.fork (leaf 62129856913457) (leaf 62129856716849)) (.fork (leaf 62129722695729) (leaf 111225898279995991999184976))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (.fork (leaf 141303419363561) (leaf 141303419314385)) (.fork (leaf 141303419117745) (leaf 8892402629997261095088)))) (.fork (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851))) (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896979) (leaf 7986896947))))) (.fork (.fork (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330419) (leaf 7718199347))) (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547)))) (.fork (.fork (.fork (leaf 16443662515) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 66528306159669)))) (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (leaf 64329148571733))) (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104933028083) (leaf 136905641320677))))) (.fork (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576229) (leaf 139104664576213))) (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (leaf 134706483601589)))) (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 69826975260775))) (.fork (.fork (leaf 69826975260759) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905775538359) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 140204310421687))) (.fork (.fork (leaf 135805995376823) (leaf 135805995245751)) (.fork (leaf 2039929) (leaf 113643749955258445950943320)))) (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 141303956283577) (leaf 141303956185305)) (.fork (leaf 141303956185273) (leaf 9187586568371679461560))))) (.fork (.fork (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (leaf 68727732068443))) (.fork (.fork (leaf 68727732068411) (leaf 69827243696235)) (.fork (leaf 69827243696187) (leaf 140204713140467)))) (.fork (.fork (.fork (leaf 139105067229419) (leaf 139105067229371)) (.fork (leaf 140204578857195) (leaf 140204578857179))) (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 2072701))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768237)) (.fork (leaf 141304224719085) (leaf 141304224653533)))) (.fork (.fork (.fork (leaf 9335178535360133824700) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 141304358887647))))) (.fork (.fork (.fork (.fork (leaf 141304358887615) (leaf 141304358756543)) (.fork (leaf 9408965512754617893054) (leaf 2105473))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841377)) (.fork (leaf 70927023841345) (leaf 70927023808625)))) (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743073) (leaf 70927023743041))) (.fork (.fork (leaf 70927023611969) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889590849))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241))) (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (leaf 70926084087873)))) (.fork (.fork (.fork (leaf 141304359002361) (leaf 141304359002353)) (.fork (leaf 141304358969585) (leaf 141304224751857))) (.fork (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944)) (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400))))) (.fork (.fork (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479)))) (.fork (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3178765) (leaf 3457297)) (.fork (leaf 3490065) (leaf 3522833))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3358995) (leaf 3178773)) (.fork (leaf 3227927) (leaf 3326231))) (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3244315) (leaf 3277083)))) (.fork (.fork (.fork (leaf 3359007) (leaf 3408159)) (.fork (leaf 3473695) (leaf 3490079))) (.fork (.fork (leaf 3522847) (leaf 3178789)) (.fork (leaf 3326247) (leaf 3359023))))) (.fork (.fork (.fork (.fork (leaf 3457327) (leaf 3522863)) (.fork (leaf 3391797) (leaf 3424565))) (.fork (.fork (leaf 3506485) (leaf 3522869)) (.fork (leaf 3359031) (leaf 3522875)))) (.fork (.fork (.fork (leaf 3326269) (leaf 3350935)) (.fork (leaf 3375425) (leaf 3408193))) (.fork (.fork (leaf 3440961) (leaf 3473729)) (.fork (leaf 3506497) (leaf 3522881))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3547567) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3342663))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3260747)))) (.fork (.fork (.fork (leaf 3342667) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3490133))) (.fork (.fork (leaf 3277149) (leaf 3375457)) (.fork (leaf 3408225) (leaf 3440993))))) (.fork (.fork (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3539297) (leaf 3391845))) (.fork (.fork (leaf 3211625) (leaf 3211631)) (.fork (leaf 3285391) (leaf 3375473)))) (.fork (.fork (.fork (leaf 3408241) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3539313))) (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (leaf 3424633))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3506553) (leaf 3539321))) (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (leaf 3391869)))) (.fork (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (leaf 3506557))) (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255))))) (.fork (.fork (.fork (.fork (leaf 3441023) (leaf 3473791)) (.fork (leaf 3506559) (leaf 3539327))) (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1138695) (leaf 1105931)))) (.fork (.fork (.fork (leaf 1138823) (leaf 9663807495)) (.fork (leaf 10200743943) (leaf 10201653272))) (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11543085063) (leaf 11543830572))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12080021511) (leaf 12080701492))) (.fork (.fork (leaf 12885426183) (leaf 12886007872)) (.fork (leaf 647175) (leaf 1695751)))) (.fork (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 14227767303) (leaf 14228185172))) (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301927012) (leaf 16643981319))))) (.fork (.fork (.fork (.fork (leaf 16644104312) (leaf 16912449543)) (.fork (leaf 16912539772) (leaf 17046683655))) (.fork (.fork (leaf 17046757502) (leaf 9663807499)) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (.fork (leaf 10603446283) (leaf 10604339230)) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (leaf 12080734260))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 1695755) (leaf 1138767))) (.fork (.fork (leaf 1695883) (leaf 14227767307)) (.fork (leaf 14228217940) (leaf 15033171979)))) (.fork (.fork (.fork (leaf 15033524320) (leaf 15301640203)) (.fork (leaf 15301959780) (leaf 16643981323))) (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 17046683659))))) (.fork (.fork (.fork (.fork (leaf 17046790270) (leaf 86871082516496)) (.fork (leaf 94567664025616) (leaf 95667175669776))) (.fork (.fork (leaf 105562780467216) (leaf 9664323600)) (.fork (leaf 13892714512) (leaf 116557896908816)))) (.fork (.fork (.fork (leaf 123154966773776) (leaf 136349106503696)) (.fork (leaf 139647641436176) (leaf 86871619387416))) (.fork (.fork (leaf 94568200896536) (leaf 98966247473176)) (.fork (leaf 105563317338136) (leaf 10201194520))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13892780056) (leaf 116558433779736)) (.fork (leaf 123155503644696) (leaf 136349643374616))) (.fork (.fork (leaf 94568603549726) (leaf 95668115193886)) (.fork (leaf 98966650126366) (leaf 105563719991326)))) (.fork (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 123155906297886) (leaf 136350046027806))) (.fork (.fork (leaf 139648580960286) (leaf 95669054717996)) (.fork (leaf 98967589650476) (leaf 105564659515436))))) (.fork (.fork (.fork (.fork (leaf 11543371820) (leaf 13892943916)) (.fork (leaf 116559775957036) (leaf 123156845821996))) (.fork (.fork (leaf 125355869110316) (leaf 136350985551916)) (.fork (leaf 138550008840236) (leaf 139649520484396)))) (.fork (.fork (.fork (leaf 105564793733166) (leaf 11677589550)) (.fork (leaf 13892960302) (leaf 116559910174766))) (.fork (.fork (leaf 123156980039726) (leaf 136351119769646)) (.fork (leaf 139649654702126) (leaf 105565196386356))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12080242740) (leaf 13893009460)) (.fork (leaf 123157382692916) (leaf 136351522422836))) (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 12885549120) (leaf 13893107776)))) (.fork (.fork (.fork (leaf 116561118134336) (leaf 123158187999296)) (.fork (leaf 136352327729216) (leaf 139650862661696))) (.fork (.fork (leaf 14227767375) (leaf 15033172047)) (.fork (leaf 15034081376) (leaf 15301640271))))) (.fork (.fork (.fork (.fork (leaf 15302516836) (leaf 16643981391)) (.fork (leaf 16644694136) (leaf 16912449615))) (.fork (.fork (leaf 16913129596) (leaf 17046683727)) (.fork (leaf 17047347326) (leaf 123159530176596)))) (.fork (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 136354475212896))) (.fork (.fork (leaf 139653010145376) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.sepC 5 (by decide)),(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 7 0 [6, 23, 39] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [8, 14, 42] (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 15] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [9, 15, 27] (by decide))⟩,⟨(m.upC 11 1 [9, 3, 43] (by decide)),(m.upC 11 1 [15, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 28] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩,⟨(m.sepC 13 (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 1 [12, 15, 5] (by decide)),(m.upC 13 1 [12, 15, 45] (by decide))⟩,⟨(m.upC 13 1 [12, 9, 5] (by decide)),(m.upC 13 1 [12, 9, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 5, 45] (by decide)),(m.upC 13 1 [15, 9, 5] (by decide))⟩,⟨(m.upC 13 1 [15, 9, 29] (by decide)),(m.upC 13 1 [15, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 14 0 [15, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [6, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩⟩,⟨⟨(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.upC 19 1 [17, 23, 27] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [17, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [23, 17, 5] (by decide)),(m.upC 21 1 [23, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 22 0 [23, 6, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.upC 26 1 [27, 30, 18] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 31] (by decide))⟩,⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.upC 28 1 [29, 24, 20] (by decide)),(m.upC 28 1 [30, 24, 12] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 13] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 21, 13] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 13, 61] (by decide)),(m.upC 29 1 [25, 21, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 29 1 [25, 13, 61] (by decide)),(m.upC 29 1 [21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 26, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 38] (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [38, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [37, 47, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 41 0 [40, 45, 33] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.sepC 42 (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 37] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩,⟨⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩,⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [54, 39, 23] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 51, 63] (by decide)),(m.upC 55 1 [51, 63, 39] (by decide))⟩,⟨(m.upC 55 1 [63, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [57, 63, 27] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 63, 53] (by decide))⟩,⟨(m.upC 61 1 [63, 57, 53] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 54, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 62 1 [63, 54, 30] (by decide)),(m.upC 62 1 [63, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [61, 59, 55] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 5 0 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 7 4 (by decide)),(m.bitC 7 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 8 0 (by decide)),(m.bitC 9 0 (by decide))⟩,⟨(m.bitC 10 2 (by decide)),(m.bitC 10 5 (by decide))⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩,⟨(m.bitC 14 3 (by decide)),(m.bitC 14 4 (by decide))⟩⟩,⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 17 0 (by decide))⟩,⟨(m.bitC 18 5 (by decide)),(m.bitC 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 22 5 (by decide))⟩,⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩,⟨⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩,⟨(m.bitC 26 0 (by decide)),(m.bitC 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 29 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩,⟨⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩,⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 5 (by decide))⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩,⟨⟨(m.bitC 45 3 (by decide)),(m.bitC 47 0 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 47 5 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨⟨(m.bitC 51 1 (by decide)),(m.bitC 54 1 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩,⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩,⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩,⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩,⟨(m.pairC 21 0 25 0 (by decide)),(m.pairC 21 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩,⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩,⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩,⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩,⟨(m.pairC 31 0 38 0 (by decide)),(m.pairC 31 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 41 0 (by decide)),(m.pairC 31 0 47 0 (by decide))⟩,⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,28589718409229,81369497767950,151742536912911,310099059052560,327691245096977,362875617185810,362876690927636,362878838411285,433247582588950,433251877556247,59379802542106,332092513292315,340888606314524,393665164447773,464033908625438,340889143185439,464034445496352,464035519238177,94568470122530,376077273894947,499222576205860,376077810765861,499224186818598,21208797223,19596021800,27651444777,23354118186,27649085483,55572729901,57720213550,62015180847,53959954480,57720410161,62015377458,62015639603,57718050868,62013018165,230921334984759,477242008440888,512426380529721,512428528144443,512430675628092,398961164933269543421546558,55572860991,58794086464,63089053761,55033827394,63089119299,63089512516,63086891077,34536232497912903700551,178141553659976,239718501879881,459650896138314,486040249208907,459650894303308,486039175204941,521223547293774,521227842523215,521223545458768,21745864786,25503961172,29798928470,21206896728,56109797466,59867893852,64162861150,55570829408,32174977212080062009441,477245766996066,543217001664611,477245765029988,490439906529381,472846644777062,490439904563303,543216462696552,208932176760937,204533591281770,490440980271211,490440978436204,34536448719079703908461,244119770468462,512434432610415,508035312357488,525628572143729,244120844341362,244120305373299,525630184984692,521231599505525,525629647851638,525629646016631,516831405510776,552017925083257,31947657338,33021399163,33021464701,31946543230,31945494655,33020285056,33019236481,26576785538,22281818243,66311590020,67385331845,65774129286,65773604999,65772556424,66311000201,66310475914,67384742028,67384217741,67383169166,60941766799,60940718224,56645750929,302267762492004626020765842,274910391472275,266113224183956,266113223659669,266113222611094,274909317206167,274909316681880,274909315633305,257312835670170,257312834621595,257308539654300,556419732115613,547622564827294,547622564303007,547622563254432,556418657849505,556418657325218,556418656276643,538822176313508,538822175264933,538817880297638,279308438048935,266113761120424,266113760596137,279307900653738,279307900129451,560817778692268,547623101239470,547623100190895,560817241297072,560817240772785,560817239724210,543220758712499,543216463745204,279309511921845,274910928015542,274910927491255,274910926442680,279308974526649,279308972953786,556420268658876,556420267086013,560818315169982,560818314645695,560818313597120,552017925607617,552013630640322,218839483159155665702949061,2317670402008590994683928187080,3723878398533908715133967536330,295012731564574974149791948,2416686261896018120986900336845,2525699939344351588941450088655,2476109802223759511185823535314,33588581533914097254983533853282519,30506011840789485172599468301488344,311907879299243541086212314,23909610725211147210971,2416152797,4026765535,6174249184,10469216481,36780085475,38390698213,40538181863,44833149161,4026896621,7248122095,11543089393,37853958387,38390829301,41612054775,45907022073,116561923903738,116561923379451,402469848453372,411265941475581,398071264547070,398071264022783,411266478346496,402469311058177,402469310533890,411265404080387,411265403556100,31289353326164871090437,33650680682787769553158,394124871286943072905269511,33945864629959086248200,472847183614217,481643276636426,468448598135051,481643813507340,472846644646157,481642737668366,226526510551311,235322603573520,222127925072145,508035851194642,516831944216851,503637265715476,516832481087765,516831405248790,25962752060549764190503219527389464,2525699939344351588937154498841,2525699939344351588937154597146,25962752079897299832976133247766812,101210296606,2476177510334501902959153615135,37635807919851809476897,2079954478262363281442927644962,2079965361398734984301899256099,3179184782133857213496648732966,111947714855,110876397866,20203726429766389912307142815322416,295012141304800008190693681,461828554846805744978694451,461828554846755158853521717,473913975381508598435877174,494455678061052546466844984,295012731600610359648588090,2139382855178826834701491671355,2476177510334592010144664064316,113021456701,116243075390,301056917940763964056211776,291385511383846930658562373,36750364204313750999367,461828554846805749273661769,85080409585223917500413821525277937994,278084965896596592349352268,3060342529211794655077981491533,102823137615,102286266704,113023684945,110874038610,297423793991242605182685524,28042366043830084112726,102284431709,110337495390,66464969889521584183671066191439466850,478750269027835068952154467,102285480293,3819501137640591719,112486027624,101211738473,295004909280271238586569069,301050571450086497807700334,308304126367774272855937391,2525627403204806843238224007536,2198811231504886504404969623921,27747218134252147839347,3783299521305122794240196153716,8600633083084024076584563507335548,2060141394480546736185683612031,105505984896,470277161668759962972721537,67797605706495997883648211980384342405,27009186215327559356809,302266581756288517379789194,3723877189608053071708579172748,70456386216624327301416111297609929101,461828407236833154376339854,3763492480381354750471275680143,111948763538,301056475002715806500065685,10304702166201142054406405964435865,102286004635,3773395998924588214412358717852,111950074269,4129922732009881355041239863710,3793203041324257920268678074783,102284038560,37634727005355653271971,114095002020,112487010725,284125610047548079492993447,295012731672674566863458728,3723878399419406515654096589225,1881880445346907620353327534506,165507466301828424719526007485348647341,302259054529800367040696750,297430878405763610013012399,3050428136091370625695795515824,2357267557714277038278685790643,24502408684908899884795727566016948,2436495720376259463441191571893,36749283289814641971641,302259202175839138057359803,308303240906033336071000508,696981374102783336584288512231770889916862,207959003208440487017451968,3763492480381408740881655828929,302266581756288516842918338,37487819638276377055684,3733781915305984538622387294661,195869154644657168963539399,29856974740725743986936144111047113,244588337076039802588686110225809773002,28558900509164714133691707377095116,2357267558304590876233798455757,16877015031739133515244394089550286,308312391481982579375968719,86177976784,4120019211105230444888229417425,301058836456188620449812947,4594126867935236567,24989077542822864908519858592584152,3773395991840173693417729036761,30551177281039104840155,372358007887384040822149597,115170382305,94768239074,297423351269384840449135077,461828554846790351815905767,37635916008439206875627,3783298311641415349487571767788,30992789678531565876414272769593837,30506011840789780536677421177147887,479948568225676996370371057,301058541254246842370396660,2050258427971232355771149750776,30551213318640804172281,250273620792726850219020795,297423793991242607867564541,101210690046,106579595775]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1240987912983035649769124212406973885852237035918503997948597483094153144241172310132732021350348896326868580333383028901600412820190041152948386415168338624052387984417593472799422120985782361262371259757527571721248079837677863630246583542120858259047931576345177587589482366192636465771110534115438320807844246482156553208151789394330096601155862232169101724129869501662800182369898216823186314188060096323829158703205965894443448149761677744139927806886432507333918312238742455934369854398213336680106768950801400700424163264708842178759684041157508565254021622531528805722769355288814769765576545918205315626991124997264959584350494594171954999715890914908509335061847508959761255283925941560066678824878122902633116384447144775223839380353283589980951213361101856416434618049941659435261449977714774663433977061552735263312659455528298908783031255712896718100971806053970709935382205727053310461607111824546630752157429098068110299172360051766132184182891186814981201458189671429960528763292274395931355209966275590696989053215227368937916553639159017461014179256887653514794032658917451274297944077165319963053037622160678467848864090780175395916150314535610522880378384409839541809038086758767771689335361094151817607996045021284129001221898749625057172286446392945181614098688703716959658686782050128059275524147923363809709963971110693302924054651224416262307828430043498397064131219120970178418863221084130077128830688042667297781789226108227294471505012502806987515403176036747156680196181534502322600116695695595745148789244289568173003651534022198295460430821040095958730819434395240789177193272782941333869530063914569898899170065734774229780506889132319946084811576889219116521831470933131778145580025602579508757127078851984185230359530305080176642265198068154014160046899331223076241024486792406459630249023962647170291563550012027341733407325328244138236472039653429067521314684125645676824298738607418733267941678253834065245932874285984012890817599136662622708188818218408130982927755281160485574357845502057387465717647521895432479797352145362616565549331153765027264483669286296337901142819700119299477067606945183295374772751811733849999795905943352134887927698165417654992739199353553925748656920599925618209307323924804270111121738068029608453908119185689979912109031300328869163068869717663755520706925355896645580134457672837222945999981535753715852582344766298541337617637501897443565887598936193550125933666259277979300817029667238382509349437019727537037241624580139624072358627342113392200587031623617546782101324000754839865320090012726718173299595453369315208767260497826355444922715539687898703159741058724420805805179441599508165806302875973801134550573431350238796147466064946898154355145436483696415078564431814979457136816242316357435737106679064747555246563463199902778209539647139626865607113898679255802190963037281200890824980697674297944182686735369229968225236111437521919415035320270515116164617904940663389392356455197914138296526608185015743649405813679729738131397725427654292113066900282291639884970101186193695359937332440570573891821351420275111887295166127113902960879990033399531971671716157779119286718965539797087111456605256716323526667313718391912782828233555653107317612465771066508217175983527994049020343844913889409453145510444269344687503408163571828467222471380950932979815319523002743853900985471754006213725766358459026128926523737549516899102765865623732062685765248493016795424810832948684083315402887924301751482778622344574901039038703436878384506563300325174667979750550881254754363862626739987569015465214990553775470306604202707057306396496471200791740575933252120620113019264897100142437161117605373080871726780776324647154194527606478142259808817421247882140662381748233998952849718330347712825458991440655752623836445284036315573126994477278386845312524335445612753118943992220829853800052236693972834883719952214888365281262820160821830318906915726520634230452765092619238855452125022550283267217774025371739634442453266057151992896591556319133622432447727637175164672563741573938621619889212539641275272762461183091213489585282067087250990070035954314588927209402181736824281889524231706542529753062505050388542436787984215902499320196962169574621230761619310515219383716928839893664133596670032964837196848592584706)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [479958604479581744309408256,70457359891139638563532955323616924163,110873776656,696975387951878086046353748768250269405714,115168023059,30830520495764186410572067213316629,116242682390,3773381483992360453135567294999,23204007592447390939370031166296600,23204007592447390939370032240038425,696982703574227489305465605738508566008346,302259497341767518455140894,4248764971648702732978275488287,3783299521304960605267365433889,455783925748717205942374947,2416735828444972180940004954660,114097164838,4209150892753042071183292895783,37635771961429442105898,1257898213499594034883698889261,195868859424670205243167278,3723877189608053071699988222511,101209379376,287750321236822341767762483,3723878398533908688737902826037,116242879030,3733780710070000138483015848503,3763492480676610742045980365368,2436495720376259463445486867001,3773381488715303467134850044476,5709671416650001142840271284790201343992959551,28558900509164714133691707108659776,30506011840789780536692826153062977,25962752021863695313052498836361794,250275982282263621132128839,301050571432061101766021723,25962752060549764298616000473764530,2436488466673677724694029636275,102821303046,696982703330828645146361929322973008728842,36749283285420354081581,3783299521305122770042350048046,2466271570988042082564615312175,11463955199438496783398441346585982215562597196,2050260844347294320652125508430,3763492480381408776077034001231,374776154674522877107835729,250275982228220416477336406,257527913670278155382723417,2079965361398698948907810526042,30551249347444801999707,51628794645168081872286014476619293601466463371396846494028678,769322779111442632839599213252800345480963329189352338,11463802741638461244696366393908815813045261206,305885979580639835958940567,73925452328120033612978478244123799289321042010609314565755802,3729382960772813765,3464743176308283778683938894736744459736287278260870031548592241906658,305885979562621034839184355,28383108700450792838379341123833329164806771486029467311256826722756465640,15603934663332717328809483201803968590038618439862503238313667115570403666682843632639]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 216308174905615810305135415370466809093000220408571587163571873647409018111155219387327717774231390150717068425649721290219454744908967421917816966613836949204310713591354410863650531332784135804909555840762369633507774041691651389001211248402379687716316646361741142555990403149554173942449565284221320260238722198697482294724009839787189798441311379949148032206942836825999414097232054773779480336199330604815927464907861612511182530810169482450382451131314270989744282940897568938660007016943446773043054025712234570500235040296702270082983137017914402392873204412811850520643848585796449297724556514761150628307608023311663032405090158306781325376031351567964132466435445277411332071041986714938852119240351934172525964786499766557548484390822994944823222971025210189943835486626266303534036686013024302913840481898440978981873608468159137713499900920003771849686487395874692586102867134615663727682464595757953490133169301145415944083814790771951099195907353345740043010845502339100825135034547646712623700796350199855626350929714329108073902487936374942947330800999152334997993673070367478974193025500272606977413056495273531545229742544951405045082006669420906354540522883298085309162380749478869545365773747810236738058601274538509641814837672251490433820680465107195022907603248444875044627114250972288915350390036030472210121250856786665172565035754578000307215793134881521132094489123230998723038591161441131903124223469104389357943102550962873898422486949668425197239733990996293371898300221493327423699152565289098026822439433087912108370913046477559278321923268458297622669905616326395265108172754986472117427683575384344650574239859209395589631024895566032222501396034356770976417084566566988764728019576189694758173452510130546185057410736850306268231066406504631271559163230859166747187401633340550575160958884533800992054157747509965577299410145983854662616406109011168204376479758307279921880802818203083431889744624230217496420431270246512438018265350755285371585613856616735050409700742420662228792067980264747620578407553934600801401275692799477616353010644334094909712885470021548046795966746316553142509882070835896020939744105251342868734568647227591250037835666183993517970632664619822697232420139659734258152714963628070250228180272745485369325651999467775247245133003327730962160408884051333132008664085587381149529353092541394765736060032751174313274867054380196546891959031338264027957565693012298366759454349633434130873451740931405257480315243273898547259902741228433770870527284981836654795129508744790668083474193249371227843551974287024632622500665120803739213968507236570887869096070035339295639707504159918292860647055501434766952436654669983334539746352461227414060005532820999366959852229798577272592793386383115320466345943280160267771885484227003014761379821353193510974416869746705035791105206509773015550207732444475533733029598699366294170426460145382726317840396251364030062967961864547202832532064262487999914351557501766561410350649699038048002215110602163841945992615379195125988269490159890925896733)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [114094019739,113020540081,86176994482,110873253068,86177191117,302259497341767517918795089,2476107384224474260752938898770,305885979634683029876970836,302259202175810550217938262,461828554846790343225611612,1822468994867658184605565195613,37339633152170875229535,372366714822651027402134880,3733781910583041515824864040294,30506011840787714231125196656088429,36749283289818937464212,67797605706496000835523644320311874995,305895129976429694563030453,1399389983110163726159224413318942945580482,422944090486426177749676327980183790694901449869630082733107975621,34831632655246777521607,3050424501049698372594478257609,696981373615926283982748220930853237167563,111949288908,2466271563903663596975080740301,297428516934256594264888787,83086648750900355681845256572353123799,252695751842387430690395609,287123632921345234632269049637967238620,691534197289090753966468613826046449030625,301057360662648111433389538,696981372074324490308988527741520248083944,2436545287220325404174139561449,23204334447303388507430738125690346,3733733552221550857218802980331,32470161148251430589933,696973397761173752458366480077895551161840,30992789678531565876407676504610289,454574999821002989960435187,696982702357035260997469970379629954831861,304682956502802060767794679,3783299521304906568672933287416,26043881735241000870702729293338111]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 87066589192578655678045275220439958634541575115281755870483126777212949107623751518609773254958445465057024700378687462194248804299516552373825262842426455368512145932241571580897168945031996602681284949827289782508493407442459228872512810484381786944717640833586289861605372507792026462736250825030694288008872678955173608430939178714419435163106674311186119442525103835314257680370677176644211654594602381981248536580375146536388975888450928157065964301107236932607605929659556630965273722666935572841059587466971925389851408785983929787634355383339101906393362208074814948604998175415090888404532818313754569452969568537893990961278899957595781580266165516597155013657767729724648060609128661753216805016002008153234139930578385467481632782487722673059759284669076538403867751680320456631075853199540830404279332940721649319007432880432208139263671278018917719197368417213979250154118872998073757903977377864963323968393878239942747305272721530103624755566093780942364951447980922940829848323430729760520796510897084138511218051371809680719861055620946238379277311223944460593662464255037239889585787604845754162875125323622603110623919243227473303403432902568886276336304220618718249804987518343194526074806731122831645680612767992963226397164523283527077600181480790057530543412295280899127496484961977019104075398468575900420369558073946273740758706373076666724590404484167021733396071359528114890801771837456238467824584855878826357236925577946666232048780854072107036666768431131653704387948443129231186481094305363229265416406891314349222865356436238345520114922882001246506615550360291556746288387721063503723824167684561322997495999673807473157738973781047081336216982515596729753135273587667056131484850890035410700784889616860964188108113369259568174585420861362906397839624935536152859531047428602318501871464659392283797387982998767810580141564851654631397817069225728548466431345276204447367302065946828836031425355335885380647239068089498909334381972733117569439331312981332374475009007918114651104272148353649600353688709488860359703696598282790855136924545626390973342393914220368823267895207165759926481825961709374144143019969273144827486534951068125045512260499501569351614953312451757404118075051509251605547472124587677856110668975312615685444313762024376771088634611725520278540196019790943142372653653028403152883517332849162122651515024542872321536339617224136406532945597467585179507711534733664017229088799987989464066140574588015833917071670263480628413624683185258393921545422522976611030850166649192928445011377459333918153015514052244406739842012495643987191041418850205267607496590602698468673611534630485281906073415457573421567170633508698979767426849575187913812511267875922359398135000419658330810289230298374655709596202362614899740259838436048774650799214595016925910095072442752935407305390337071858353448102339950681372225836608254846704366553554522292549363563467482616038528029351359256111525684391365583107937139426345868599643441)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [85080896283817780883480220993607144960,696981374102783361978372380764608531011075,116241962500,101209576965,23909826915584906827273,28337117550869238257163,33649779844097590302221,36601258895891119216143,23909718829193849738772,34684040540910610683416,422945697399953498682172579956181975958697543538075457708279338523,33059484033738884519453,23909772878986988361246,32321614270791040505376,85080896432399606458278514808098428450,2436488466673677744489534002723,37191554706249824998949,34240472037204135482919,3793203037191682791817545258538,3773395996563116707419159270955,32026394321216353146413,37486702611429177890351,459410703171527897864082993,304684728561435151883966002,33060384698677232178740,6302367043769831216138325307157799729205173191165475165749,769333741132116749360827961686234152507078790157309495,769333741132116752019283953256065898314692910717998648,769328625876309858645827988079092739259752870539826745,6302382013201020692845492783209588695047596329833594230330,6302382013201020671067421300269527033391621454200428697147,6302382012835422254282710264487190468029824215671385757244,6302340108660476702634239528435666826763084640773513549373,769331915280909800077863636111840601344133359801341502,769334107533365796432240941639089675768662843700155967,769324972122243753977886153944088018520776281932830272,769328625876309861304933066278680679466140440691349057,769322779825208054602526512689840273870540106194359874,6302343099623354460201322961656244550866990547965222196803,6302367044866180489714734810828543774447984590764006315588,769333741132116752021068854823626586239164420569044549,769322779200710956488882804016613255979628860173325894,422944692793911721367551847159351726610856040116062679351581611592,6302367043769831216152282606801364426893637906518817248842,3763492480381408751883483223628,20203716526246517828588604154877517,34535439789602838222414,31583672463447323907663,232141652212086035491198544,36750039967126250624593,308303831273912288226481748,302259202175839138057459285,340930363831955191593768534,442485446296811935570007639,336094070185619924984600152,336094070185633119124133465,308303831273901288814712413,253902021312832249476519518,308303240906033340366493279,279289906697023172663088736,297423793973223807016080994,3763491271455336935668464653923,3723878398533908715125376587364,8600633083084024328786146398639718,35049271596843900279592537636476519,696981374102595161235098419262847787505256,454574852247050402700891754,493257378863210619048629868,115167762031,115168220784,475112864947218479671547506,475123491568991181428037236,106578024053,484794898125908214825686647,109799249528,109800494713,769326433623902865610743289260414136586331871079962234,769326433623902865610743289260414136586283492568340092,769326433623902865610743289260414136694422660183365245,769326433623902865610743289260414136586239493580101246,769326433623902865610743289260414136586301084754384511,769326433623902865610743289260414431950414230593083008,769326433623902865610743289260414136586239493579970177,769326433623902865610743289260414136586287890614851202,769326433623902865610743289260414136586239502976423555,769326433623902865610743289260414579524366820269495943,30255578934535570724488,34682797512225863112329,93911471977831183060930254636901658097980072662668,93911471977831183060930254636753849958209772983951,37339633152164432025233,2416677798529620899475105158804,6302292201000083878995072171952816836372039822524187809432,769324972122243753977886153944088018700970844562527901,6302292208307815094885625078123750140220223411833537959583,30506962616218127946426125511300769,2416735833167861145145346496163,2525695107773648276458404779684,769326433623826634384779336512022375496646346310817446,34240327906621554661032,3773396000105323926129932506793,51628524940924878605404844990265435466550998000190862617089706,2525699944067294602927847085739,37192960029468036306605,286545674791597047582168751,249913038346299138246847887147439756978,167502525477800362327216208234809530037,302267467019816075650635450,27156778182317086840511,2525624985795799388758018594499,2179039251643550627919248627396,162184639830051325739460439622682810056,2129510768264001333967905724105,769322778442393051634978386713504873107804689387624138,769322778442393051635708652506530505355224533832177358,308303831273901288814614225,34978161647371867461330,2238410805652363463629657446099,2179001772729533281170834888404,28383337892912577353978143518136955723646334242802133789948436489451214553,166173297343346817027320409715485775578,308312391481967185406957275,277154422952952319775224271699651991263,75729799970727545523862041316817633639645209935001110085572340,31583672470044662273781,17769470778161000238398614088029946,34535493832798366832379,10304672454428764718536550725424894,307100218566825491315857152,304674690433802034132424449,6302322144247101412726465304686642614011337895185265071876,3733781917667456045622029195013,769326068471533658623684358771634988723363143818286855,2436553755900015493231129433864,769322779825208039980612871232684796581903813777430283,45677323562231731524274072920384882694458347558668,22717170368644487545956448611276557,696982703249649489134168797521465664575248,2436495720228595432264582240017,2297896001934901052658784933650,295012731672674566862411539,19554580314809042693171859540842265,32911838036754411624219,3464754696045805461972258840595589552180624343045790537777094942136092,85080409585200949090504828480282990373,307094757591989314265683772,3464741532411228570856194005674534148790972160581641191444008307922751,93912497986343528045383368948494476547760726611777,2436495720228595419067758450500,422943688629288529507556942042990037935756751290757688517859874629,277154422952952319775224271699652515655,696982703574217583366856150860193460918092,51629137993022406493552384686478526571570393497071954509043533,295010370201167567220512591,34978918342278345529169,2476109802076023400422259464018,696981374102832883207163850541287111137109,114321721037147482059984202967483029334,308303683537808117436684119,308303683537812519241291608,28042438110221288937306,27156489905753658496861,227305653569578170133059422,210378477368560881979758432,207956493658659112690784097,168822178809387606603971444087015479139,2337478651710892959462247536484,769322779825186261909129931171023140607036976704919397,295009779833293012843763558,2476146074573644942872926820199,209169109619915558012524392,2357323175976059072650696005484,85080734113695610434880810926968805231,85080734133492979066594167933251491701,264782796933714014039349111,85080734113695610434880810926969329530,259947093583189105867265916,2436561009897618968197820127102,30992789678531565876414268742539135,301058541308287839143499650,305895130084535885419648902,268414002169590742817281929,6302292201000083878999059855940171583990751243706639456138,2436487257009826217531498338188,102820190093,3793161928547610526922280998798,4143813095423580047,461828407020607583086942096,769322779825208052608684519012466464514829515773843345,4050661917871631396599383660435,3050424501049698372587767830420,18243686561005654557808087485114705637470836633,388084079850297963568535450,696981372966780223431342817348940668376990,3423140386208716704,6302367047789362170338128892221045725626731816967919245218,94767126435,23204334450932379557535878146889637,493260478438632557954406311,27599482034482358163368,2416716488878863553430177355690,696982703330798934589699265315005591984043,32617663014660034664364,257528946742000473762338734,422945898267209031055957039038321255632408979290181520556387866553,85080409446566169586263853060223276988,3050435381382074904257051629502,36749337333015270102975,170823972399068558044565228824653502404,305895129976429699126925253,6302292201000083878991748534006365625019990064692582553543,305885979526585640750290888,308303093296051953671116745,44214974365894249751705042562472903095274088568780,297423351251352848142473165,2476167837747515529981718927310,422944693210810377437840297828195944837873672061534665743590102992,3050387024349290319090063022033,11151712112846314364934975364545932863846324180,297423794045288006176937941,2466271568626570575564973414358,302264220284781517201020887,165504058530157735322805287855783811032,769322778442393051635546323901430543466104214225557465,31584627239762734585818,769331914656488943823602158643251600036628659596302300,6302367041577088111080496031733066201844788084278696482784,2436525943521749829172438276065,2139382855178772791505962833891,1941294314267947965133415946213,301057360662648111432374246,35049241881443712377145271124760551,84415795567531677508404396564602951657,305893063778893483495561195,4413800345921787888,2139420334093258523610739644401,769322779825066481851359762945472348704842708189321202,30830500685096632955841576960923635,295005647204103770776639476,51628377788416553376825175698876640373103084479253689432152054,422939670842744324954291035726209436856785404164498722372770469880,227304768017763046341253114,3723878398533872664338930374652,6302292201000083878997730952542182998382733643342929074174,264782501767774641477982207]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2036681242767660582881590521703435780904789772987084342855255930909336642137619824868068926144081126701883041150750135538283029748969846973439518124741036953520343430509906761864053110704550530191858252059320907024013981977050994882957861888418599782038335366931441537569641170593202840631053490144025724774787582848087985680778560086337930880714727762248322658010820227326529924581104570883726035911012942002052921072629030890924620623090820707153473169148186761714727491802480060465734050217194684298310002995944384109559914262155190367950435621709896425904542475071154491266241182568423735389750585713998397363144607639002546585363139254735729639736968877330542894624018256281395179888086345263111487713562002705110265473451876698591858737551745879544624172545905942591051216836169437230264166008553454635229380720451825389502566436421760002078947585458975287872141796580899795089778441760005918898110638259504674152795206448642445992750026633194765134573925599625386417800558296508851803939780459379473997265874167924734749945266095749522990749457720585219513702549500402568830032201272199987901554811039408180093913537195340255704066811550013411150824868389737383623940918726696596374287772914997831411018710670585522116580022004363594916312088707178605847760278435448074769849704873272289326292129089856810422018309951488539298844828245957393042274727596234707261164051238786314631307022200096754685168608297202509506641013719051187850811187495283608472007749132345054859009523172459113845168764747760045489718752715839505687428684646697946782395730144292179411171035961362721172316414549611970307913036876123512446744488970562765031299921144474369622738451906490248471571554666273947637435166417346430501471418104476749049014446815250205304301262683530828442605287456904791188731803872637709433661829372117187226608144853639317048444497881817676814124084880185386915413731089640270626827456893130436091021557381860007134415275338632827417837354821016816811222392399118668076851327292049448251364824233510949274223055078014034862912119789598765000410907919154894115245926495318188417174109969439843652205915117452720741181428717733648244365394177449781868910784489803242028092466603283097586608040754470517768442843632108043213834872668449566361274704308549669060175847332458091721517543821980167850448785330923421593148376349742127821479879163470607675145096503026633009897810520389673803341350304845474414310386984109474068617672638737305916361978110948813142038584390649059098599421083640921187876188633269761970446897773306236742309374091254421506732014938800321676932359700951451249554154226576096069342738954499232660734696783510844966204398935401914239109736888871345674706982933039507096251390511142978485088377291702602980155421183248483879556930304340194111755804553220747110568508556006211025497210345753089510145442200511352492169567535372223701272881422472122525917719689720797075960420540444113192927934666946804211424035371098223856347858628035664565923686789386642844009623516201769120122480513436278150841317269601047506533327560017413981981743092772600211294567310271882695576408805415471828807402709698167515814433695524712505527615177787889688343371386158721031101167025456244679622134089545719881115831984215545415254111945216173830737343035207019441678672847299217792377519722174163373657910057208297125175298058621952033447932710899216486648811073448611329756679337885595416034966027604717639930415769271749858149361100030209148601463015136280800528559641583094184412808268685619690690332041916831799220030752456504168067047725967040785883980299516659055870568897928448136606483874206212424877900770424706742737716802499924604663258471300321915728425524357325277822902201160004623565667766763163351762778782694040710262918063303469533802384506305173556613249786777471284335998936313363684734868430579611794163090514353433295938737680755912824090871016303369578882872769660162677386449535480132866644883283651352534)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [264782501767774641478080512,226094366260204621716723720,223678285760878498477250569,3464748112821882206463173678499343178809480495310421317401672221595660,2268149173217337386396398393361,308312391193681833672284178,1822468997524277513190264510484,769322778442393051635708583178260494897454507617556504,51629064436225215020829315308248434579454110296189799081711828,37634727000954654071001,2179001774795568621825156323546,37634654943364911503579,25962752021863400093087526690986204,227305210955804592599898334,308303831273912283930990815,1862054061462415769924861597923,5709682301696517132684382637595283649372756201,35422018535405181606123,2317652268121603055211787491567,2525680596383591735890014738678,769328626545413877052490036596070605533908379471583479,422939670597509118724409660107463350386750965298575173194232502520,3927605124642085114,37635645810052944599293,275660471844029208750070014,37340443892473248225535,37340461887071689808128,27894846077230726387969,6302292201000083878991748534006354743949743770081628133634,27156868263103848159491,37634745028553745963268,51628917295706320526083536128608627570000524361912703660726533,308308554216915279507200262,308303831273890294772242695,276876482798848542256011528,295004614078322860752017673,297430878387744801109088522,308312390563164690628417803,259946208121428378947197198,279289021235282238562310415,2387033729835088219379450681616,2169124850849731419436969728273,6302292203923310199229129527682720358314762742536844220692,422944692965566191376479155769297751162383327667628802763381938453,2990941722028486155076035451158,10304553583165017636569135665092887,10304702164990592434862950156376344,33832327020622881016240913838643482,13955288212542417243650415401244955,20608176124192823071773857920719132,10385831800987052239343518724266269,10385831800987052239343518724790558,84415876746671973370733302711711668511,84415795379343029543531424819310106912,83086648750910034172654521025814075681,84416120135610193864954839932163856674,83085512698250258351621328679371315491,169496854308714830139764693340192053540,422945898267164122033555921182955971445550196503232990314067532072,37339633152170874706219,2070078766931676542412538517804,1339509593156676298223720826505895191124270,696981374102595161235098419262841076455732,696982703573979861394791368157268372232501,3464762926380880797953431359431564474061089620279539111932878608800054,422940675399761215488206753975313770738624898079614822110543092025,6302379018949095141805002109609948050700572292119379974459,305886274782577213576649021,422944692793911720271425619161175511692031265249436507286290176321,305886274782577214113618242,2357267558304572857429726271811,461847149182795861154797893,422944692671282137775515353827963293311498142225690657357821253958,6302307179566639898028382201040204543988084632163211155783,299839283726515924628969801,2476177510334213606610425715019,1350389322679107626046644106750268573063507,137752239000742619627779823237392694635347325786470,2505892903733876423708277283175,1822460533715320677875035838826,3464769504783352345656342749608559916733188232109027592368826212555120,51629088899283917520184438653426210940042446367059179096906098,51628377785423398023576940345998133147337952358172436947409269,2525695107773648283055474547062,2525695110135119790055116446071,1399410589795486789484453142734697555499386,680641838234351290371258073467804696746363,36601583168240442186111,51628770125238331891836282565878156895946913858980409649797507,28383216540236858839171922304852691127755722969519539802270008955368774022,2505855422014873001692840204679,769333376202727769775879593858361603392398288523499913,6302292201000083878994407557984634940706854866675320625547,308308849382854663074552204,232140323776226381211769230,227304768017760847317997967,2337458098201018027696659274129,422944692965572178783311891145827902108221758100089578205027375506,295005647258153567937763731,37634727007558166059412,25962752096817538851017276697385365,6302379018948872101668629209335418051137397209237382633879,11463802731668845588488834913700586629862300056,6302292201000083878993078329959139463891101928619414788505,696978715322273227605948756215245447371162,6302379020410373597438744093821648513986387585220738423199,51629088935201780510218191616586944626577077430011443822336437,4715999878255120969146849248629409669303872778693964859610610224675275337467867820324763759337444118448708095]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1360129566197886702362888622928181724068243998814882809144157400524137255599014765854197208251924211630349290232755672291615290699394906904272156311483558294065400321681658808738237714901386713989730470034958152595992126023883911882330451905776946849415551652193351097260481863232057453953650510956580125655146536308923326220289321348714547755146847759188551384733178325101926091969382752579867525407257292234870101195879777245250875108716280944286142042544626807663188805892827007858058715970944210106122292126581875730949530531097077134915598058132041848989695076640114491903388058503296829055937500368185350277812333870871488472001938846533918769806176887866602329031251772885165557690006008053786261085486838287475563745503497548554564666076119948321976720880620650024304153441358206774463894074092917046026695681305856473639456884377657045827280798281561090019614086944663727231287190906598427738976161846984730947124132690464977853326846344222930534402229985962060923446658438906486223494993662264163426091065956478425200822925279320350220828150423254604454214592414308855187227743281311964085154547938691082816424764546659776626715668399864176901937925298513482177096376815656713344775097045194449039403096022739701373958931303066684987806781391087498874966895464254778545258878508284461061082087576485657269139663376614384750375694632440990500876438838367636794383870047082160469869322139471349087673188649926504453359627637253951271277870765743069735239002219814570063934142577283570282666918774433509472744126131698469147503577824009698553694730738603429635934448396313251318227147828275851260876867456178209335134030778961505085847005234234851263768348591979775549320597334453539953093332178849718478948408879775399427583268861602874677443451343740678427907608562742441815193528906835113693198881078240413383981839575738224826821716004217908700273639066563042602742856093631382342364044577949535529524832184865417589796130451140799253927981515034157295572992019871654710605344940201158124416723887978280654497044845063520538186852642579055507964880049146240584984856619243032051420277337454680197969394172527256140805880824176679182576320754030573611221008958657163040455569137339232682859124188961726977897262187882123368940724176838207674471761507582198751054000601078639504489835287749111633033442961853149670696753953965673387004029705527242211249087278713806998676213423701676280091277142887049695245614586331438686330267766008866394652201694009920115215404875524511719556648434258870765006861844805018982886087909203012129891081874640469780117113866521647260863495908217821649960349864804793797877039809633684367521466226677757510081282715101561941919969439942787381126957887754466710936591997874319335536985109894200253472611536563549406875874447068789931156834606391473801898106061547580396200620061801567759632211532202769053820442766384902928228544283111379144653664305786925454409318960353717203030101028259036691251877218398357986642723642989972300096885212536463658088282074698187256348750845951078991113594440099708358146965329508823567513756582528935006929232180323078568685684190074680350866979920511795767222452551155602461786956505679394622042932110041112941598475373455940614693526555335639789622779186810355474848346020812481358543020727994640)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [32322569069099636365835,93912765687858664951305748430216999267981470341947,769333376336532221692851706008051911822209690436508516,5709649626614249296138148410325377285687843699,769333375756538618635797376778841262735511474840935326,51629138010981338389958177402644474077159353154092276792040361,51628377710592687136727631232637485440380314902678433412029356,51629113491048298603484195467994286927024728479914931890035687,769322778442393051634897257075090266588238486967819240,51629113491052684535671106131248622339596214431825885851425777,1047162329186510762172559767017188576347963627741445783049443323975728433647401383485462944767]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 74292026824005958174416959461763091653477573001216401327091200912711514313288043270272581095768310825011911617350710781224693770315326423120249140497296910036512433592522729839667307737193294243357601347227923362552570278019450392679390638488367350437642743465217738804275400183142167889289037552216057872611418473135103194647338997034824396198012537547853255759575262429525807684255787014600506729612600002559851641356536667660727030482436346080162107571568027300212929250798284300092968758664913349147342186441931243107773101713525001958159978596572973494450057900522425573524733756436462900800388245084176711334583583273177302073362351844963662794487704942679023285467392359165610697041178588855432691985691324098538703052615199211108662003802824525165996681933703007935405385798064426833328166723832097290584683030523450073438872533141419035574349625773283594617922505206089114942171616008157252182990910023513554394486498683299032728823022165122029591849066716427028191030419765556943853479084367965363867874721800777512114638913835685735955203395922739192518905647533056388977731717039513738701515163148242134248099485398291418654591841399530545137101136885854249338144972516958153123376326686130355558785339077284471152771593767142291665424028377942102420698466159604850264318149077627906127545453345680522643278861566424713522077370587366483109748398005496453762536934305128352962784149527831618804974323149045934078069736023078108788781572345025771788323127104252344753058325540869177197551350374929726200760754772455715394338821683285225678746152874659257324437147047876765009926054766532276255324280103476239631881795342918334029087224251154405267986838594915244951807885892845550921016581110257722417791745113167546708285819001719384240382906878785959351892959022230520363991452215862354116262767492197517893675849054810103628441840803409033160394666709131425590255300418127327507312419309292906383932706586013881008509821069504976113187612393116970075440610494339365002613002981684078243448289393477620822738005198688101701913846866039578920394467817347279886843362564416951704528966389266846935043443439444037698415720124057420012335298724303263564220044621589150318628316537148572508058335532209836439615513327975696124422300777653385866629200774139569381054461136574615698616664304174016770153953874035587461088021973911624159145445452954767301536752113535961680888809683776325532970782037762069406745486565485518846961920112682331094250153158746418629628357356542512432359026347105929597142047930705630535091516976369506367544312759757511821627932723590477554812326080720477924893950853558557485702738922590124769814009354086540618728396804473018685756391346635583293025385482202677684953224726146480779870936694334866405930771839083637728593974481848996448969638234509531996987852583678789095430815201648178879561808364064)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3179184777706134175465432161339,3464762923568592005137803027432479550559767653020112907752865346755648,23319422911065019685990,11463960643955150524315198909921068879348899021,2832519253416520878227651763407,696982702843971547809843369277776825294036,6302367044865957308020232332788500646625361416515950615765,297422760703314519340653783,227305653569578170133159128,422944693210774458842582766060547766424634869205416539065964436698,25962752060549764262578407898848475,85080896283817784868445319669868371165,769334106507357284752195094107414601268192355827457254,276871759909884336914472167,301050276284162521898818802,301050276356224514788039955,4238861446611476676781947231510,93911471977831183060920351116439008269527146667290,51629137972071414923822880741982575150440549139660093756153135,769322778442393051635059516345868355978190958314757464,85080734143383198392956350007671037273,2476107384224474260752938999223,3464772800613820619150583095295323353799088022662739293654034322693562,93912587189319004850204977184327215072734072905190,769322778442393051635059516345870422878227138332696047,3437804625619041070551240670741378430871157752007597482283541790563839]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 18216929932068462634459496107040904038326502056561339179587582126387924069833959680693039053653504250009468410291046487125198647973034033400830235640222314985313996127221276783334369696050833708349964384940637547150494675796550003736940598480785491925427264167752996149063926868228686578639985426060864833874127603690801230377462904514281146960729504880314642918676151550185673935664293682399478544313981268097612786210793624139486991258111550831491553178000037223310802945549487245683473577435905722051300432272013502425842478389150579504362642849692133218784612498640054267193388232731494620802073506312911401508515702145080692457476358042584418377376192824314671741959842615783692415065126992916328446098347590223111188256867431987346440059004998651182890570373697954531542231787155799036736666822319793644324461661559310910391152779420430552879039619088089903365704533503002798140793126406203799156047938022326032410680408057644123382558276343182568560831222968344049426907074227781652920754244726298080657214356715565436636378652762790405693523317056362455041454398194471939541717133079663335712967277147023366097130057274164308342404711975708759617834232111161721267468907753965030352416011258941446726115488529726863215538118506895628928545569040590846779406664319485675155839913404744950034303119837222491402423948394353499733594766688006469095078873616253500041370007483897509810832944668609127020367888595080263346542717349887025748931487611783727238431774226716269540103944977691915622952238095722348169240756873423469809680434112786210727460349975931966114509102332102674549872623520262493684724557605999596693577221469623485456927996188009179134696471618022384297851616474627117009828295426781871298079531048132256861869131897597518046650283975093881199222501250362123895208028770582531827262334735180131321208621361504343419744242629074109311913889317346033752812034563913617551243378230972483922285396922559848746667313464638523183745677197858048380146297375726438191298650512080306213900462297253193372311906095406879130573129916543055557240713040896301774566249484966280484393331140774335659462713567424864247425071641832748480386454526699775740417776220634864601081334778948509006604593192691772129977558788075608601822059179265665115660481204320604673263775933825116631604787836720691024160254463156934008035979122684467526022090902438374223106798424078196614211316801224683917515426381932437522513510518044167065557138399414566552524651100864400030591261358712789740457039040252246744110568152492534344059286189998494384177206412715788779308338623427096336673595569839456070550633063495585845002537270337674763040405776382380476664847127605113726622811675850735198775976547321844436748675363084742544737116333331656479678325076643821404953711493781981833507473532153394172655034093900804810017282818589104409427099672956956070997485010951034399797670182729837621450616651000363165220336244788441737594831310329460322245)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [227305210955813391914638867,3763492480380958365525756190229,305895130102515090966093335,4278471909355921905637561998873,25962752060549764262578406019800602,305885831952626452662230566,51628990819569301790945510151510682579593660182617732152696359,302259202175839142352952879,2693850619857224027070871641649,494463352555136346871111218,86176734771,45749042318667342388789,37339579100177643249210,3464721782338263722719858761068294006379781012865694345075161806544445,9637101283743151534408920841600040909833262188409114467903,10004900213550964860414924128116115123052353576569834708544,3464721778320796000451376596901857038281161729458185235038773274943047,29856974723800339718409384119148105,56377825827973983313482,308303093241988962637880907,308312980876996044913450573,28558900526089675608296524681813583,84415795567515961177601501204367515220,10304583293723303614053386203897435,1257883702847407272653900193372,6302367048885086810682209524499537224592753042307843235426,2466273990020326920764349259366,1822460534305670535827316448871,31732093114755835895401,37635321559668350361198,3464721778320796000451376596901857037794413614368076752202284693069424,422939670205175293389849615920343441432973854110478240132187430515,26714002281350650699380,422945898267194067472870610397104411443348315306875374460032392823,308312833789489383155113594,1822452069758609631605758140027,85080734133499023252970383310095785601,3763492480381408787072150281859,36749301304219057397387,295005499630151181096885901,259945322245334287285591694,3179184777706098137872320175761,31436548886215157980821,11463802731668845588491253798429559197068041882,37635303532075701673629,35126762546024131370655,31731696813386354171552,31436620998791220076193,287751354254497071139167906,93912854798261387217682675612946486894872109653668,769333375979720298516605164284896525936846618152541862,221258367852090647583956647,454574852247034997724978856,308303093242002159461670569,51628990840523216631504175099750870212487766072348081676230314,1257880076069948437562737532587,6302385006356373892068222584554860841716080887916284747436,3723869934872273547237672099501,3169280050826692272139925954222,3169263123504034425896656477871,10304672454427731124352693495111344,10142413177600879592782470374497969,10142403264407387126731452154257076,84415389889574636852173257515528232629,658855790409771905004532527396740156858038,6302367045962395947922941615627875198292901230161939537592,6302367041577088007633327259771999275209375717668160937658,10142324030199653918879105344380604,10304702135972683325216325318254270,9168609895973645505203130618912448,3763488853160777663870545043137,2268149173217337386396398952130,29856974740725743986920746115440324,28383000808003960835697677081820012856934662810598411748376832175472058053,6302367041577400332402311201927078532728592599156362976966,110348280337824833009084591246181799307020939501257,3179097725453571856390997417674,15603719709787979113956653108623146318174912293591599981443307336734833068453329575628,696982703249649508479343382827343434718927,3723878398533872721526152502993,769327529750130863787931942024038969162678972542492370,308310325320560923475484371,232139142824168157881966293,2416720116099134412852191731415,6302382013201020709179046395414634941289577486558468382424,295005647204103772118818521,166173459780896683451999504693614681818,232139142337788195829587675,51628524925955447103712272487081295742576423421723063539343069,295005499630151179220852447,295005499630151179220655843,769333741132116752019283953256065898296665318068985573,3464764572889749876893053957823850402784877818396782188523904965156584,51628377710592687136760298339861885623307855483876536483192553,210378477620868030871772906,270824768637654675441983211,15416493386689754300513593473179374,28383378299918468681054949296906522994122413780825572732018887458114903794,769322778442393052300484929479230030538280435568746239,85080734054267234994841383487504129823,268409131580566560356212513,3464762923769459326521421594312975338284088263625470606926063752060706,6302367041576151349107746104856479599112596804649486786343,422944692965566191376479155769297751162383326634196801270905708345,422944692818446618722112368529005820804935781190683196127016525628,6302292201000083878999724713396313600977352168894933376829,11463802731668845588486416619375449214530494286,305885389230755488955801423,328834907061401578908131153,2525627403647438611418224435026,308303683483742931675684693,10385831803403281015463050269531992,51628868219926032519836841483748391687225395477499554915819362,2495919259523102728636450873188,3464721778320796000451376596972640423629027398465195017949316740685669,3464762926381027932495150871263801983765633307775370366902431087206252,11374741344233143026665970424520516869722546032,17688360975802274486960473976151923,232516414446687964953763234656171137554945505445867240858359355951372960145277,20852803126980523401078909984087936,308313423580830612897832833,11240621047135090372540398599066387639071022982,297423793991242609478180743,6302385004163452381056780756638256971281593089391332827016,85080734143383199721626390246577938314,186110094350560027158496717833534414736,168167626293144642125332160143993216913,6302343101084856097534884335851499215624445310280716918674,1904778990496676931111096298609220317950895067656936502537197199787437706173620122,287133694214766172141049007438925537181,2139352630262322930508833759135,769334106507526082086557512607442479349944677421162403,3179143669062061910571241381797,25317308752757668183338422135050425432572259131396226293072023505901489172410947280817,270824769051853881242329011,28383337866582896591452457723249685829136204735467911171469198139897913277,1904773562190124992213882007530891314572299403454760099516176137473621732734509018,51629064439225679131285618012293632925867779856744446785101788,6302376030178737443729479094446010756392475371014712598494,6302358068323213233519040819942869031230916026212917059551,2466271569954772120498770583520,422945496777867321294646828173645515847710227309897797323684454370,279289906697023172663287780,295009337021345648611598309,3723878399419406447471489753062,36749283285416058593256,17039076246625870066642097822867433,227305653713693358209015787,301050276248127125394169836,227305653569562776970371053,769326433623919205145881475338782249572655316405198831,257528799204083279516835824,1852177139729827581602815156209,769322778442393051635708583178260937619325470786330612,51628377710592687136765748840070016911743269321449281458413567]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 230593200564827082404285686143332668042789458445109177051262753002552649563421642418704394481282303201086976456620342154345267095608471954587857207347138268215801442921497912593458679357923086241547027455454061320250771932342054975062712550420791058510175570681954053841074325509138937418484847977019557180316396841680994291370101393844054298913901922980825491841752642145810576584829442768750754192707465487383363401613504320544557637634717840484747183933365438463591644934608476946185233487494811534911123270025601499644009758142451483319157946582096500073962154100069739858239470212919661942505432745544212629032425429923842012964531961140178680143917667907567976786405878080648272610228797310117315865543778109897199046623375836807852172851705339088891868644904803131890363079244436573916171758432945224307979968108315883507435228319386339192619055478196267263435732936531498795899078670272645405033270016781679672417557126679814222162538256096715326440568570897607691953214394400773415746538381801666096223783881041530699830639193528701562501642942983275310200407284975555953529402331120349863087429360443421919474895834379495150487020315825866214709008390194845371400078585324333483146574249733772042092734817078105142845379023813066306182788189666879283910991051674006800691385386913251789758592028858886608657142225664561077716431578943297591370195063689715633328672904987973784597816966549842631666091672345746224104941032030107978931189113488673678363437868272133521136026469837120880035375621341252057744132603347393745117549323500135794279574008835588869083922808566493346103464922213486396998673015687655376894744252465242464674029600322594568985899352368076344523142294952307337768323001583799510097604121744323366264432349233163383951903967692550154161262385773796435950591612248049852140630676698239313607546107387312453247196111349185899541446972944233484187238075062447698908625963285580680395389107385813913700347028344078195810547083777033657616652868916846814097093451168383159771580452455136581036332688334164468392002296889580814928920073490035999617989099518499484973006765601146751075729315963091972268862674757538298975800835591121306070870949529170483307650445147501313103844249055972324550262149383319341131746165414181173304126797614169746126159519882126454975994403108914595985035172932030534442303209649739105350893491791173536631207286123285808801165541042908280698089067071120247843337586485053296759434404645912485043137070569267454469203954610935451560765884555164329244896586805938046006280366529485141297386587934908858375988250267480211883121676490154879821182041762724525884188825780899974968777216151792325705051822697466104281629485761038870485335818833233858244848146308148113862433501714588628545702078884075073164402948186493055262046081641607269653626992042108206484659477037219377428763355831414011835877674412533951395613585274659625580312542304530574538464354859717553380191939782538038365905469368220969258539553416421823795719691403154968877085241896168606387782394000125789755194208281498932156979613889103286132644669469881915751270762203870304976630526834919241449858940946666133182827440479219509916388894968688556426245869684703182060183297956842269210619182809416065186176145250927639477869159013575220217196710990137149633197962864783482807255808644415929979795506350349327418923662654275663922302569888595507057374337491775890066497890450246020976319086651373029997991412694684414331711536536142938320064390643836024378559254719348830518533193832028090319289860597138586341354985434574577670642500115387344521759054160)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [166173459780907564964967657078699663523,422939670793668547955288073578024698297210686701275258344015536304,769322778442393051634978386713504873233942862349344964,769322779379051575221966681046498691488285930896629958,7761595871243319678591300346493684128935190730,2297877871589706013920465166539,769322778442393051634978386707455521048626174539210956,10304662507381364878620179015966931,84415795567535306352132763886609211605,37339579100173347758296,287759176754980183470481625,3464762922363216832442983341223876499951903537004763297123487612018907,2218596510582841272036716749025,526613086720496526176726855160548651634823578393845367307081097448,11463802731668845588500925647888477984589750583,494463352555142944209477944,625343360846434658125951987870381890349215053545358899109267120445,3090491791108113791911428483282522635812027009471211018417971361761219674558898494,3464771154908346999561702934520261324858775444372967252067742328955232,769333376871750125067184290211975362693898193239155054,305892915628477941418533231,6302385005259578609054957945300928953902618370483827384689,769333376871750106457586661403700224546063371717714307,3464772801215980985116066731286841306153720696502059970987226387849660,769333375935118808119300489459200057094832188466536920,1047161830891606382533671988137844361886440966838896455389576334931546513195684569566951973341,15603882773998199798587685546720205935333981499150207068827359878638092633278260847083,127827189839473622000075840111353752835196097855697423622760185841969177871028168139612671]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1331102749991847866103559721560451789967056134601130535207035560546842837442872164975144852399558880905622963143797745622923502389839217981666165978971023373798618724227756326270310415865781062236181373604050321482731480307073186930267693632362199071179583596053851409792731328228704995856017040136551829186599311656037972594966146518175963245723566714027919656852110550706858687862657733708040404446737134993396439366202923884882642760673434240165456469228514193292367017527357156854209587049920277463192530632577633053638661660127270469025872655123817551031245439116601032632445334783399486829771954345144720732883860635300084999638065102469222882240506823110970593966643525562214825753083462019769165281216488613398074512428619100506603593393315633081194195951683638095234578951839043756065741315483664825931190817081167585782991789192065558784700828304314693818066242283609032357993063405791112945102092387778259156092217741369639237355757348700440999945142573926941860724526497238723652219238131237852868913719640661960892195722426395204747397994352311768333025315384745963307910599782667093422290848994208719077845339609681138921516593681498404013230665869230741333324535303497801184373765619178451817812116499570088146772624683990833274199595563171991097014027520454686549416773769420140097528739536961910992195046320064138099191553659480763543124776867957761109238885040321277195161407744593741654344938700082872994541997023796908598436820778950034512644518184439366510209131782902203763524885501209517899722650697306884189121901200055004213924377165219634976271074661556759517232503220805209260881704364580732464069105868803106612090248972402905548785613552253024531523230784591597909530707640590494029326088305183637157683456648065030398718103118322785285508190139385672871462110724838974084805131270212601561595640048524868228079734421426776905156623950213530339751535267624066680983511105712871524224562718565397301672812463051703079120705349110619886819184657034986733676280266616898674201953240982823833809636428101788095004146682404409166158699896731471314937065767074478580767812598569482136442287509671122517601454460108886536578164360042018714476552340945273156404292297168955604787563327983903998910272926444126897778054876077515681345255400967762137732333345440236336069781665419889484363954188822150270975827932174068352838053043985654334693766436486124746062230398548478495738996001912273014183550064437156466474149367938342121384627835771052285040321131007846877082915975791818125766503979247851188366335319059710197923894011878048355242541589635722853722960114163201869209507927133138614100921594221442336543064772559661015861848381864542888182462914125652981356480850686785503646102533542605663367080578572353697114618531699172853872001961008662157822814000643301271640020326740782560748718650869191808041035872185640220758919585293168182213077072881080102395836878462393583928872897578146201617396)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [11463824531008382148929813412504143582387905468,10304702164988673973479291074094015,93912854956176999188805913553904521466635284259791,11463802731668845588490044872573836606037173206,3464721778320796000451376596972648399970627104460015866399279524750296,308310915688428879440487385,93912765622524450502485563445544222546261326570464,51629064439224216915850212861218589833811773827591385119728634,575683852395049935953176819154367872828052476922861768726488712753579668135148799190477718578373654979583]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 354838148553290809443409728578483941697654269342235882561708704270341934708681964677108038858614209924838528929105237463398493857262378013505299838221673790686150765914985156819911635979189765048296522094250431713485672155313795408146237424471234426549976149339257218746355830409318886805165098027909120629927547761774354653620712230540070914168991975118868061053025781437818188054704723562168250818091667907849179956833807139749152023728072259159594348074456376888091140778213979369669908248632436839614024438890224224370491129280270994470458087026541260637042359631953856018577113819027635510246174918813851342546089371564114766848580669591022758170339076387519471364524484706100297046428043623179184087041852615943707710568427533728486028111735020113034745654008126503062870876340055161021506938837626433133210877757524843197003590478144625178233516940376413169868934851053749486998273350796563988162694644671510649017428480797503860236205587845887431896547505398908806585684554065914191398459024890304613511739646285902301397518278209784789341047904337202495726354153638809729578843235688681174509096185933197397009865081214222536096092253890471359460186875154430791273799267174708183826638943757120694246221709386733836567570194963335743437907261987083316008618507154050646329285928070340443294604988874206876251953384249955302365207493576043771420178537110491432393115279311694767677254047007968171286397722605897114546115586426780613618281775497708419490005960570752854319266455246919296109228969005634174257911887187422714970413190256118532915976616873348220372674814292915531921666977615044983240061451130011218693927222929818336981476147440947060996600497672323623284987614848378549144712836410177281808716139213543929014791496224631891822086346734915720109736277484741002074272765116018474768556843909170940590517432612086365912751189959897980835309767277295947981478447206153296542198054102138877955712128394366997867693319273284738701950705843774391134443175177449359541173867862813189775965373276629845526801211156398225422015415206189326916660008180892071765556883782143089945229810974044075935357478995571912513333029885251196203233739789533257413466461088608501087027973893426181269302535024240478734515177074172412144154660455204273152233995923079495006901126374378531883920595152043839098989944884227842857503808656567650511660423728135412521453864605629024864837819995942855818182955144159981802286538664087432122843177719615474103823349948674299899057478115077317844278026476170988615760037501626578663131468642700480880712613418279053905935931753516168490764449273231182474820375975551389892806094035314307050030181691445131669033466194221056181288663096864098752169114169706016000885007775847640444842932286459572529777424337611689574305892171634)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [11463802731668845588490044872591930169383855126,11463802731668845588490044872573843203106939928,11463802731668926757755839363341571828716282936,769330087957848227161285747715969374365708457914672432,11463802731668845588490044872573849800176706868,769330087377968962302911460866471145345943067553965466,3464772800412904317776418040557336289037862229547164107966379724252581,670529650479355126082643342343235149357714134248334785,2592650813991313619508794690139293089954647572176312283737536848319684570354709151194631799181108519478258017678503716351]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 645510065209616980751865593458451591220410994384526695794737349774557408021116444328006440474382122744425386927979242480013421799526139200650755063475874201574528409304517575045934494518710043425664238964047439844781753546623070144229253105071826445490304223093264432639759109563993277554989130951717759195166723199690034262161140328255712861139328819674312337258105305987627461335727231889218300853995116743309465621751868267025768697321745938280828879003378476575064105446699423284111542760594640036190664129831455551962473009393590650577557451141793136976945474479551492842011233229820444375118133071713552115827224216837401893354766634430602237451839036699503715863087932017377047932336699683530949830249065898669580784216607828095934549833658591966354214500139131365456183451772650795876453058152675318876290874682319161698955325979354321382676054219936932439512142785483521342369748253495914070550790342187143655606138820411818582093945441248641189022168896879921924034723974211201757132188635273243509712405335031132590782212647382094623687576786930699843795298996128142371445407161317441609357798323572386249619449267737919868815616633695185738127169477240029778844563958522136177741098241421489087193913374712230348819614027507502840706234159992252025769952630568538862153542541505613344221296338769212797636829658162623452867304007508481449576612519655141569217726287702501263402305575642791170413856594378091911435600888366187013280589338827986117138798108011877183233874741676453148533632196817901132207480352228894205681479591571657553189917675880394412825626411075402720738591956989749785011630658036298029239223353945081785820175261994182043130293092264844376303467840165749257137676086889395798357218788645799789670433511171224384057476644037490678718996268310872718665848936525061219346897207879525605708597425151113793181133711651037351303971984209149150022817561970453458300847172656903632516357202696045371624363372425929711487158754678300552647582825431569942418796806295415896599004974459881847351097532437946054221350771459122923320987873826998790981505897671652040790284287381251465366093422661060518961984282139877537185002648519191297486419412114739627580123900299288719706428757123599196933815538751553112590852437397317513828488145066278093984233171907218116496225723648029300298072039249981877827934989930446437451045637226518404052563782545728001723178613109949647466678310437813881013858281147376200349865684770729170887637587466147610074355219954176299633863262903133560055319214578317771812636132384264408335016937398713163499179764467303262649809431530268356360102643709236302731223606001417444082954565228971411730639516575664404115206387195387563012641420562832561866052101739043389365742005136288160480816573386171964096252733)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [11463802731668845588490044872573818995328952060,422944692671216286530732916082090626744308105674618423079242966785,51629137972065932865413417084429938349119167580085114486793994,11463960643955150524315198319408988962984044305,769322778442393051634734928467572600417626916609304344,51629137924163754977226510321653884730878769592851008558704409,37634745028553745442590,150208131986090425764256173550709674672464995870051269026886287176748745972331482234201906,11463960643955150524315198319408988962984044352,85080896155033330728815108903802218361,6302292201000083878991748128001596033833180862161155762156,163510216536476732373942796411681875950,6302385000508270871242804748227903001973355497096495736822,51628377710592687136700400665075931825840454076734084196050943]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 576017263106429670164454697178870165132206482802325846835693560690034489617366985056953063513760149430729724645579435273739013686827611937962976922155194130936939301491194710835004576642025145608784088654486375593754429397498965017456318217102864663582185444047623362402628298056287840331357307376539440620385562157014778138638006038776624152063161278885314716407416447863396340599803156833953766864181010750775797430858421562285174446060922317930365237382782658278276087929522399162860087129670410568391350541488043243419920996296872219667042532884503888055709864158158776247058681613195906034584337075915378283458058354543531230725649795912923702204042193089001681510781615267544450830580564089331655038365385667122454359535349876223554074421502094557929515071767891529117840005975269047102335652848636968872927126542193436641818627309276146868343836960550674076674547343360023469706179561595465720471794433845542170401901033846304385568305678700019943295790216640339083066591344496418463609990816037855615431924632786683429255372453010661445974602228200145658245809073533169730835576600968531456375475772691977025754787582893448157201549726166644907665246067407157469913710805765113342193767277440005211785139828570261178833418973806066922225160461921171451807112468504205461197107996952583247582904551307932635975459014819315590150135430382472868301295599511894111718692898144255513023379249207018501043500278973411352307739695687210041161377763522551553682107447953125595993743436678054952572603901084771217893038234982291372588692361564700629626590299665162199515074231452996081550805578085298244108254343176496276860428769094283895471126680740879938820617067665663971894882506076715970374985146839444187661510885262958471308218178241450549839650934087734594514641499389252151016738498945464661893557238387642853225202577588488608582745655472708228378960666359741046190457143775082646686915369734829626043379377605009165052558207117095018509498886261815556565096496092200994980526495635695636428200617226054937747063417535543598266737187528356573657967149207254228396426760176518001847842568090532910576323221774796780486880244187925697256149448640087226271586277218361046518770027050551630167663944265037670311618556189994543967155252728962577203585973057476385915318400319049620949673537977905222808096959542492634738090549134315899038657753236302879265254974283365372326412984465608595759714129431349557398418699095795336160810309288133039053578450839807005269144104336200100823029025891716436556784641268138210033299141280901047743112284471894961280081971985530019626285586579529577874304385033439643341901358565253483899278630306727050237307002673689867122643424458272300157694690140259049134275464647846379217398250488245975045958107863180648592370318958042918840627259686287016954245004040006900165742158246216924)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [93912854798261387217682670775471870603516592793729,11463802731668845588486416619375449211040704733,11463802731669007887394253527085140291032983865,11463802731668845588486416323434758763591215418,769322778442393051634734928467572600417626926005758270,11463960643955150524315198319408988962984044863,20608195903425058517593001971984824,93911471977831183060880722522759378491325556206010,769334106507357284752195094109832452907379814212839867,6302325137401205813796153268082715387074257541137610058172,93911471977831183060959965197696717033216641608125,769322778442393051635708553462863996343742799656790462,93911471977831183060959972453022738324849920584128,11463960643955150524315198319408988962984044993,93912587189319004850204986855733771989767471507906,769322778442393052300484929479229734957941712535955908,93912765595280593095190111887925035488884471114181,769334106507357284087256528146114518313482132087122374,93912542587828607788958689275415711178117038221767,51628377710592687136700400667185342038703551310640609406233034,51628500406026062498671873302637785811197209632043011031706067,8852463566819816438929447163699082607820575879429760362964,148883921359704310229980788909491628505,51628377773450776610556729816064942541461553016654651960076766,28383000842560560973842289012826651480818474251307751203076680175556995578,2109675919241089761097036900861,24502844439809812194654557877774847]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 5732282249294544570054643334177793995920561360338592831672977694200517042271025902396751941873436146106545120998132289836991137076239493690636121165302466250701815121820724935271638586714623590809535732919337979260755203396388489302897210929485265819909362794359607197473818227585491335730065367824131813259367508205326814450885045188236791168336196179729677701970433030171034206597160682478424986398723085907269435951159539800061296838926251848269827392361489668066962333779662071243202465457145581018595231526316358257184167987505138832987449004807547821865469676295733384934563115088457777192612640407104861926148374537135891755524231524771275574966098386704676285929822894249742310155917312755148275757066117166719954845159254540036932478940525359742534328614663053282154965289629437224676305367365796293952813682409348341723792844649116670158132299941818230804768739654952756744210258829430891418477861586140622759309830826494438975730493461654431924528161842732872265362222035715589836292738697589741584029510622446853587134496795852446768422635096926910074333296666632174739231138158115248671787489293586033637838316871376853334417617254471432762370145415208429650966453189071351911293645756919968136629277043409816809060487757428181539479694141133888446158384243011481366295573947354067268301056885703332461104087429620252033699470021616666716226702512744657503758927252491101734351077740066000995341623507467635229388861565166564984752610060724770791589498558441466312040884852076747133095304952368495568273304471834739180550658675732111696259501000328297695617167914559270383437355306536403152235295194329482209027902539618122895874487869587085947376301613381329103574667568587648395824913944874046012222496112872148093787290259023206924376730350340327931255075207196098528068608757299694494441864323773271534336868647264860376021983066843650270358254724930832732342077801129685412243430276533809790274357482807990365299072861070774506558334874016928602706387471181351802779977062531186834884116307881437805692534320762653445181027077923268541994509782440599317531506871989171255622635305907818319372341911109087450357240724982313059546236757385494794840847929082138161407148886942788503159718852646340803089106911592306772387265403897615099536161288918828231019333617041306372002923040572784413396673971476156678059244900249669453744439868303938045725551765907429336379178189367921761475330590284423990418634301360998033760084316565109427078911520787718238725345479270049064818596580663613495648251946568975840459658619558419849309163654297050988608948485864618104067425573636433407276494031240530140265476451158489024819773143484209343269045898745563251233585287466884466980983009502780427210953078498241820140156373378706911084150484577915494386879572290136114952542352037103779121496877954892002829557427304931491088302398722222960112569098592911171288451971913574932436255417933177492234855319930250188506966541960678055036807368575495985018441320)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1399389981893169627500783242606782075644892]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 477 s13 10752 (Replay.Compact.unpack 477 10752 577004166476368271072662678179966215973136637487693212450057531916153077155047938715096735353953545630260120644773574833404802017055719745981181822682727325522201356452481235484381280100110803394943397611104237976691316385217891207990081248947372841875525515969590085340069322825213686395131881597215608408513970022163802362062470729425575718748949488902330401294375575263613049139328074745054685986308844438276338639993124197742660969816189183436384944448739525722043095631938185107503860999964401399517926058715583948985730638179805919170205999875449087956905511575420110838078661165010847412099176968655607551139863752209135539309833252328214860961285208470842946439634731365089962837841895829065626823563981416466939110936274976912965154627208023108658945850461945837808245690717599501392852090421011496140887313706600845796882096999447017099181659251612922921702920743881766072501239716411849233404401169829735949278026981381409500637653856083719680049032989245179039320989370475818951429036163837787344479845110449813151261574456348671055401580885698717198283889356663577057813809875392796509427058937509813459811005404353605523048230399602619361774107820278234718864226225362424672510678490109582840508120472977159446398585357816067950368676493559861814411609598100999799866137874823521398396471044721381029177292108441581830714914892209845305401942192478464803040983139167326009728221171038712457689750020924938102361143046505174688133569312558242511855317930029344494953505484610564182857915843761347953286230622256550650382751528359729657714378649008055559396368153680548044977450464895373203591081833732331283506766926554942145999306037503019395788834155005470136687540568884760462526322926139885757082400764508704559046110461150123767680985660110732424511731463602127696872351692848711465454275245424367863616477822222453788502851280468482606419521353987322233998295971127387449258852272235683708482498002676648509396330057959810825424844710175524175878283940441996717861028316013118767862868424161835728320133176714712335659467884193937239709690990648017513547822404878532315014682629451733898929223864007644534711787559381340709896184832194674328144107665389151844769014925506673384611986489798992038975353447825251730809024629604873547563257153496315146886602416650249177404841276227471591167427507074406234587558279444473404646878528152812562847840352716043725721037634809794346986458645208485444341442880555028858753214285009747234859026868604849020617404632215974516222622459291982739194882447210559832326109557161838922897583682643757342091195275659846103586416325865066328759444143402358741249740117062266753495284179609389316317133827669328018073485410145801069808944247472702723417338972508818384276156381001026885720695445644587374498075251659000281655016048704)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520778131689458798460220791993474192991011942982989683621888 := by
  have h := step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))) 11228
  rw [show get s14 11228 = 231584178501592337520778131689458798460220791993474192991011942982989683621888 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have bit4 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 93 = true := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (231584178501592337520778131689458798460220791993474192991011942982989683621888 : Nat).testBit i → i=40 ∨ i=44 ∨ i=113 ∨ i=157 ∨ i=169 ∨ i=183 ∨ i=187 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520778131689458798460220791993474192991011942982989683621888 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520778131689458798460220791993474192991011942982989683621888 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520778131689458798460220791993474192991011942982989683621888 : Nat).testBit i.val → i.val=40 ∨ i.val=44 ∨ i.val=113 ∨ i.val=157 ∨ i.val=169 ∨ i.val=183 ∨ i.val=187 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
