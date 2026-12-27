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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 2348900355) (leaf 638797008801739530532833755139)))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 7147429601283) (leaf 20341569134595))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (leaf 37935634227203)))) (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (leaf 1105927))) (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 1122313) (leaf 13745036271621)) (.fork (leaf 40133852274697) (leaf 79791760605864921497911300))))) (.fork (.fork (.fork (.fork (leaf 92918464454789) (leaf 92919001325701)) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261243017) (leaf 7379382255801213173892)))) (.fork (.fork (.fork (leaf 1138699) (leaf 41232558546947)) (.fork (leaf 41232692764675) (leaf 41233498071043))) (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901))) (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (leaf 95118293049477)))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 1171471)) (.fork (leaf 25840603766799) (leaf 7600770206283894702214))) (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 1187857) (leaf 82208726765350394861289480))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 88520417992841) (leaf 6493974569610265067656))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 85222285795459) (leaf 116008611373187))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29138736029715) (leaf 46732801122323))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 46732801155093) (leaf 46732801187861))) (.fork (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)) (.fork (leaf 86321931657363) (leaf 99516071190675)))) (.fork (.fork (.fork (leaf 99516339626131) (leaf 117108525670547)) (.fork (leaf 117110136283283) (leaf 86321931657349))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (leaf 117108257235077))))) (.fork (.fork (.fork (.fork (leaf 99516339626117) (leaf 117108525670533)) (.fork (leaf 117110136348821) (leaf 117110136283269))) (.fork (.fork (leaf 1237015) (leaf 17044108140563)) (.fork (leaf 100615582834835) (leaf 100615985504407)))) (.fork (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118209782145171) (leaf 118209782210711))) (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 48929945346069) (leaf 48932092846101))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 88520954929289) (leaf 119307817394327)))) (.fork (.fork (.fork (leaf 119309428072601) (leaf 6789122479188201341064)) (.fork (leaf 7969822190145161576596) (leaf 7969822190145161576584))) (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 32437673615379) (leaf 50031738740763))))) (.fork (.fork (.fork (.fork (leaf 85232590831888008332066826) (leaf 87421711769747)) (.fork (leaf 120407194837147) (leaf 120407060603027))) (.fork (.fork (leaf 8043618172539877081226) (leaf 1286173)) (.fork (leaf 121506572230797) (leaf 121506840682637)))) (.fork (.fork (.fork (leaf 121506572181645) (leaf 6936696433977169445004)) (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732))) (.fork (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316)) (.fork (leaf 8117414157133615890572) (leaf 1302559))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52228882915351) (leaf 86440483642843358226989070)) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582))) (.fork (.fork (leaf 86441664369572064459407374) (leaf 7010483411371519295630)) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)))) (.fork (.fork (.fork (leaf 8191210140627843072142) (leaf 1318945)) (.fork (leaf 18144022437905) (leaf 53328528793625))) (.fork (.fork (leaf 53328528793617) (leaf 53328528744465)) (.fork (leaf 88521357631641) (leaf 106113677910173))))) (.fork (.fork (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 88521223381137) (leaf 106113677893785))) (.fork (.fork (leaf 106113677893777) (leaf 106113677861009)) (.fork (leaf 1335331) (leaf 23641983311875)))) (.fork (.fork (.fork (leaf 23642117529603) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 124805644050563))) (.fork (.fork (leaf 94019452690563) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 55528894275619))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)) (.fork (leaf 95119098552483) (leaf 99517145063587))) (.fork (.fork (leaf 125905424130211) (leaf 99517413499043)) (.fork (leaf 125905692565667) (leaf 125906229436579)))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (leaf 125906229502117))))) (.fork (.fork (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 8412526040113556504708) (leaf 1368103))) (.fork (.fork (leaf 88859811120682653817520134) (leaf 100616656707747)) (.fork (leaf 100617059377319) (leaf 127005338443943)))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 100617059360931)) (.fork (leaf 127005875298467) (leaf 127005875364007))) (.fork (.fork (leaf 97318121824421) (leaf 92919941079177)) (.fork (leaf 128104447402149) (leaf 97318121824393))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128105521160359) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (leaf 8560118005452542083208))) (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (leaf 32438747488291)))) (.fork (.fork (.fork (leaf 58827831894059) (leaf 58827831861283)) (.fork (leaf 90068884478223274941366282) (leaf 96218878664867))) (.fork (.fork (leaf 129204361732267) (leaf 129204227498147)) (.fork (leaf 6862972516324592599178) (leaf 8633913991695749628042))))) (.fork (.fork (.fork (.fork (leaf 130303739076749) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (leaf 8707709976289488486540))) (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 91277957943849737030778894) (leaf 7010555477762724118670))) (.fork (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (.fork (leaf 8781505959233624260750) (leaf 1450033)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62125695688721) (leaf 91880723694654925561987088)) (.fork (leaf 97318524526761) (leaf 106114751783085))) (.fork (.fork (leaf 106114751783081) (leaf 97318524493969)) (.fork (leaf 132503030849705) (leaf 106114751783057)))) (.fork (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 106114751766673))) (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 1466419) (leaf 63225878454323))))) (.fork (.fork (.fork (.fork (leaf 63225475784739) (leaf 63225475784723)) (.fork (leaf 63225878437907) (leaf 133602945179827))) (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133602945163427) (leaf 133602945163411)))) (.fork (.fork (.fork (leaf 1482805) (leaf 31339638464533)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028))) (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 1499191) (leaf 105015642841255)))) (.fork (.fork (.fork (leaf 100617327796375) (leaf 105015642742935)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))) (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))))) (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 66524279136309)) (.fork (leaf 66524279119897) (leaf 94300641436780481776779288))) (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 101717107974297) (leaf 136901614297269)))) (.fork (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 136902151184567) (leaf 101717107875993))) (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 106115288703145) (leaf 106115288703129))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 101716973658265)) (.fork (leaf 136901614280873) (leaf 136901614280857))) (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (leaf 136901614182553)))) (.fork (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554))) (.fork (.fork (leaf 1548349) (leaf 68723570860085)) (.fork (leaf 106115557138605) (leaf 106115557138589))))) (.fork (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (.fork (leaf 103915996946589) (leaf 139100905971885)) (.fork (leaf 139100905971869) (leaf 139100905906333)))) (.fork (.fork (.fork (leaf 1564735) (leaf 34638576082975)) (.fork (leaf 69823216705583) (leaf 69823216705567))) (.fork (.fork (leaf 69823216607263) (leaf 106115691372719)) (.fork (leaf 106115691372703) (leaf 140200686117047))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (leaf 105015642808479))) (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 140200551768223) (leaf 1581121)))) (.fork (.fork (.fork (leaf 141300197744829) (leaf 141300197744817)) (.fork (leaf 141300197744801) (leaf 141300197728433))) (.fork (.fork (leaf 7121298999747529801888) (leaf 1613893)) (.fork (leaf 55531042054213) (leaf 55531042086981))))) (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 125907571875973)) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 70)))) (.fork (.fork (.fork (leaf 198) (leaf 4899528711)) (.fork (leaf 5839052807) (leaf 6912794631))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (.fork (leaf 15503794375) (leaf 13490512007)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14430101703) (leaf 15503843527)) (.fork (leaf 15503909063) (leaf 14430036103))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (leaf 57730333745223)))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 110514274869385)) (.fork (leaf 128107132035271) (leaf 114912455614601))) (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (leaf 74))))) (.fork (.fork (.fork (.fork (leaf 202) (leaf 817072465783336024931681452042)) (.fork (leaf 14698520779) (leaf 15772262603))) (.fork (.fork (leaf 13758980235) (leaf 14698537163)) (.fork (leaf 15772278987) (leaf 15772377291)))) (.fork (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 42336231399437))) (.fork (.fork (leaf 59929625469003) (leaf 59928551710733)) (.fork (leaf 121510062301387) (leaf 130306155323595))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 121509793849485) (leaf 130305886871693))) (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 114912858300615)))) (.fork (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 1712209))) (.fork (.fork (leaf 62128917192781) (leaf 53331750395921)) (.fork (leaf 62128917192777) (leaf 62127843385361))))) (.fork (.fork (.fork (.fork (leaf 62128917192721) (leaf 8855446076609906966728)) (.fork (leaf 63228026200147) (leaf 63227623530515))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 1744981)))) (.fork (.fork (.fork (leaf 48933972254741) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974726248130400518164))) (.fork (.fork (leaf 119311307530437) (leaf 121510330785989)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (.fork (leaf 1761367) (leaf 48934106488855)) (.fork (leaf 103367511432038939215151126) (leaf 119311441748167)))) (.fork (.fork (.fork (leaf 122610110881991) (leaf 119311441649815)) (.fork (leaf 118211661586583) (leaf 122609976533143))) (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 53332287348821))))) (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 53332287348761) (leaf 66526426882073))) (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737)))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 136903762043033))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136903761928345))) (.fork (.fork (leaf 9150593986187843240136) (leaf 9150593986187843141784)) (.fork (leaf 1794139) (leaf 51133398212635)))) (.fork (.fork (.fork (leaf 52232909840411) (leaf 104576584825608357357961242)) (.fork (leaf 122610379350219) (leaf 121510733373595))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 53332555817045) (leaf 68725987057755))))) (.fork (.fork (.fork (.fork (leaf 68725718605909) (leaf 53332555767885)) (.fork (leaf 68725987057749) (leaf 68725987057741))) (.fork (.fork (leaf 68725987057693) (leaf 105180088500219139439820828)) (.fork (leaf 121510733455517) (leaf 139103053766813)))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 139103053652125) (leaf 1826911))) (.fork (.fork (leaf 69825498701915) (leaf 53332690034719)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701855)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69825364418591) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))) (.fork (.fork (leaf 9371954918371161129118) (leaf 9371954918370892693662)) (.fork (leaf 53332690051161) (leaf 106390194929471084095537232)))) (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (.fork (leaf 63229100073059) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387))))) (.fork (.fork (.fork (.fork (leaf 8634112179769926238370) (leaf 1876069)) (.fork (leaf 59930430971973) (leaf 57731139018789))) (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598678058756990325784612) (leaf 107598678076771388835266596)))) (.fork (.fork (.fork (leaf 125909316706469) (leaf 130307766132933)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 61029942616135) (leaf 57731273252903)) (.fork (leaf 61029808136231) (leaf 131407277777095))) (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 135805726941383) (leaf 9076870068535266394278)))) (.fork (.fork (.fork (leaf 1908841) (leaf 62129454243941)) (.fork (leaf 66528037642343) (leaf 66528037642341))) (.fork (.fork (leaf 62129454227529) (leaf 66528037642313)) (.fork (leaf 136904835916005) (leaf 128108608659625))))) (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (.fork (leaf 128108474212521) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 9150666052579048063176)))) (.fork (.fork (.fork (leaf 1925227) (leaf 61030211084363)) (.fork (leaf 59930564976683) (leaf 61030076604459))) (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 131407411962059) (leaf 138004750229707))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407411765419) (leaf 129207851638955)) (.fork (leaf 138004481532075) (leaf 9224444023324234498218))) (.fork (.fork (leaf 1941613) (leaf 62129722712165)) (.fork (leaf 68727060930667) (leaf 68726792478821)))) (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 68727060930637) (leaf 68726792429645))) (.fork (.fork (leaf 139104127639781) (leaf 130307900350637)) (.fork (leaf 139104127639725) (leaf 139104127590605))))) (.fork (.fork (.fork (.fork (leaf 139104127590573) (leaf 139104127393965)) (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084))) (.fork (.fork (leaf 9298240007368015970476) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (leaf 69826572574827)))) (.fork (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 62129856897071) (leaf 69826572574767))) (.fork (.fork (leaf 140203773485287) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 62129856913489)) (.fork (leaf 62129722695761) (leaf 111225898279995991999184976))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (.fork (leaf 141303419363565) (leaf 141303419347177)) (.fork (leaf 141303419314385) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679251))))) (.fork (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403)))) (.fork (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))) (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715)))) (.fork (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 66528306159669) (leaf 68727329415269))))) (.fork (.fork (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571733) (leaf 64329148571701))) (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661)))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 2023543))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 69826975260775))) (.fork (.fork (leaf 69826975260759) (leaf 136905775538407)) (.fork (leaf 136905775538391) (leaf 136905775538359)))) (.fork (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 140204310421687) (leaf 135805995376823))) (.fork (.fork (leaf 135805995245751) (leaf 2039929)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 141303956185305))) (.fork (.fork (leaf 9187586568371679461560) (leaf 2056315)) (.fork (leaf 69827377979507) (leaf 68727732068459)))) (.fork (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 69827243696187) (leaf 67627683504187))) (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 9372081034554964132026) (leaf 2072701))) (.fork (.fork (leaf 68726792364093) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)))) (.fork (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460)) (.fork (leaf 141304224719085) (leaf 141304224653533))) (.fork (.fork (leaf 141304224653501) (leaf 9335178535360133824700)) (.fork (leaf 2089087) (leaf 115457138711704186634747998))))) (.fork (.fork (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))) (.fork (.fork (leaf 9408965512754617893054) (leaf 2105473)) (.fork (leaf 70927023841401) (leaf 70927023841393)))) (.fork (.fork (.fork (leaf 70927023841377) (leaf 70927023808625)) (.fork (leaf 70927023808609) (leaf 70927023743073))) (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889525345) (leaf 70926621089889))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141304359002305) (leaf 141304358969537)) (.fork (leaf 141304358904001) (leaf 141304224751809))) (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 9482770506747171700960) (leaf 3162371)))) (.fork (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3227907) (leaf 3252619))) (.fork (.fork (leaf 3260675) (leaf 3285391)) (.fork (leaf 3326211) (leaf 3350935))))) (.fork (.fork (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795))) (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3211529) (leaf 3178765)))) (.fork (.fork (.fork (leaf 3326221) (leaf 3375377)) (.fork (leaf 3408145) (leaf 3440913))) (.fork (.fork (leaf 3457297) (leaf 3490065)) (.fork (leaf 3522833) (.fork (leaf 3178773) (leaf 3277077)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408153) (leaf 3424537)) (.fork (leaf 3490073) (leaf 3522841))) (.fork (.fork (leaf 3244315) (leaf 3277083)) (.fork (leaf 3326235) (leaf 3359007)))) (.fork (.fork (.fork (leaf 3408159) (leaf 3440927)) (.fork (leaf 3490079) (leaf 3522847))) (.fork (.fork (leaf 3178789) (leaf 3211559)) (.fork (leaf 3326247) (leaf 3244331))))) (.fork (.fork (.fork (.fork (leaf 3326251) (leaf 3359023)) (.fork (leaf 3408175) (leaf 3440943))) (.fork (.fork (leaf 3457327) (leaf 3211569)) (.fork (leaf 3375413) (leaf 3391797)))) (.fork (.fork (.fork (leaf 3424565) (leaf 3506485)) (.fork (leaf 3522869) (leaf 3326265))) (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (leaf 3473723))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3506491) (leaf 3522875)) (.fork (leaf 3350935) (leaf 3547567))) (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3342663)))) (.fork (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3260747))) (.fork (.fork (leaf 3342667) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3490133))))) (.fork (.fork (.fork (.fork (leaf 3424599) (leaf 3539291)) (.fork (leaf 3277149) (leaf 3375457))) (.fork (.fork (leaf 3408225) (leaf 3440993)) (.fork (leaf 3473761) (leaf 3490145)))) (.fork (.fork (.fork (leaf 3514795) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3359083))) (.fork (.fork (leaf 3457387) (leaf 3285391)) (.fork (leaf 3375473) (leaf 3408241))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3506545))) (.fork (.fork (leaf 3539313) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249)))) (.fork (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3506553))) (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485))))) (.fork (.fork (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789))) (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707)))) (.fork (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3473791) (leaf 3506559))) (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (leaf 90119))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1138695) (leaf 1105931)) (.fork (leaf 9663807495) (leaf 9664782352))) (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10603446279) (leaf 10604306462)))) (.fork (.fork (.fork (leaf 11543085063) (leaf 11543830572)) (.fork (leaf 11677319175) (leaf 11678048302))) (.fork (.fork (leaf 12080021511) (leaf 12080701492)) (.fork (leaf 12482723847) (leaf 12483354682))))) (.fork (.fork (.fork (.fork (leaf 647175) (leaf 1105999)) (.fork (leaf 1695879) (leaf 14227767303))) (.fork (.fork (leaf 14228185172) (leaf 15033171975)) (.fork (leaf 15033491552) (leaf 15301640199)))) (.fork (.fork (.fork (leaf 15301927012) (leaf 16643981319)) (.fork (leaf 16644104312) (leaf 16912449543))) (.fork (.fork (leaf 16912539772) (leaf 17046683655)) (.fork (leaf 17046757502) (.fork (leaf 9664815120) (leaf 10200743947)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 10603446283)) (.fork (leaf 10604339230) (leaf 11543085067))) (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (.fork (leaf 12080734260) (leaf 12482723851)) (.fork (leaf 12483387450) (leaf 647179))) (.fork (.fork (leaf 1138767) (leaf 1695883)) (.fork (leaf 14227767307) (leaf 14228217940))))) (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (leaf 15301959780))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16912449547) (leaf 16912572540)))) (.fork (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (leaf 86871082516496))) (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 102264245534736))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13892714512) (leaf 116557896908816)) (.fork (leaf 123154966773776) (leaf 125353990062096))) (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 139647641436176) (leaf 86871619387416)))) (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (leaf 102264782405656))) (.fork (.fork (leaf 10201194520) (leaf 13892780056)) (.fork (leaf 116558433779736) (leaf 123155503644696))))) (.fork (.fork (.fork (.fork (leaf 125354526933016) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 139648178307096))) (.fork (.fork (leaf 94568603549726) (leaf 95668115193886)) (.fork (leaf 98966650126366) (leaf 102265185058846)))) (.fork (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (leaf 123155906297886))) (.fork (.fork (leaf 125354929586206) (leaf 136350046027806)) (.fork (leaf 138549069316126) (leaf 139648580960286))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95669054717996) (leaf 98967589650476)) (.fork (leaf 102266124582956) (leaf 11543371820))) (.fork (.fork (leaf 13892943916) (leaf 116559775957036)) (.fork (leaf 123156845821996) (leaf 125355869110316)))) (.fork (.fork (.fork (leaf 136350985551916) (leaf 138550008840236)) (.fork (leaf 139649520484396) (leaf 98967723868206))) (.fork (.fork (leaf 102266258800686) (leaf 11677589550)) (.fork (leaf 13892960302) (leaf 116559910174766))))) (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 125356003328046)) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (.fork (leaf 139649654702126) (leaf 102266661453876)) (.fork (leaf 12080242740) (leaf 13893009460)))) (.fork (.fork (.fork (leaf 116560312827956) (leaf 123157382692916)) (.fork (leaf 125356405981236) (leaf 136351522422836))) (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 12482895930) (leaf 13893058618))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116560715481146) (leaf 123157785346106)) (.fork (leaf 125356808634426) (leaf 136351925076026))) (.fork (.fork (leaf 138550948364346) (leaf 139650460008506)) (.fork (leaf 14227767375) (leaf 14228774996)))) (.fork (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 15301640271) (leaf 15302516836))) (.fork (.fork (leaf 16643981391) (leaf 16644694136)) (.fork (leaf 16912449615) (leaf 16913129596))))) (.fork (.fork (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 125359358771296)))) (.fork (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 136354743648356))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 4] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.upC 0 0 [4, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩,⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [6, 3, 15] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [10, 9, 43] (by decide)),(m.upC 11 0 [9, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩,⟨(m.upC 11 1 [10, 15, 3] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩,⟨(m.upC 13 1 [12, 5, 45] (by decide)),(m.upC 13 1 [15, 5, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [13, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩,⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 23] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.upC 20 0 [16, 28, 52] (by decide))⟩,⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 19, 31] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 25 (by decide)),(m.upC 25 0 [27, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),(m.upC 26 1 [24, 30, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 26 1 [24, 18, 10] (by decide)),(m.upC 26 1 [30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 31] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 31, 19] (by decide)),(m.upC 27 1 [26, 31, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 31, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 31, 19] (by decide)),(m.upC 27 1 [25, 31, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [25, 31, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [31, 19, 11] (by decide)),(m.upC 27 1 [31, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 1 [31, 25, 21] (by decide)),(m.upC 29 1 [31, 25, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 1 [31, 25, 61] (by decide)),(m.upC 29 1 [31, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [31, 21, 61] (by decide)),(m.upC 29 1 [31, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [25, 21, 13] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩,⟨(m.upC 29 1 [25, 13, 61] (by decide)),(m.upC 29 1 [21, 13, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [31, 26, 22] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 14] (by decide)),(m.upC 30 1 [31, 26, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 31 1 [30, 29, 63] (by decide)),(m.upC 31 1 [30, 23, 63] (by decide))⟩,⟨(m.upC 31 1 [30, 15, 63] (by decide)),(m.upC 31 1 [29, 23, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 44] (by decide))⟩,⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 53, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 43, 33] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩,⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 41] (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.upC 49 0 [51, 53, 33] (by decide)),(m.upC 49 0 [51, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [51, 53, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 51, 39] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩,⟨(m.upC 55 1 [51, 63, 39] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩,⟨⟨(m.upC 61 0 [53, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.upC 61 1 [63, 57, 53] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 63 1 [62, 61, 31] (by decide)),(m.upC 63 1 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 1 [62, 55, 31] (by decide)),(m.upC 63 1 [61, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [61, 55, 31] (by decide)),(m.upC 63 1 [59, 55, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)),(m.bitC 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 3 1 (by decide)),(m.bitC 5 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 5 5 (by decide)),(m.bitC 7 0 (by decide))⟩,⟨(m.bitC 7 1 (by decide)),(m.bitC 7 2 (by decide))⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 7 4 (by decide))⟩,⟨(m.bitC 7 5 (by decide)),⟨(m.bitC 9 0 (by decide)),(m.bitC 9 3 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩,⟨⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩,⟨(m.bitC 12 5 (by decide)),(m.bitC 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 14 1 (by decide)),(m.bitC 14 2 (by decide))⟩,⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩⟩,⟨⟨(m.bitC 17 0 (by decide)),(m.bitC 18 1 (by decide))⟩,⟨(m.bitC 18 5 (by decide)),(m.bitC 20 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 22 1 (by decide)),(m.bitC 22 2 (by decide))⟩⟩,⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 23 1 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),(m.bitC 27 5 (by decide))⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 42 2 (by decide)),(m.bitC 44 5 (by decide))⟩,⟨(m.bitC 45 3 (by decide)),(m.bitC 47 0 (by decide))⟩⟩,⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩,⟨(m.bitC 47 3 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 52 0 (by decide))⟩⟩,⟨⟨(m.bitC 52 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.bitC 55 4 (by decide))⟩⟩,⟨⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩,⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩⟩,⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩,⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩,⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩,⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 25 0 (by decide))⟩,⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩,⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩,⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 28 0 (by decide))⟩,⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩,⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩,⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩,⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,2952957953,5100507138,9395474435,9395605508,36243148805,37316890630,39464374279,39464439816,43759407113,39464570890,43759538187,43759800332,28589718409230,81366276542479,81367350284304,151736094461969,81369497767954,151742536912915,310099059052564,327691245096981,362875617185814,433244361363479,327692318838808,362876690927641,433245435105306,362878838411291,433247582588956,433251877556253,59379265671200,59379802542113,332092513292322,340888606314531,340889143185444,464034445496357,94567933251622,94568470122535,367281180872744,376077273894953,499222576205866,376077810765867,19596021804,23354118189,27649085486,55572729904,57720213553,62015180850,53959954483,57720410164,62015377461,62015639606,57718050871,62013018168,230921334984762,477242008440891,442056560644156,512428528144445,459649820430398,512430675628095,477242006474816,512426378563649,398961164933269543421546563,58794086468,63089053765,55033827398,58794152007,63089119304,63089512521,63086891082,34536232497912903700556,169343313154125,239718501879886,239714204815439,486040249208912,521224621297745,521223547293778,450852653797459,486039173369940,521223545458773,21745864791,25503961177,29798928475,56109797469,59867893855,64162861153,55570829411,195736424386660,477245766996069,490440443531366,477245765029991,472846644777064,490439904563305,543216462696554,204533591281771,208931637792876,490441517404269,486042931925102,34536448719079703908463,244119770468464,230925091967089,244119231500402,525629111111795,512434432610420,525628574109813,543222907768950,244120844341367,239722258862200,244120305373305,525630184984698,525629647851643,552019000922236,525629646016637,516831405510782,552017925083263,31947657344,33021399169,31409672322,31408623747,33021464708,31947067525,31946543238,31945494663,33020809352,33020285065,33019236490,26576785547,22281818252,66311590029,67385331854,65774129295,65773605008,65772556433,67385397394,66311000211,66310475924,67384742038,67384217751,67383169176,60941766809,60940718234,56645750939,302267762492004626020765852,274910391472285,266113224183966,266113223659679,266113222611104,274909317206177,274909316681890,274909315633315,257312835670180,257312834621605,257308539654310,556419732115623,547622564827304,547622564303017,547622563254442,556418657849515,556418657325228,556418656276653,538822176313518,538822175264943,538817880297648,279308438048945,266113761120434,266113760596147,279307900653748,279307900129461,547623101763766,547623101239479,547623100190904,560817239724219,543220758712508,543216463745213,279309511921854,274910928015551,274910927491264,274910926442689,279308972953794,270508584964291,270504289996996,556420268658886,556420268134599,560818315169992,560818314645705,218839483159155665702949068,4107749085576597710,30507002302834934255472677865918671,3723878398533908715133967536337,275657520292919820109484242,33946116849130403926229,218841106616742743149580504,27451673835331179581659,295005647204103767823323358,3367337155829698736959615799519,30506011840789485172599468301488352,311907879299243541086212322,23909610725211147210979,2416152805,4026765543,6174249192,10469216489,36780085483,38390698221,40538181871,44833149169,3490025715,4026896629,7248122103,11543089401,37853958395,38390829309,41612054783,45907022081,129756600832258,116561923903747,116561923379460,129756062912773,402469848453382,398071264547079,398071264022792,402469311058185,402469310533898,33650536567599693697292,394124871286943072905269517,33945864629959086248206,200133935993103,186939257491728,472847183614225,481643276636434,468448598135059,235322603573524,508035851194645,516831944216854,503637265715479,4110115690790911347499443425561,101210296603,110874169628,37635807919851809476896,379620269776376397173166370,93181881081063554290827707446968378520659747344677,257527913381994995692802343,276870726549865660946780457,116241502506,3109892780192054758674024436011,111947714860,111947911469,102821105966,110876397871,102819729712,473913975381508598435877169,494455678061052546466844979,2297839181240535331792960917812,2416735834053376898483818205493,22068380863841420033864592079065398,295012731600610359648588088,113021456697,1911609144309427916660282003771,102822875452,696982703006230876627884922821027457634624,1911609144309409902263651832130,301056917940763964056211780,20852783344124462227777016631529797,2416744296976998214624686018887,3793203039553154290014651683144,461828554846805749273661772,85080409585223917500413821525277937997,278084965896596592349352271,102823137617,102286266707,113023684948,102284235093,2436495720376259463441191375190,297423793991242605182685527,28042366043830084112729,229723062631056051436032346,301057360662582140735721822,30550979072081988686177,478750269027835068952154466,484784271504135513069195620,102285480294,696981374102783342633197795423551758405992,3819501137640591722,233350577761484703129801067,101211738477,28485177916386451001711,28485177916386449789296,301050571450086497807700338,308304126367774272855937395,2525627403204806843238224007540,113022505333,27747218134252147839351,307095643360032216690594168,28485177916384302305657,2991065041759606170366186557818,8600633083084024076584563507335555,28485177916393698759046,105505984903,470277161668759962972721544,67797605706495997883648211980384342412,301058836672367999631790477,301055294375075096216506768,2139382857244862184151906390417,28485214002356463538579,233350725533615477018628501,27009186215327559356822,3723877189608053071708579172760,3763492480381354750471275680158,10304702164991478401066422056653215,111948763552,94768894369,301056475002715806500065699,4120019211105230444883934450084,3050424501049752422387882791333,102286004647,111950074280,4129922732009881355041239863721,102284038570,3773381483992414502928971338155,3525797111177821447951515521455,301050276302176920407773616,114095002033,295012731672674566863458738,3723878399419406515654096589235,10385831768338971542009828030419381,270832000265732524266361271,308304126367774272855413176,2079960525695456527984223687097,2525695103050705262467712061883,165507466301828424719526007485348647356,297430878405763610013012413,3050428136091370625695795515838,2436495720376259463441191571903,3763492480381408740881655828928,302266581756288516842918337,101212262850,3793203039553154298817187156419,30551285336651353067976,691534861659828491453551531119000725000655,92815747337484444378437145652780152150598685856219,28558900509164714133691707377095132,4120019211105230444888229417437,301058836456188620449812959,70456386216624323759461067773664432611,372358007887384040822149605,115170382310,2436495720376259463445487063527,461828554846790351815905769,3367340786149004507199608328682,106577367531,59818018515166774244110451217749119470,24177890131257704209623073411109360,33060294639880435110385,37635916008439206875637,30992789678531565930422283925426678,3783298311641415349487571767799,30992789678531565876414272769593848,30992789678531565930457468298039801,1938453072505124126963317885601132298506747,30506011840789780536677421177147901,30551285380632888611326,19960040343624358084341792630313471]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 449064158612649876069647231278559323532224132466078077120489188900739281164471720263476203356034791672203110833974162869488348955547992753937614767966826822434642383557502737486050369364969973207920003462191590648678598730794654845788572872230445002181117787493338140963330495436920899578789147617481679733231960094556017262725553348517081946690879409065014908375485981482365677317238093438187048464176977555406740624009995308575505141995978995082319350045801557806656568460857323832326369269876505164363593427592541858768933973631758536897447411817277355352413858601180400945660904112041830285390310804404807426415874363054147623612639575163047627628009936643193078803728378794802868322374885735535044580662526347136556265890368386791991169042145474084881893888360752124184068049056926268550048860495453304360477147252046861257324186019064494880463719721872121801996753717731633859413839268736241674458481622514068685677550544029485900049804842259197011077273276872282767179476433258152190934598368535889012128253647646343040285024888577498265878018969972899423144836342664885992518936514645198302917168437438167487681723850153829800206459298109005552003195596122860104075484700604398014792169493594684566873247972639490164894274544693562032434122547369067701768152473852525543615712972619458278636982068600643709780648043398511334758512833650953680088254673034214051695040623460967441825928839257593904808937208056119253894283247914251426506900020419841858883009820888167107194711572906311547718126558996199064625973289160984936184468152420183138893212551628021233550725487056781602925315876552871109240676879192145960248445223774507680457945267989094905917146895736536202441434474102424173477001939633894876049718580422636150508658767384038769607926647234249868223727864766756807052666375005207277511724518720210632231297823577353402107243377123325842697418091489189350927677281030244288919317439516589730712550982117993734089336113720336085440041756701982292369301355148980026845994457718427440919091954177216838165241130949702166017209789928581863210206566164274047130909801299086150915188855940620730507613802042627226758181323658111611061064332796779431398527051651732327417107514291781784978528136810352704732801788823739391546677472481774576539610050616857950010259207840706573334218151459322912144130723506540783460008689746411518942859345208093207185061505100659839488151210552245046785823456282622513621059921340957419895771263346566248314972933858746385528117464157966810543198729549620263537040406436447796096955823606142032026165622128446617325923505555228948019954117384573754900681368582460709528941598087052826900232434239952207910290174115856721616302711101838322144301041855277917007221604808332235358875983197708866040486128276252971413979946880230246808140237864586742026799678843424366628783846605197365958099262105590877474106746262869101824577776924543530996557814626933078774038990544009882068339546104127834218977487301060500997911711419623761881639570592064749181105379539613917597026444024819491416156988648071429293287045896961812536792238664980972504284076325364679293274719104302542017450446972229157663414882854329411481000410526293397477428541759494594613616689397163822693334978893268557561939111153749629424001482798538584365772282027171580592756521754288315700498916238082132750756999396982068981155464788589797709257170454705392812684049452496278902315454706884215651948128775932843529169909353864199789271750590980429597371849418807033542858585129742150466283867490476027347594382285189137529379232680757038925876608660853452549161003189318040678556662226209873162529722368298725619533938381877266694614779258249491310808136613688530073609725019121745291040505757752884920329697561348702491753680090706763201321782803385121666850352711506261823026886754793908546309078899402306484358302088245256071628539608736415109489975924889746074428757411647186377613660838841238387272904258112572332040827540330140991621990775477560937552485222403703602578740104930562676719856631487573257595453611787786996504231774318299828512328822719376305401821639831093513674760460577339410184738301807232282291606354439341615879108245583706738938182311356823309819264305111336867631208503216362190910979278742775808270872048199887223452380832068041323839490)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2436528362258832773967503987200,301058541254246842370396675,70452816175774495827795735522111001096,297423793991242607867564554,479958604479581744309408268,70457359891139638563532955323616924175,110873776656,115168023057,116242682387,3773381483992360453135567294996,2179031998088632935745348997653,23204007592447390939370031166296598,1911609144309554032844085170712,2832560357779561272978568679963,23204007592447390939370032240038428,28558900509164714169720504127623709,461828407164757958756635174,16795746760967302117014045935931979,24502240263406274219370601326875242,3773395996563116707417011786348,3783299521304960605267365433966,2416735828444972180940004954735,19797899912666431536179420566295152,295005647204108173386584689,114097164914,3733780710070000138491606798963,4594210436187886199,253228318989209752806616308309103350398,1911609144309409902262846526081,227305210955793596409877123,3723877189608053071699988222596,101209379461,276871759909884336914338439,1911609144309427916661356008084,3723878398533908688737902826137,116242879130,295006385145928715806053020,1911606725867618993227567108765,562771673480426666694788280735981083785791128880091814,2297893584083135731408305328843,3733780710070000138483015848652,29856974740725743914825768682164988,3763492480676610742045980365652,297422908529501671078990677,13470989573612521290281505942024016437256328023,22068380834827200363113491885986655,28558900509164714133691705498047345,2416716485631858351272060949406,2436495720376259463445486867359,3773381488715303467134850044838,3773388737842498116878146016167,11463802741638542364431260686307465004810900392,19797682029174297879332136699007915,5709671416650001142840271284790201343992959918,1889954889418105261765976157108560566053323333445816570744556102300626392159261650,27831184705194391271689671352602003715992547660447964591099733128737526772,1039013688443655496905672118561788569293054738340994066615744505869732204349423638114521879551]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1809574640158495350995179354677509650759198915463756666615356275948067502428608051555779486340711968363407249042754919135996234412296682965105449170913329746558239380841907165327132329624528058604218937878489002136440936036845607698049528448222884763995438859903093634660416845936799603287099320155768995099072428207989912091482708980697446979485686947645235160116338837789275182335878966186219981939979852725598894377818104032108526021109280597984637323551103805428907718349506127604066690283951401803409903029960059320222328677302922611482230708908954328902219279229447402802535790708756990348966129815578150866770119019374880644427421244262201181163970599528134130866441517980275993928553051747228415763313996803196257959082711979950267753607642106164144572621690257672998124612087167259445962312169462024868296716577230378304511846936357977729373784814248109596375830668771478584371109563524035063634136309283329439370280983405980470734257588295859690497835593105338108730551188354074338795905258533244863944751747752660221974019707730687252787455883871434185920416686118991393483525408474218509441068079742693574754546160069215515371715297225198127117078825965382030108621651358214058743331675867552156630708031917891712609537663902832249683773300734376423024713181338796308351532641926694362495344326591799377100933077759465182222010535471977624383578009061774842678998445987409876658207365374338662338323412650580903888357520703269715830006544773459380777655242473972511619882495664051845651225298919155929143952972032594448612910298754737363643841362118738224032235803936941543506552693868309602694425688186309823124643196321529923363843780079014064485019425825363165122607671642628834789533967956849447991681237532650071822187316814576372920489990771319260741676398084488369242273396169094707539442805842447781138884211453779723643955038719031960255700730658899932998467762281542740714878349681886940092590442648243759638877162183084611069122180117064931713302288822388298803632783926573611222930540764809635537391978600053961550137779788277953754658830370258721698625012228432913064512994316849174876841682574728942270640432498640951016212798211141015027522160179019035944819793563438989136879429061105833968307856923389440813372931429312619865727051327594430151400586317326706210125261815622918551821970475928941479965889765476986043662371005470754530404171959531183494158068326824169061434801944432967205046372067603244740135959053311220863722848949369749962033368847093870560575130781843214890110694085278876012590130289899780594989186380311194190363891001454361155120794489666824097202049600591590095481575581668975269558161187651065726870670089629372931168462436355210958532171907595103913755978967241239078946614854101774161883168653277681380316583736290337334179281188419664472344230360144631114235188643401194269933244255173466179164815264648600733382628811527362005980280279267675401402048952019520090478655695015238445054071160840584970025514565869363664692513359373209228706818004216825652276171773643412213264)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [28558900509164714133691707108660240,1911609144309572047242594391129,85080734083956028483959120700346537051,3109858921414632362678894793823,301050571432061101766022240,3783299521305122734857977959521,30506011840789780536712618435155044,3763492480381408776077034001510,27747218134218052375656,305885979580639835958940777,114094019690,113020540011,110873252972,241814238730091270764696685,461828554846790343225611374,1822468994867658184605565195375,3723878398533908730519345534064,372366714822651027402134642,116241765493,29856974740725743914863152077509750,30506011840787714231125196656088183,295005647150034184015811704,85080896313544063617944993504364598393,67797605706496000835523644320311874685,305895129976429694563030143,34831632655246777521281,3464754698054845873103065190379208701438559079702791971212182582334597,3050424501049698372594478257287,3773395996563080669823899800712,696981373615926283982748220930853237167241,111949288586,2466271563903663596975080739979,301057360662648111433389199,23204334447303388507430738125690001,3733733552221550857218802979986,70456386216624325530816945786311742614,32470161148251430589596,454574999821002989960434847,304682956502802060767794337,3783299521304906568672933287074,3793203040733890052314860623011,116241962148,3723878398533872701733869458597,23909826915584906826919,302267467254038449236808873,33649779844097590301867,36601258895891119215789,20284846164662158320711406885868720,23909718829193849738418,34684040540910610683060,33059484033738884519094,20122527447360128641001240997893306,128623608040334844898535099499545262957149637547210,16772098722737419833344466591986353492928369867,32321614270791040505037,3783299521305050712447506158803,256314707179050564649096404,1050918240965652024663483644683762868196566,2436488466673677744489534002391,37191554706249824998617,34240472037204135482587,102822352093,3793203037191682791817545258206,3773395996563116707419159270623,32026394321216353146081,37486702611429177890019,470287197922664710911759589,459410703171527897864082663,33060384698677232178409,276872497779647279658538220,6302367043769831216138989840026053772534943398906610193645,769333741132116749360909081421128444905732379969459439,769333741132116752019365072990960190713346500530148592,6302382013201020692849483063404797460071444686652369671409,6302382013201020692845492864329323589339994983423406380274,6302340108660476702634239609555401721055483294363325699315,1904778990938429137225693156034528478483335066112623672247912950424941683545609460,769334107533365796432322061373983968167316433512305909,769324972122243753977967273678982310919429871744980214,769328625876309861304933076180992067929568010709636343,6302367044866180489714734891948278668740383244353818465528,769333741132116752021068864725937974702591990587331833,422944692793911721367596443205230917122123696138614257166302188795,769328991653214282017846871008480459869242937543365886,6302367043769831216152282687921099321186036560108629398784,3763492480381408751883483223298,32174472690159508329731,34535655966782998516996,27451890065298370401541,31583672463447323907334,29517529023204852634887,233350578013686264545809672,36750039967126250624265,31436639013189729228042,340930363327552033328272651,319167042423459685991585036,324003336069812544786797837,355439244482730615270085902,285340291935918021595534607,233350725623694065024931088,257528946796054668970464529,295005647186089374683272466,297422908529495076428682515,308303240906033340366492948,279289906697023172663088405,1257898213499540007081870234902,1267801729533547841065361478935,3723878398533908715125376587032,3723878398533908730530352502041,30911660032861337989466484223644954,35049271596843900279592537636476187,696981374102595161235098419262847787504924,454574852247050402700891422,493256788495342665231176991,493257378863210619048629536,4278468278593876283036271449377,4090301394983969988251246466339,4209143638755366494641562391845,115167761702,115168220455,113023030568,4169524719433412293938318611754,475112864947218479671547180,475123491568991181428036910,484794898125908214825686320,109799380273,109798921522,109799904563,109800363316,769326433623902865610824408995308428984985460892112181,769326433623902865610824408995308428984967868706067766,769326433623902865610824408995308428984937082380490039,769326433623902865610824408995308429093076249995515192,769326433623902865610824408995308428984893083392251193,769326433623902865610824408995308428984954674566534458,769326433623902865610824408995308428984959072613045563,769326433623902865610824408995308724349067820405232956,769326433623902865610824408995308428984893083392120125,769326433623902865610824408995308428984893092788573502,6302364052075979605232545469732230044940621880765418181955,769326433623902865610824408995308871923020410081645892,6302322144247012275083873558489566650244946852432610858309,30255578934535570724166,34682797512225863112007,93911471983275036317667377594379199913358223873354,93911471983275036317617846694475960801671037457741,93911471983275036317667377594231391773587924194640,295011403236843491831715153,276876482852898319552910674,6302310171624796373605671411872328360009318464668854261077,6302292201365414686837400840257454973114565280715158984025,769324972122243753977967273678982311099624434374677853,6302292208307859690931504268635017796242774989648258536799,308303093296032159240263011,30506962616218127946426125511300453,2416735833167861145145346495846,4576066273292424552,34240472021809630516586,20447046011897116604632826269275500,30831778316589461103425851427263855,3464738239794538258272640844970233100956208866404023452489739301033328,249913038346299138246847887147439756659,422941679662473106912093659155384958350104265721662456438967375221,460619628919076135833965942,302267467019816075650635128,696973397598874853089400212353379520746873,2416739461273719753907621893500,27156778182317086840190,229723062631075843718976895,162184639830051325739460439622682809731,769322778486989097514168897981160895659382504108201348,769322778486989097514899163774186527906802348552754566,232516966667288713040245746586246152066048781218657178871112368392124786677128,2436525944407211570107343934857,3733781919438559667073521161610,2436488466673677744489534297483,2179001772729533281170834888076,411048357058066173695497614,1399406601462274136352246328366729336624528,101209118098,277153449070441320806481346283101099413,227304030220057679108609431,279811905220486822755186768686405522841,10304702164988674459872449950356893,2416745504574418062178744145310,304682365432396758633715103,307092543226093552830649760,51628377713585477114604654790613481232247298232258119840699812,769322778486989097514818034132143372428429835353068967,36601637270827585770921,277153449228916991009307096971806905773,36306615475246240863663,10304672454428764718536550725424560,10304672454427731070294098092791217,2337458098201018016701543388594,307100218566825491315856820,3109858921414632362678089487797,2337514919485481402737951380918,22392978635996709780170508754621881,4040787420632753455921579234747,9612937585880030404177053209725538007038655396531092526530,769326068471533658623765478506529281122016733630436805,2436553755900015493231129433542,1822468997229237788991648175559,2297837972314715717163786212810,45677323562231731524274072920384882694458347558347,769322779423696625749921292661609073723036622252283340,51628721085377004964681729803673880650820698010745986816021967,37045314008291889780177,3464741531808479657744731281566065286390612714344156312197748552504791,696982703006230876627884922818824138954200,2297896001934901052658784933337,295012731672674566862411226,1743228744423435342615979431389,29856974723800044570495395249559006,32911838036754411623904,114321883712410851132480703173998286306,2337507670653596706381431477732,295010370201160965587342821,3464754696045805461972258840601033405437361466003268079592473093346790,276876482852898336196400615,37487080986365644445161,422939670842744325319577220290763666771896511383593146724006630890,36455018197933184128492,3464741532411228570856194005679978002047709283539118733259386459133422,93912497986343528126503103842786875201350538761712,76332696027358731559641257202510552594109107528916596548769265,2436495720228595419067758450162,277154422952952319775224271699652515319,51628917271757789008963570165055566649265006328880428446258683,291377246251610991758808572,6302310171625420794471230269320288939317528090765459592701,24989077512599129068293971209983486,162184396411409804646069619053247993343]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 719304397868360169969439225910896305342758231781429889653922234992365511231242783641811001871321807184755945855251351811900059083714210373461199342247991050306121014746381636505175892577282846695001499606444272261608256624498074702842030296080665360185909249954503065434670909866972612605440768767545291053566125861813030917627512289643783186421357192126420599794560668644624641737486768462080006843637335251553308967099550802883525339040213848444282508189708243909361275314455410327110195430753383451071160062336681532351910403517808932654415552482969940143589529559036251969330777905974880974740421201995032511183047669786270497344556795401011692861483447643017209611163437579211617078746448605079865151187713545971891584410120016128816556721055237946650644966612726104986474577672508008110052041618956671727570043859523424381772046690323376328131805341086680227197849512730239264021799637945068216800008195264480461750673335793634807737120890751716775243135825474613711113158134463101392804970342484946345326458732067240047735344802847440686247895660047629732562919214267286925022692820467473119882333962611450992319380548506767289294620664129209085627890542214628786901072801147214863863532282075779919905951694414808485154074569455587089186405318407903357975846669539840849526929048931037329680843373966974528972188618822189520085324595564314787830566063406565079115947912701463027835431275846696084549183689630655819616350753286380807911539392965530243117505545586897514844686800633945660199304985016654069167205599670340760514718525692368164834821958333584777593822427657695867168616326138773795763469801219733954252963871192543058392009549873347142071878130229941274565694576753210968297175237235449557212943686302395934362291186748986118646671181524348384063982749059453921955486422700676638097234227934578037953178849668490026556970774644748083456695384274564814763859769286551257859389886618893507205509540956219650616725842429613085116081497118326315936841877206185583177459711932661057654699194002976442829984992135339798216575739788875977715657878027962078556488245021229353296076801242948957742831032131644691674601936456870120901886729043284635572149894020519805790206412311080797145231152744779994690107209819424983907589217658299336045072308286932327961039641058998113109478145648365653780508289371888269573493568382728472296700276939908535375331726663999469244741747838664542921032377418654011467311613495821576084665364207669675429236439489754740240702370877776238713170396996944026741737215636384823202768271406574563316357426499857675856369920208769393282231237473582083259632859904803095558163523133837230347172894896273515714226922720290692558681544613468328331900946820241130722147345491263375056093144611783399028904474067780402315347577954573647813039908412279028344614208600686505559051354927894360223722262479972666048201118721284287545219733054711441692490711837316549805066978979358457965170213259437346560358137692523382463681550187022437411151430458118735691768168992829045263009888875555668235164523864544848537393416892622952824233631007786204960298358359777712755904008857491765822871488412115183388612821870745198252774830916237501782126816584173234853832376097140345673734140063529787045677577411543396059439782636706641761792493202054950962786303452947971896151606570587266162883082402982704328472548660349489355615700127478268244118336560845097038684367350350775537426246045933683812638175684774513590322295011131399655286622340811007166663639932418384568665510587750025096206150312902031609393215793040901454950068432820510260976690531019995446761444097991380301774403653405094237196588550888765997619318903749441986932902594771013160925949982425775188790788970299220412411672135294444200703327786386306858218364304922880452279196247224194865323903834635438638367561)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [696981374102832883206426034821534257518087,13955308070362652726132898336478730,3109856503562993133419739551243,35568511494295473493536,3733723879634402301873660237347,295009779833293012843763237,422945898438818600080340701913253656921945973675085688521348224553,209169109619915558012524074,33101942368427631102561061720888875,85080734133492979066594167933251491381,2515715417162619050321470494262,2268172147088005049414071227965,259947093583189105867265599,2476177510334664067738701993536,2832589366833873467463518590529,30992789678531565876414268742538818,3050424501049752422387882268230,93911471983275036317617850321401227785328861255239,2693894148418124077380078540362,2287990063768852693607158781519,301058541308287839143499347,229723062631075845329589844,301050571432054504695731797,6302292201365414686841388524244809720733276701897610630742,2436487257009826217531498337880,102820189785,461828407020607583086941786,4050661917871631396599383660124,3050424501049698372587767830109,18243686561005654557808087485114705637470836322,232516966667275547597642822435000888733660763787704767626271317981899605284451,84415795567535305761764876140239885926,3423140386208716392,3763488853161210035830299432554,261155133526676654541411948,6302367044865957444137167028678817397072155663648559601261,233349840089919731243095662,23204334450932379557535878146889328,493260478438632557954406002,2416716488878863553430177355380,34241282748907394602614,696982703330798934589699265315005591983735,10142413177601617588666006243120763,28484673513235432609404,85080409446566169586263853060223276673,301058836456188616423282306,276872497851704879334332035,3050435381382074904257051629188,36749337333015270102661,36749391391605303514758,6302292201365414686834077202311003761762515522883553728136,10304702164991035805212681543063184,295005647150023188899534482,44214974365894249751705042562472903095274088568469,422944693210810377437840297828860477706127715391304873484725130903,229721881895320141384095384,2466271568626570575564973414041,302264220284781517201020570,51628990831543750571737675680589463099538584075701483965126304,769331914656488943823683278378145892435282249408452258,6302367041577088111081160564601320245174558292019831510694,51628990840523216631389836236456790325027964615659213370562219,301057360662648111432373932,25533338594227804313262,4413800345921787571,28383418759587939672001496099561720438295453325594720899812242794942437047,36158464879360094443194,296215310875440560202356413,295005647204103770776639166,33797732162838648166088,227304768017763046341252810,3723878398533872664338930374348,459410703171492704633394894,2416692306525116194132773705423,19959713518990767974763075358463697,27585225986602111447124855753578195,422943688457640048733320697269246515528613349036874931117556635348,2060145021848301399228006471381,223678285760878498477250263,10385851600772502340019491095221984,2268149173217337386396398393057,243021246520722781740603107,2297839182273679124903813584614,3723878398533818590357076350696,769322778486989097514899094445916517449032322338133738,5575845161403293275908102450942037030537991942,33797822254624552359695,276871759909884328860096272,276871759909884331276015377,6302376029812648317972993061707174280079539531006491367227,20284826335851861729320266833139516,37634654943364911503165,85080734083975374691255843334925358910,6302382013201020671067421381389261927241298250021211608895,307093871986212386994329409,227305210955804592599897924,1911606725867474862646596966214,27585225980556892053241351174395721,5709682301696517132684382637595283649372755793,37192960029470452225875,2782985929463230250751132702548,307104349916928658944431958,93911471983275036317716895195802590745814703150935,769326068516135151014668718466974527023061430458259289,29518339688731844581210,275660471844029208750069595,93911873565483951687531523795820498531575682963293,769333376336559465552368431485557000121212262369597278,6302292201365414686834077202310992880692269228272599308127,27156868263103848159072,276876482798848542256011105,297430878387744801109088098,276872497851709278186280804,459410703171527889005483879,259946208121428378947196778,279289021235282238562309995,2951402603913293970901254084460,2456363213789078203247221774189,4209143639198070324804252407662,3723869935610413561351290263407,6302292203923354800718861974931110971814856135729716008818,3783298311641415384663353431923,2268167311384726566704895465332,422944692965566191376479155769962284030637370997399010504516966261,3763488853161210071018967537526,93911695159511728158147579470775574390375055759223,1881896164777159887445000066940,8600633083084024112648552952436605,33831970449157917228006705197619070,33832327020622881016240913838643071,33832128924828120053757393903425408,20608176124192823071773857920718721,51628573965812754856751786499126676836621521171328283255904130,10385831800987052239343518724265859,10385831800987052239343518724790148,15091123008167146522075523541243781,170826001006506327374966314484598216582,83086648750910034172654521025814075271,28383337896204390011217440855979765343648113776219665337533041013104711560,59819560017913150879960194246011721611,249922448552422045979533735536020297612,1023691663359497750948041213714282748483469,680641838234351290371258127511000225191824,1248192555934793988723529972610682611881254232887859089,1339509593156676298223720826505895191123859,696981374102595161235098419262841076455321,696982703573979861394791368157268372232090,28383337892913380896575028771669843316739485215824473583593956585952909214,422940675399761215488206759419167027475747855557156637488694302625,28383337892912778221233676988984306772065957836577006773084494112721606562,2337514925536680037839022495653,295011698492797670254876582,696982703249590076470336095555632694630318,3109858921414614328486222698415,461847149182795861154797489,3109912127876279968501304203187,422944692671282138140846161670291961616136278968216115548792428468,3773395998924552176819246733237,307104350925728376260302775,769333376960953095227563936233685102014623011317356473,6302382013201020692851476905398474833880800397242790188986,305894243703966059134752699,305894244640800547561445309,19797890041790804217986280237176768,122303824079266041312295784276396480451,297424236695074984881854406,210375526448060995361052617,16308968923225959535192349040285644,2317648640753848400967437096911,2436488466673623688094765651920,1350389322679107626046644106750268573063128,3733781915305984529824146790361,11330020059818820874072899872522912859912968174,2505892903733876423708277282799,1822460533715320677875035838448,3464769504783352345656708125012448124592004137901792669404831904307190,299839283726515937513871352,422942081642189444508911269360267302282102720073132695381079365626,296213834703536110908839932,51628623005671524066843475234119145811571248715695350623901694,2337464144601003531920529037311]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 55539290027148774956149838835346751668189135765875781516353883068723697340752714170167356658908584332650590488458761042630219813901056221826986659026017282109878138062775901205266995503811709052885067679580066816257800841302714254482790635297255180364153151298384621441829517928073741608851975674776368325356323002818824218477872891307086875685531895639766904245861073979858263484529289589041640620760615363045428065352585068955207705029177917400979025287831171713983203735118022686958165952167107649276334361463441223309742777030503421284629127155123990186741594647278408965901427724943174033104320840311320651084590286343265895373622932032666844484845533683554022419408246780594911673227803307301221466861946020029891242157816165714190779338391505365443191774784690680197673442729328302209778727747332831923936985990222174646251652100595990170631059455396789957418634308106454165235314437268272557017748565327437505764552583097512231439876015652167387522886330054622939633037012684108448389357575996804425692288580018511261078088552442626729520588299847707509286965176553686270417260084142551828079593559109855084280783947390185312628992680359275485200253607998640390170547023952253769881118127576427684085050993030869372012126894809137082150904506083774910078809587533515416094433752901418449382464795721275813151477666203064321152176282247347357250416271491888501994090216012201566373306381531009277140969210688414105465736804352865532136994393911553284367487239261528085402961566967442982506897969417781777038613997096233620025485038787257301503917604962039040847869605377747291665612604749772654832717689478004493295893551144192865652398874524625964477000274117241936256024445095226468106033757605589583258485034584714113761490694965452593919889266923700140175105642514328415379759077481914119041629027697862891375203174177675885094276539166289168786605753870042623456289620720914540604780702337124682976380263641111259009301401447793644757136404205160698373050462526938952731317068680328559974470742222786119982343265089831162687527996233131664905610463772487008590725664430350617505465387465476929422057940105843202720634087725130648480444123701007618574313109830465150637506692929752748014449253306995113937804982608699018364329023240473117487848331502112801087787953334549869747187307310184394110292015656206933411259539008081291070969278632251556599040564420662025754990214460375800898965772052550740366868264735305161724223403413691211598517024645273062764123845886897887037586755812293324064401581523882328515047277901616240175728878121938426715126253342605416167239445617842849749440157484582365481360525452031319753141307399518553795135279681261088754741190748434113554634602647248657591677697654683069381269757899892943851543440394986506644085476088857728932629016548055500791979496477495492380751181335647252658796274965211670304751188888084962228511013507294028312596489112605338097234668982778237064340046157218183350723462796641631857625344600507795551140092681560081314176504277238715916727719500673845538250349565492199950676121102499435959213684095334374725343093037894644148634028956427393761277968553840470752651618964852278810040566394997883189810623300708818181298125245617684825028616800692639336760370229566355582156690297059028151987658011557042633832081139055678989653195983903172384146883081420684194539880324463653665044703074325462116852134432226301237529526873661571095353607391569394248365261743744887171379716499364377518235987551970641695914936102101004991908350657070822042634860283074337022474936258167211367871171925953071887014428904)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [5709682307679584606559359943966736360336398337,51628377785423763354384782674666437785474694883630627918583812,680641838234351290371258073467804696745989,1911606725719918924455430035476,1842265156787323341012868405269,2505823989943959364494886541335,307089591747032961061230616,3464772797801262166992370129341030326940362943902408402495828242339865,83085918465290621703733542857626163227,769328625876375198842451885828266718113712560907098140,422942884865952415223253634622002529625960323865973399319834138655,308308849382854663074551840,227304768017760847317997601,10304702164988674333771660383983650,2505885649293406934004113479715,18199259295180862886298241711057086235334219814,305892916078840100493891624,2337458098201018027696659273770,305885389230764286928853036,422944692965572178783311891146492434976475801429859785946162403374,37272306354354142867972021413906551431710042626096,1377629194593401289369184843794924509468721,37488251812312496773171,6302379018948872101669293742203672094467167416978517661749,73925378780312905737245702678320342881428568765295043054966839,307100217071619417765320760,256317952580916271517440057,696978715322273227605948756215245447370810,32322569069099636365371,12757409325941129370611952360690888851105585217,3819448340680710211,3464762923568592008130593005276836001311363269214881461253301211633732,307103760629918017554520134,275666374730075200696227911,24502408684908899884795727566805064,3464771155711963102350275709635041143091559690129197668471925932169289,2179039251643496560531780016202,31073909377149227682027411645864011,3464741530803383166503755992239200201078742711464820577766092903422031,6302367044865957313464085589525623604102903231894101825617,6302367041577489535383769857287898718931453400343521925206,297422760703314519340652632,6302379014198501027831892274483994726995147584184887154777,2466199027616472814692344633434,28558900489821458081794104090204251,1822452069906255648387078723677,422944693210774458842582766061212299292888912535186746807099463775,85080896283817784868445319669868370029,19797771191084109182061381291382896,295006385055852323065337969,3793203037191682791815397775625,93912587211118344467885150637790786308970114324747,276871759909884336914471183,301050276284162521898817808,85080734143383198392956350007671036178,28383337892912778221233678450619841130963862274373115836896625378643548435,2525699947904541684425098729748,1911609144309427916661892880663,1911606725719864881259901589784,2466253429278373500602956257574,2297893588215584686489217571131,6302382007352962224490538177029793624141428859187455433186,202657471319526556854109183363408906795329117277145958301217166254102536362495]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 7375735307851891005390119872457895582022889532932038149015264218238761090019284872825202191351064381432691758492787058892496054117627516187752199635894393999740539825876901125794976676540667355677383735256933418575827863331665920004910091090796250350669669090234071398043111252070834700483358881804677495365111639921010005281860662347705044865044336071160348429818322140063104532414828723168855164455623976131881483767370286291900458954632095132108034343824115832248451062026630925247954366746258798727128296582815768635573700854486891977710171476896644344369733684487922769656797373282263338343524819924250333514553894403462993850993234878929473507706927656300144428814490669507366561652384986771646209073408629396985721887544525423664591332395072016510879340775863486059556797176739624126207303474335274997691116177115648346106331753515646626278573903074747662885659324723848670175189861182817153229899148094451030583390385853952035209914144638452776479943601962138657394813244813253962032679040374634223744376322391243972525634742373001880665106034114620264212925609259781093286382391076670012365408198186507909238949387643168445824671311998170575777896786366543623952305941955771926608030809440627873910874068375309325335325027505615017353364392425879213300201568688952467954021732417838291983230953906942038220272679702283838958948250144320364126188612153241148437282054085676341211982985141577600587800015063933175983167806647243680065455949923805650347869726927726010752602840027616532068978677464089943376556221614140558682868022882569497313458606458778737634768530599465430635764356958424085038687654746367293959538948768820376868991060093545763870573535993562876554382894391843499303337160008309590940169571803556671860478433407836465664122953294398529027267355342713709741976501475547771197125361644134243489084347526095083875654290584984248463974997844625735673732783071508264024613719881663173856470774646117985942914119139721937754651127770812017350083753537128081194629354156824718261901619509269313873580248502374083222501536291097101362967649569136664534610865610910951277920541225155182568546215211968879585600940007540883022832481847419734137170252889657622373844442360157704797358713644711801721975816427083523951720456805052201385296157719298115658739242799094184188241478533243876075963465595158785346065275075368137612094495881430205974261368571526032358884777129100322812759665148060551745104825410911663781214468321336777739461691210455168455011832544301723825457982632073139013423301200465457487070882873292726940403998590470802744501719827523543508146644235496199858341187715964140150197336935419307258745946953871252093164773646987140796581285404652576119936692007248769178642093666912877914503485870963051713951168294524668210856027485992677981957418656185711946466326046747695481944990403753223808932982885365886657821832140029021170189814274809749466537639586787789979644985431548307364408670709545924481206706956239518360978356133953497512607890755381547464388497740947043905907650690302810388859485603038518598)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [227304768089831635495459358,3763492480380958365525756189215,3763488853161210035821708483104,305895130102515090966092322,1257898213499792219662293146148,422939670940791114129982088649903033171487832372874085492365597222,3644782009966909983647474391591,28558900526089675518206931089725993,6302292201365414686834077202310996508207723940296118377005,461828554846766162560096815,3367314186239072009213235206704,2179039251643928925887216884273,307093872184388361979370035,769333376960953087916242022225095353226540767413410357,17850679645947489401656219202361912,29856974723799454220641849069541946,3723878398533872686337485445692,3644650234838854613822638234174,3464721778521638736055096527122868561727657284684672704179363205225023,3109815400085126236027799542336,285341177433676756256201281,3783299521305122741461758974531,2466271568626570575566047320644,19148912316906225125729595191335495,3486301506421700763510507575880,295010370147117773816502858,4209143639198070324807473797707,1383075705656973989071878486041840010959440,28383000840915257259256686690601685511791156268316136412438243992502671955,1257893375287558382342231792213,422942884865952415223253634622002854233649293669647884825807690326,30505942506474107692912768907483735,422945496434603285917498457722049862079156466602231262999311948377,3783299521305104727055732283995,1911606725719900918852208073309,2505823989205981523949661231710,3733781919733689516059767315040,28383000809649264525763350750190517506188804146686516925134920372086512225,78947133716424262700685721863055839771491712104877959655070306,80554071760683252976227683955397002374013915098660752490371683,81960142549409869467326900786195519726181623024718276841445988,79549735483021384054013957647683775822398318534044087588493925,80554071760683252976227683955397002448974695405158333110557286,78947133716424262700685721863055839846452492411375540275255911,25317308752757778597799997450495704491332414025238410566630018344930390337156934736489,232513542632646774995053369349946071898031524790738343208120667249377863211627,28383000809649264525763350750190539286918743117932091584049578922584709740,673062992322086856718496940423071048052300254839221829678582143597,370025925411830668109362377567558908883038199042080633430093319490255007717999,15603719710692494383181637236349195682460954863509581250113514879037772095609035168368,28383000809649264525763350750190539294895084747378874035696987691641150065,28383000809649264525763350750725838854738228977380791252166454809865689715,3023870635284837925693643946739138727444202968356686624308147377585385863792695924,15603719710692494383181637236153003324136596582597532327486084576828642336690317433461,56377825827973983312502,295006385145924310243318392,422941679662386293713899441536664930591763123981199752372198840953,305886717522460378378934906,769333376202727769775960713593255600426951926636485244,227304768017763045266856573,2337458097758224101338476223102,2476177510334664025948669975167,2337514919485463383940321647232,85080409446566174309008653692535773830,5709655077114132859360162775944337373491862155,5513732033102535530237926935945798025644760647442987838580699047336590,207399393302591722273177579114460516917930868603180288641155526966795466996140832628873874,2109703727635435256167126375061,51629088920236004680613714503816587585315215110445451961571990,28383162620341314899998769088423538938266643815462436651040497260966582935,422945496434588320140687587785770395100186380427564689527059913370,164842446616102005132628977885848902302,11285462122904322464460628903974223337337002657,2139382853850607218198875576994,1911606725719918924455161404077,253900721957327367477829485521316715243,769322778486989097513925469445790599106261632297605903,233349840089919732853709591,37487819466750417214288,1257883702847082958497094441910,4209132756503429533856606591927,3464769506792024826149735171831691357359630524116627580462891575548914,3723877189608089100496201882611,103082768759192172988909847654061914500507960095274661222405809847276248821374408455492117997831724031]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 822248585641110662651938190873351412953153655167510061817078822315538608002088179123432771613267592279935044689786967271163344340962036842599216303755027278543649612207249603601382162884028696296068744123357077975252103528409426550916475319477455163073082259055819256186629592949964343807412486904848473467424282961153902670930944011415008094456139575455128682727089962993565215183690100094847289027075596614356537362877456875653123784612095346658830677450870389139661418997028019706877631431569051807021109418139681741770679216503220134575522510419175489161004787501469748480019214677674091898426611131491352072747796160226253735596714387408394581432325900462676672532005916172007180697386763977780491849359133498865556593350578001864880237467886022419878295772546941606189963119977927080458126200881780207412693254555689943266571247617131320233070275355606844732566410372404542793911456782157785357171436998696980444443962027411926446137801219422128507721315444933781779558832529992000481205703074568512055815143479123265288216526803790851779931021335937774315745747702344428038449358717942931489424376625024148077819020314835260768474548014095014293266257914377599397989587460010840378891226808996073110508019672151338115553117457803865618150788497981374353985435769707816969784669229339170706900553095049263163272852350033001490328164770606058688216732264186357497670358539257184688260361748523631934159421692671375340729869934685415053843801583172068277188669343354004371461998068826794846687901553525745805932014879175798744964022659755079443894475189884122485140053329095863374874308024011189038488455750813685879279278241615939692060829394866226677658512166394562761330069235382071289874444256781339215122143568639101822926708705728457330938314558856112675893345831780680993017770619434758527058188281746043757481989229473465938353327353121003308967110461989027060645144401355864674982136160573023105645774653292085561560122177625352934769273141708062483329955780705296437539346312512843434244494941464208270510249790251905682927711635146144559539805783367509485306141618169940258006921832809341898619482750689255203847354090488279410092139126314502606978758407057189590111346929852859581719577924976748999517251541806591790841721970322945341976391173500586636344018942581550531162822093534619389320514898434645056482837946655533637102936919181764663206517636383479730943229115540506609070180301694092148933251164375902825572423658542685623749490839151560143627886729164152588130379506281415902680225259785533253181874088729526696188609134886153789950381541748621519985492382935599781574394501077790342843998359060678242828202014237280632610175436482681310629801977265747954417335780975854369257625863888744692147638176363009471659714422552807498425045050847432786808009729309634044181398395206394402130711591649420774499760017553280919370788310103818888981913140615645126639142182953666251332652536159554400504100381289060176002073901995598561987295881753180583765344142739599271328555219649418476249799007939835144300118649603161943531952521110727625761676687760243077286447488818012919164040592380586950632969616865125606347825659658868)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [5709649635920062369688077963029934654043495672,297429254335577019732663546,85080896283817785163665322033730821375,1822460534305670535827316448515,31732093114755835895156,25475914821029053948445597155958165,3464731657776039245253813813571087225855231617697515964036531176742295,6302292201365414686841388848832697694390107377546953104793,162184315222353895374032518914072780186,3549170796561997211,769333376291930731960323327979023805047028331060665756,2129479336930903436314551295390,513810151120622790387408287,29856974723800339790458168908750240,299847252377682208361979297,37192671561571064389026,3464741532009469524893361125541569313099498822229025456461275370757542,28383000809649264525763350750725838854740176356135271869130280437379440039,233350430349677102063459754,26714002281350650699179,28558900509164714169720502517013933,28558900509164714169729298610036143,422944692965566190645282207861012385517822737142235358867263724977,10142324030199653918863712181591481,30911660023189931432540652316433851,28383000809649264525763350750190419476950259702312933971076725523183967677,232513542632646774995053369349946071898026205606669724892836524766681016507862,422944693210750507386992006460590580781198883157109341188164820442,33797912324418076843483,85080734133499023252970383310095785437,304682955638128525574446558,28383000840915257259256688518014189634259813095054730941139260303395823073,3763492480381408787072150281699,3464762926782958611968594084695492816480452898194162491061632828317158,85080734133499023252970383310096309739,3464721778521736824754293794986231224320173126553643160218900360470000,11348686070316928726145608163593778026750155544376860202157727548204573983828740642771105218764278,422944090069452683660948272509800438330617531621368913328122240506,285334978318753916881772027,28383000809649264525763350750190452144057484112407844897082164981044223485,3464762922362628348168614757985555815514826289678963002053934800313854,3464762924171193774727714358605071785939299245161002695796031835479551]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 35639229856832116742257659020703104353340270014509868155252424292662613135806976590331018548182832715504933403849551221020654322674558617314232425742687124073690150841854515703062361193581832758691714892316791400631898270807746816839663038866478967414856464678198033266535307238477544195729598142467327501974944862041115949588269545271688075230038241670895585769435536014778913776523417949074042654972385769849460779447318561828101717630086188549679387831849119085548639660261762055943039483671487360559756957921337113450853215619382181431215760919679250021230770098081303780545620606377885228652057412084209062670773826842321121408912260777660400212690910776426716396529647747142104294815185659238678812785142669185472840997734415816033900567696522832340087380697839908619989829698820830748233882218785603970250157920363776299402264888834758636763539958597627327659512190063832440956455778976344626244384398208589877813538214424539660469906310111347131004052420763677107385552888526858179673560387388939586389492971342783230052320205174351182129785494354352072111261512487163470566067053595506385437248042121645511969964701302926646756418769374325110231869599879601039552766132994260991797705068347693070860239566696926489168856133304613801742925402634170007207361126222251138194982577712817276152864859436980936216017675653595969585456975846256829840688394345566107243540499806331500986917155366494583539068339538216972304205071440531336093592233335433095634439887782219473866157816899504396245946142317654211301048350924173110782146402891811060107219960388827305650376913576999002443335239204123275975410884768803442746088212317361194732993499039408995051687484633026391855535706248191667638677296696988769578513769256503245519287049300645317444327405921121837948892908587179008476620525583919198527823489897541409173155977885728188595947644640892617931614189505510920944641123790662932726529546576023680808479577179354895503465886898979460942126033208345869151382332818050786611959055954865949186070431621106842423464211394856843495938872961518028148991281125892865910072006687210021400854606124120742115627758371516230334805311840587935493691531492931176367489666213547553632545168507684364554644941254443232405697967083202550843051903417191413784125959395351259464716598985105782374822690998166857067716174342787440955110069680849129818501689133763511768690618677450301956338221413061578878275526672722420879694244262028154007002699086338252769787903447009606965910382647709932688760833576003412949950420722471615297851844063904561791752166798101146062347812488671405877686645124761356296099116758466053741009099180066732549371755133058238507831653730541575525236953422766045823004631130357487221070001271822029287610449326524211423655120737482339603961976811600868114319604239641318884351291624730887004788723022749006982306374396091143242579448747507320997924120979892710357157959778719755847637537268887950770385443811446760899997820538208404096)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1385337655067984463640821309032443606781024846725690942644212566019773055498554720681160023562,769331914254906731586135930024006947924515736400567833,36749301304219057397274,307092691520710050530139676,3050424501049752415786249100829,307092691520710045159005726,6302367045962306717698954618708104287723140211866823171617,301050276284162521898294818,19960307762851802840660115499064868,252571494337902819915676777259990654504,6302292201365414686834077445749439025005741155692496428585,31436548886215157980716,252573441568105699873661650736127024691,769322778486989097514250027623202279799880382821047866,2337507665930563710560560651838,37635303532075701673537,377257298719253817167878112949366934468335122246122516475180771071837169983042,18700092838613888949980580330378084231730972775937755558519971691496298908712039554627,769333375756609401356044407289273700622808397380853316,769333375979720299180894603997523749229951269976940101,769333376247329241563262081695952368501731608048705094,35126762546024131370568,31731696813386354171465,37339507038185021808202,37339525052583531093579,27747164064665387048524,37339687186570310458957,28485033816619727232590,301049538270257989645082192,301054999191141112865398353,461828407164722774384025170,233349692371847553833803347,454574852247034997724978772,259946060457416992473521749,6302316157936127301849583231682702898507504367477049400919,1257883702847082958498436783704,3367308141019678125708656025177,3723869934872273547237672099418,93911471983275036317617855156956860242457938763355,3644649025912980940604503006812,10142413177600879592782470374497885,45169180348123860853193649605414905867516682951116465451706193516509208158,10385831787685474004658636735684191,3464762924773991808521544821892309363899746180933581895405409328832096,7302192384999163925776390898785889,3464762924773991808521544821908647569972195751213559223480708874247778,422942081544124697862959121770211097790466164822879084035043630692,10142403264407387126731452154256998,28383000809649264525763350750725838854739527051595424959073587433947995753,25317308752757778597799997450495659587059447300934741935673604461357112260684392111722,6302367045962395947922941696747610092585299883751751687788,6302367041577088013077845049377376276016687740787447176816,10142324030199653918879105344380530,10304702135972683325216325318254196,85079760439177883240811205956677901942,127825671869992913987023972241578976115471154277401144200783010204042295641554035287465591,1911606724244071301171686973052,2268149173217337386396398952061,37192960029470453767808,29856974723800339790458168640315009,29856974740725743986920746115440258,769331914254906731586135870590795508810111694662934149,28383000809649264525763350750190452171307712810345303464996601786357980808,51628990804592197182698501078595473769933495166314714381033098,308312391463996776758845068,1267801731894731082500184088207,301051014171944261736046225,19797979183146072394007623774641810,110348280337824833009084591246181799307020939501205,28383000809649264525763350750190539294895652694471529684135793384285740694,2003751400069886091833129939519693206822555,233349692335809961258819229,446112519083700585737494174,422945496140322235702800920317385579454499308477838072325596257952,769328991251632069780299463227175000562062104588590758,3723878398533872721526152502952,422942885184771350830423590944068334203972693011156243730983689958,51628500406019120098269275577796635567194314510111534793236203,276871759909884330202275564,154206675261193696308501428277889605357,6302382013201020709179046476534369835581976140148280532718,295005647204103772118818543,51628377785426686669880766960855013859519056683114914991447818,85080734143396498348309954738367799052,51628868219926032564460113940220092965742912706006059253636877,422944492049255832994324582302076342502634086594077175781847867151,210378477620868030871772945,2109692848188682590625582423830,2139382855178826843498389610264,51628966284663543328482216514724912467641983073645515077197598,257528946796050267701944101,51628990840523947605395648019099763771874523609550477122215739,307103759765284067192119103,305885389230755488955801517,85080896402679372190807408674972671922,3783299521305122776650426032057,769331548879497398860487587969375889799794204966526911,2505823989353699598325020270528,304675872592813978587799490,3464738239794881570201061630033418933756684242924100080135109260746698,51629088944181246614586196055615754637623747895392182472155085,769333375756544062489135342589925370764507814854795220,93911471983275036317617847903401221780811896070112,6302292201365414686834077202310992881134955015444644765665,1822452069906255648382513881058,51628868219926032519842285337005128810182873019314933067030508,27451890065298370502637,280497946928776286155481070,245252951014500257569193465950643167219,297423793991242609478180852,748378731548128714440346129492128890402052600375943162,85080734143383199721626390246577938428,85080734143412216007620714575462932477,299844891680778949317238782,3763492480381300689687587725311]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1076156565732111422218509110694759357121192476500289544474894839935770127600090796947926761985830974928175374778013172390545313622008584642154561125064780745299133091699940856970676125866065493877795682383747621796073356275457115592702799067526304308340711417439853215736469385696793761060992687782785651181846455092715559123066102896554174024683235809416035944172452417322737730827423599576478708816464616486581627880613008893604937530400367541863600529841857186652477262089323086539219546281605427805439699867209192662811188634053920725139729629232263481652572971666878680427067759144311589435401279769027957616699301897037940952794770564376787178497713678936461268913035734032846666399416886860919775633972217036906135857989575377521428387881098732207381253325290309778240406615330753319920284536855770448682404739125098248362491386718203765266023403552529217221825932810043332773845611820298919620621574227380544733957104521061409111592908954112176901340681538737152835513435703141648682570526244911515112008808818114878170115376396514888671958315483537404936566969668003294586281076373991730423625648802589758077177340117500419766823622564987847274749719378154797979706834039365817436353809040320021854058360034169177895830797816785073736184640712617053488029297417902998595824114370709158080899780677514308580361963730678448680837474000066594457219399967172196269327939425098878372934147723230165428711956918126589224203587285470345818864996742213438019795444949178045171358892966603780594887564580235695805085617286133312710980963140449712364628696705818941817946955303206949040707225020799732716497877026102734296156655496708827140320402585740038627370412323635800245921528345992456559590463149599226758483208266089704490816982894312171487762031016618906704984392878049991459841810649976653207386957986786697332088950654411585070454755627016791312817633591867538790399587030614985880332511932095388349732293864909373070849012255261453546995123858391825139894398396523772891542792980056530486229104333108690258398882050088652719956754819059509373651445497793366396629842689498475044287499674188639091455544808811426614020810653992878447088662686254104383079827509074472454161427545846559348133755601207051693455033057673013575226429920844892079262537697475160581131896540609765885755821239771759362176243854674316436756044330088289132008597760642473952231416361860127038865032184350925755062473622376541164638151738128189167665213402253265137232962975974593160046966411894598199515459753070925277615974827085206724061554123416640983767650199750361826974906556421988972432904001257507044559873079956625166568015850090149050801802455644215876244389543074200950452622773003813532561441864216812698509694271252941393231033555250910159926251221587166809728371006080233624944658625549819381354895010116520151239277210377517556450976122571431669384911269347919866657112171809068016525261958178200306431922193416262846515774540141936767371397764366228019655442559614670101588881261022685829119905740599076480844926619628889662276802263026263405483120965334015285731626896091468717609240847664470726030718995949358854344547781414751935623807416182418539655218765250320237739068977955607417236630789831122085278314797066124277184788402167995252995011410380519392215457852288964943345996862200010244285009609227478533866037250003838307946081267796174193037450784137408886117514581915320060521215689145778886671071227483474917273)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [19797890041791246993900453969010697,2297850062605929531583268167690,2466271569954772120498770583563,308304569089632041884655628,6302364048420842691465114320645130916312593021726090469389,15603897599007658698293015827324607888976041709923509674128241954477700422910845657139,10304662521887589036038032433127477,3464721778521638736056193188824677747571337651106000026776011514290251,232516966316725475590373192760171448881937267049032195885175440323850657570981,769333375756544062489054193133589803104158371779322023,232513542632646774995126965065464154380434639319530281713465171740059610620083,422944693161710651175409769211234447116248454223548870675221848249,1904750941246682825618804109146163378454143052256546456076978416099249340728123676,232513542632646774995126965065465314019179644701797060320471104228797377913184,232513542632651712111670423479756271925510473947770856864848116000605974012257,422939670229701209085161141919809364345404543520574662706315141574,8578235640670839564208904216004854709564963928484002280203836860629781867774755479289680544539086,143572283377537109732645917637124825551,70272906274669873505667344222594646588224014884482100809424562450714994336995010720467346207573451263]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 554183877840580920128038757320016716133392847004727251065009053113855800453811406990866751335588209962967942228911877103719379937888175407154680963020327665307223092890799485559654600877624073366161227691451943678405301149487874636470976267000352871786594992163736293909225210184809203688628789329920414667206161854119003160847695725893858280111633281069634242462835569703760334945917620065073373733807208844981373832029078863067365073335643849339564426493471105563215076238954406448588326512946032330438829830628050596145463938013320156761242897860217076895139181615364998106060309306689769005583356571451048028077158514880757548666971079007504080658169597851830730217216366286795091008609782442140924339257104804258799381043385248938447474352243323287752562167990551566218994878575609317052017873337702505328495767245237084374476319390361034068851137946976065282700077917171459720953023347745379012863765819936815712283412429656203217164998296621529866377698878727114816787073254315828837001252011398296432433435662012370400852740924342564980876935291110149463045338507227543689512839062939924912387751482033825430719839644620392032434277894862109495062298512376642670326656674590020721705639335887662910060243389210281193365193565916472662853978260669198592864544771266397196624946046279942539154243260875947414918025106205336648852453376251168050462561325746028045082841131425590344276814189437340231205804752776978717705153093188770507549212439030621498904944588443842351821180920997398546085280611786820486147182967712947569110414799247960808867768144277342002801283520399208660853529740793980496223740200042639160757002756756900627000889297816676213653500529478750687470972559741781125749720670404497329897597826467283410381803758756559912152177907802610852641810509365911357565034646987613410505066427230369819737574383804490749969350982456578618787940701862608681013617870911946432591332159926977960806686912613550988864348818301495274905300795467573418621297677679985979335740513788944069857349738318481027639983630624641651261830346034274532020888789629098145174620633500645247217810751673663622050839605379669521652597480267177670766527675903897061577382287043495783522677882739575395764004546560219249828613593534688094291191353133492608105233695682766927428170236988269328920201367464456511744275551195443106352951231197319262566691960374368193875146082557240160701404853640630804963932055405112776537951852390547890831567511584795797404271541377577453208824433004867944187853112472439539178678198263540503307203605637684684744746612618181426131089880886385213188883203123751512939779984521467875327579844603504865194878628678814796725833695074893873545112108798646199060620179454635786460476742281276793382796676282439367397125124900981962161678128544753911170125438349971318244349045434047528990990)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [51628377713586573374653459707007979046069890566476387444859415,2436545287220325404174139367960,377257298719253817167878121933218792600959737242089017933727089162210780357147,3464771154907856469275905639889864211919183380591568119892585380848198,279289906697023172663288392,232516855888783926941352593804077518470812996486811998728852512375401167987280,2287946543324916370087401497175,2525676970491576596545701421656,295009337021345648611598937,769326433623919205145962595073676541971308906217349723,3109856503562993133414639051357,769334107711771760679023038076101903094198574798742111,23204007592447390921342438517285478,769322779379057019075223418169456169030101309047841385,93911471983275036317716898824351387422538897695339,18824057038719933631408865756586604,3464744823420367718219827516986136185280682953235768989606228381803120,276872497851709278186152561,3464771153100198381846838596235582597701252710108026022316418115445363,903974209010588070967430214778590519933714138139239030,2416734624242149623488997401210,16772011610451488073078474793501454906436494026,257529684737875211390460619,93911471983275036317736705864979953465137319650014,81851853286401806738995778813869082531581624558303,658865096222845454934085231954108244075233,696981373615926283982157780998709385896674,85080409565408418376039506800398017253,207958412840803446212141798,51628500406028986438675841415385009378986342105083993535161233,51629137924164120308028900820967211755624504496850465828643838,15603897599007658698293015827324607888610666300590783944577320746298629667996862522367]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 95248180934331608615182937536144546970272784949630327919154775399578426531614083033699555917591810858580227152498345426591363814292668775874987603147762806910051228405856249642213828475223373045477801179309114927970315941039350236334910039836995182406187516865148466284383606983574473119775888164677502349249548971781915179246543756949541985412100742723874820871640062120491454082831780033626283609082643472116699743856320983036425663441990000097946890907570912643943835163338713445404839647414358248466675596212807040398883050945552263289895929185604776311373678746934845842761795201235131079028647475539490727683026464273099054272232766594939796755070904557911982484776301000207001125864728758904800599498692071173157241807037159756871818386365837504726618270087108371380350653581094507054688592321308697531024894937920478991865242897427578210363482911721624464432609933132983149342678461978926730655928963851019360436331690887287263220585006394609231051715760464066700437127215942831474495548849104926318188214620430811524301652405668578770008199003081517436563781880556514301975964215371301026014515327220128540183492363789481782319212649394326582836111560881622006469117962478808642673306082329601941070614161453427275237001827970701313365482321716882709277912062448654529416990203853318023002190043563563455282203292626410783566158863751587029640290597461662830565699245980276341707825602295654205472724218889532363483309360861958313137966400612789567836321741950217286673794528876843557995398438471844159683396653121648660076508792940681588002876792860644646571217602376767546159760827082966896025313121534253670414582567595818120378219077018771753850735544231105798230256666069474686069926123181450957581835339629018634600946660080157941570944346329509582145259200532630691158398911342326718738634842690374073416166058374145771087922631177978836140423313484506295051359877331323882329443237616155759843357845679929939828164891462662655439072149717053002341525331528842952892458954246716065610579909136956194661333518481667118122145469412022725932031001716311785028445980667435547614180468377094556150795350998583664658396932900131048982564832545578483241985161014701243349124309888949736086129586423678325493301958876946083400871810595712214288534095925142429420306217503474774799536678730658574843152634961043539752161911182373385627007031387325789602210601687900210277420340577138588819777389357619969664824143123002200772617858503502116389752210298674503833034586302196502982531142259340041057108282023742226736704378417091234849116121115692500045318992571447296820228827659362336514630529544734665901976278516965967052884602946589034976562420765621228623851253643614974641513604176659138154025425459548842007212968155473563652485249978455832686179033904326178218360265088387679580159616272501328622289670502819767020399568293227480308182733343999759548424759185056707609645674735558625712417877709514544093723161319906598303212357312983808479056)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [93911471983275036317647570553898207715560294458552,19960000754931576289883107172820162,52912683239638986424943586429415953163447532709849889831651457337559890031513715504903604563453562958508697265349,680629209026759825809280760204071692903626,769333010381134729763324553077070246346901843222996332,769333010381134729763324553077070247067603127927842216,85080734143383199721572292067951682992,1047162827238336925818262120912915395262543493428526596312541419931381216947294839853225387519]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 44845700940234979897007405790744483609742249373394100016454653360213962327291015910594040520055942027153013068560576247807017526954874431442924170632909022204781566222311612076616520159925531709870211472980047119719733177487301305095870102279246495541079048514026725534990636846771649205934648824555126413647870648995266579904924558165597530557172481282225098904905285370532088531057304486851955342331784930355933166363057703685801450695335461385507540039572416396145290723314302048947339751901434620737106454811324014108204349490318462611463928629969255773325142427902632982804895674308171779178700698905169666159092707167607287385790172393688714652786467042982102986759176775375077968605100746540368326494306933322632865825970978399659397502046674956676646002855709737792740802639719949880811215836191340339503173593765517310010131910992696928138932716883092139710772321858124920950202816012208651833778312562660736867612240252842415744212359234281866571733024497280755839348583991841224252210446343747664919640759940484032002153642481457262875668161360454320114812022633013170678082456208293100478862776336317934757934372917744937889544906249314211099344748874325946231301033725873606877907315075301843764545709287926427062160539216795655170163843614291636264004021663566508213469410148713719543051787639334449287901598182848002030868588699610261096991747817198316574883707878070905377834988374975214925596599287336744727010503461903539858144068528293918838315107240114641374099796855134950209650897254948041109313072726252285530701886086965681971354499197543448414821741626639955674999905954334125573551464893821865291391596015146811449250368991233570377007104104146152062407833737395918924517918139897708097931104475870719396342434038037901559661395201731646543977831643582505853331775668964246682624726416779733449073314363770739306076925464901020464931434920524116453642145446045293004360651036304631655425904954225741056717640097416787457734932677554122792125638133236660969265496509215013930730979069687613758615091758796565268680390834458012536876552124665934684196863882890583201727238677283549070079641978858517783944180896531648013477581360407295635245367391015143908898227529726743659619362791513622707483563799081705594492805116224504820902021084068494290406298002762790031637437546428478039669158758295800481028204292066548002544022036884570705538490023468114458916066961325206975740794506327595556752214929300815182697866421095674829416305581338910024022013640486391949498069965893082943516544826897830263854075559221713038684462088655781201785353810316934821929263514376487620055585941933605738393616949432253496536117134979137284199114185403265089610026854164749647523953973435628053729108584510009589066644967787900872756728761070121937223388722983663408718633501021)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [11463802732333378456744088202344026736463980191,31436729082983253714592,379621450331966111025309348,33502710378242754946725,11463802732333378456740459949145656952175732390,3060342538362442688308166010535,93912765622524450583605298338950961214755421038251,769322778486989097513925439735228622969204731329881772,51628377713585477159222483394152914422656595180161115616454317,696981374102832873534429055931778861934298,1911606725719900910056115054314,93911471983275036317617845480236920229736818648929,93912765595281257628058358675928207792506344286051,422939670229692228888350545845298832190909771375858619272852121561,3464767858876300299813389014381955053642039054388363680589180349687807]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 40690736843723199799384043632778277217250572602005185940019917572573723017168360084946466957979521839005674695570728815189596576478199498721665905404797916151969552308620213527088458233255401746776379785360810234939987299382453473449887014253189012335936098869881977825822659098584499098946328432951239245978191920660237383450940422585297441901160997291685430685606925974220163935435556989983385077585955698410018499214053366812532508004171553395100320625690801450822763811619496331680204717714362888468556747777391034566919621303433718291252855916281576386164355682533653579053999631092077480705013091987774865144419516768214805020119791294936221093474965592074381975184842542792582535198807214951286822885349875692058051704722727950581271032069717892423444363655113999268338202859653060205266757254961706781067663858016441361373319060468683041721825148083788360388972172242967086050551698161302451176251167267483313951455610852969084120501731155058065808907434679267717869990988818714624374594721538305098711285216986943514189984924617636311731583482981662884235990452597161382684976985597062472692859330010140840378406470230878200784805722174573787260055565493507242005684430264497751092928571893836346558934191689169232388133809595045808320659814249461305345634956889242217142140280516044113276648557923525605371086166439189438286105783345050986284951313950527760691707937672139173305946107139800766293492645270206316229320968090235365804563057903716249925354147352024758199297513312818960038188251626782075793271778274638622625040567507078888702984066206924750820254423103322852743201434291397579192405852731760769798232498335184334477495541184585371038302850919679493928106188028588764527346890459944565288241596863917713881920978194119847831999282343644709412144233255990083081936438030887037265745912530401601028550487661245865235409675530110454748290611513341178992129083763228007022052473869976960164147013074903148263865116100852929629039995435937499974240717574724395377284870632632979270438311001203651813006961147957209173963459873534813978195599528952357872038949431037699909110294366568890539141348389378915948080232554902128962673913754378073046496215595663455726655043424805530114886635831369198610454883042194358045574831000050435302736670778935873471203927785987119692932378609964129166239858941261319302066706528313532151154772377882266014209700531610054555389641008876294322081039864805531708300467241760027425437979084165911446485446185471005552347769739750268659908914932540561009599354058727319393283437835291800869795314075929285717163467091720323976938920297446199794696605119380794496173656955575580466506199474566712763663254257160805295922213280190153691778782947975903520912917310033293226437499099249849832952989417109271836878981563101)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [11463802732333378456740459949145656952175732839,93912765660636075678750406246848917247113460721777,93912765595281257628058358675928207935443930720370,93911471983277030403139116403570296879155713943799,93911471983275036317736702237612198810891089881336,769322778486989097514899064730519133019259512091322617,51628672045519697167035281542527648913198260636180066514249978,51628672045519697167035281542527648913197227312267164118165755,51628377713586207999244129639815668188654447102300328685742332,93911471983275036317697088155174258848594792818941,769322778486989097514899064730520018895320614377367806,93911471983275036317617855157842375940804722305279,93911695159511728158147564962632505077139565193472,93911471983275036317697095410500280140228071794945,93911471983275036317697088155174258848594792818946,93911471983275036317697095410500280140228071794947,769327529749994738877381259543550914662521521789217028,769327530240807161144544813891447051164400372482844933,93912765595289233563970264561088406453141300848902,93911471983277030403139116403570296879155713943815,11463802732333621875383191149254001621980162312,11463802732333378456750132831442099882337511689,93911471983275036317617845483188759721234216003850,769326798999176073425922217129511768312614116297812235,93911471983275036317617845483779199646780997511436,93912765655191557808015390831434923528205169338637,93911471983275036317617855156956499879702436260110,9637101283743196130454800032111308565855921887802485254418,769322778486989097513925390212791200881726614085576979,82161009804942243251769646047738165045446808452053446005696790,769322778486989097513925469445784695301300976866306328,769324606746720077071544911599843956805139835991107865,6302328130556603658085361516352500245198178193729660397850,769322778486989098179675440746885757509519527256533276,93912364181867684076841825541880815713893546731805,6302379014197608959910996726496668637893143829649122666782,6302328130556603658085361516421830932027131461480318511391,422942081642189435373812374080822107048448881293616129100414724384,51629113404235466453807173068940817803924569945439987146434849,422939670229692228522350650283553291226520664634359460959394867490,93911471983275036317677281114545836879384482687267,6302325139229510233379721891483547261432797859293389138213,93911471983275036317736702236431535132579640650022,422942884865952415223253634622002529625960323865973339927684065575,6302328130556603658085361516352500245198268265722207807784,769327164374585406151651708621133809844209572669303081,93911695159511728158147579470332636263048367319338,6302382007352962213599507457671904940811379376192711043371,6302382007352962213599507457671904943763092749307281156396,769322778486989097513925469445789565475923616811198765,6302292201365503906157730182135071004568652121911424461102,51628672060496800794011384938007122171251469040601197526133039,3464721778521638736055096527122857931067836036419104426879467991509296,51629088884316679162939565468430856862167278618751797952784689,422939670229692228522350650283552967104141668849477527977662228852,422939670229692228522350650283553291662314244236614925251671894389,10004900213551009456460803318627382778484537273229082110326,9735180998358613017389734241848928362167639187724768127351,9710661069704758795656000689414523415820107238518667094392,5621571819771138089416594996293886519496666207135000640948275804121466,422939670229692228522350650291529876809420829357732413240042072443,422939670229692228522350650283553291662314244236614938447153604988,422939670229692228522350650283553291781173419168240660328530323837,422939670229692228522350650291529876809391808348993217909832329599,232513542632646774995053369345560719432482072289375023174146272395324733663617,377257298719253817167878112949366265342525352551560728780265500937956404898179,20643139706074959988010247186309748989060891370858117083373831296219726245333675321733,422939670229692228522350650291529876809411151162107051976627628423,422939670229692228522350650283553291781181882239453936867763038600,2238262014321480071921775051617265444064312003080404369632461034348934855211395465,2238262014321480071921775051617265444064312003080404369632461181976939438925097354,422939670229692228522350650291529876809411151162107051976627628428,788460422152861750497573411903023021868579577056316879863313694857953338986636702178847724935057356335502,2416734624242149630103517407632,34156746505225290970786595963873681,769322779334455528678162142161311071197327541205739996,301050276248127121098680798,310730685590804238764616159,301049538270257990450391520,279812878904908067903166835543838960099,422945697718667662525073337112813498311334860298421425426773354982,6302382017950231768564482586395589115451581853444320012780,282306598520403114879091367480601713582750996463696295463389682816080949496652363276083701128929448366472948625904090731577485823]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 41637699863972145251138598882706332223419235753835286920952538895675033419975907202070218455946634553005478119380905357415433876162131411606080890414376381220302681689034840147446081584351738284302752497731121901715378112839740432029372428567002633736951321600734765618718899670724633988715893770213405109232443490808608256935262204630214649027121344211678946268903174877879265673883932768334280834393993381649186890699578573238072824400297189892894742914798976974039200178452269257113367713500845077593230588404605382046257991854158037800658127691626365857801251921921687699483033208726528004824405791065586413619605583693340194375278921835997264950602084108243433554423171309463391283864586354123871277731049796854002896547120890454403420172869510272100720732000688019817508424469622067642038859567066353486333948597881330231448766453913030616995085733401313762253767334377494564850252330968564635339192806786624683481099920688873533771146719794905468396147203126785259548544455096262860942783742296024901888442574363560577676230658929677228046904204189347913607920591888636586649041762146134805617718441618934845750282892479683522577900328535132913180085522223680412578014674303068201390670986845941466493299601619293893997568385886021017919694670072434114774602598245535735366477839263885545737319464288771633981091490777342912612349157522745327226166757478323350821781593185270461850816145858285948538322910538970375666068645714415306632424647870783300544555390231619295136738070237669273927905564099199646696734274303936755269885075397555256543703866282740565629553397835220750799071981252229340146697659530161675602487255870687586250522889815913177116999688794560447739738011345634589119275942509806557506622704803558043073129098141711200351466003894365028182304008992700743633252691837059119679836073638893140108804134249858523956885195848406062349628882478634032670768589605779269867783679128424988021520729443060239671025148242357368585931020420866727971117572935614638654712795977024674845918119078002788467025945816118015067336130165956916144680039407556478862032045338619619186863463774024073200067557159862959474250029964786492705220740857796595071077570112098652208791922815807875186466120152115937235670803346728446611518396999302549384322851905592580710873057022567226971840210640624738141445416340686648122568163070258826415002331692416219632580987036278432531811292823955809000109227978971239567750479493167513333662679931425928940310044060053853844971544320377251128118824443883651158915050442526845913209787935816133961586789411736706539919650019755569335888240696848190962161182314697443442137297708586325688601597216074582066460572217990382370474285953762723425820458670115197245845977686388596492009522101179105762526909694628240877007587569753622983707557589194508450904604209686369232478055516265856988723701725998526918939012724606057636933827231307266857813148418978704800747825678958370838992848119957343351985386957023404018259067342539743875462677663950089113721392935246797329347144203872964228514159161834967051680270919512770861024087215613167409594624520857313299327704346226945845995892880241335096289953302759363227190419578182726948053566051954440235689125529933382453224316300)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3464771155711325491405400777628168178328763979675124532559895497320982,6302382007352962213599507457592639301301559185468514642456,3464721778521638736055096527122868564161694991136513220329243368630810,51628573965805081660934476778453938778407760094603184199445023,2139382857244862179753859852832,232516856225867189450589153895717390256730947819905547732669143041695951497764,51628868204948928000809152076129138452857256598073360638028325,769324972122243753977967273678982310919458459047307814,769324972122243753977967273678982310919427672721730087,769324972122243753977967273678982311027566840336755240,769324972122243753977967273678982310919436468814752297,34093528557769791253040,32322316867520503622193,769322778486989097514006638706749533917163985973815858,3644649025913052998198540937779,10304672444756324963756817030621748,93912765709636736515365544985574860717288083171893,3763492480380958365525487561271,99061639736,6302292210500112146927858645940545045317397719304988142146,51628377776448682111757029668579875961734157597173455426824933,51628377791417747256709470082551566939622507355244430515120871,301058541290275639657802473,6302340103178507316459024468322832255609053368940320008941,3763488853161065929439658781422,92968636744614980844836517283094370424989893840494007990270372593314174698632288152012403019990477594,6302292201365414686834077202310992879363725187651546131244,6302340103178016661951036721551056661329731820714473040694,6302367045962306717698954618708104286690050398165597957026,165506330457177641579229992759609928615,6302367041576195945153625051909507368082230432351518993320,15254214270175963456093280316828587,10304662544862787635142154567592877,6302292201365414686834077202310992879363725176656429853648,51628377791412632000978811922337804519060176483869810943732689,93912854798262051750550924819244813028989494111189,28383000809649264525763352579208735201229323419351404226272773533733235706,1904755467798488772766762883026588670518395939154253237435058854758350750274038783]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 35562954525319034213239045942900235929961788082649732439888990139787321567005308505180745262529965539195388337915061762340237462148738546470740982254604957319499435864453722315983016757845129296971004032223590675357522181312336787955041903909127226618144600057798945826676334013235193089872116978035745369963872301097537444845808348369745341776974590561511170452705737923326552137315232760052401686685713237255680636209680251770844852293720475466956535772270414677771022539217011145954571742590405601461235789499951344844556371654005516461372824159378614004595861798419491694248041240683661120671087811840136144390239308465263442966453541372275275762048291399188425061914208970475882437339536210693867179511886752772634961833131638660633551938173073173976753998455480339008053036560331161146081258997248994377060136159765212146317825531775829702008533428301111176524682078685406128336639959994010865422418915819045759618273748028890283656425012576515715555609955813365205241616597726852667106926419277076645904427370490876458261718569512702457595905686675408964247381610745504611086311245199163302603200419585773181248369296080284393692794862460770128213620082227756572989264325071610828893739522718806318140634941703498438235523604583687085259896359070503509543993225762554899888021466401701256127007187029495798101784882626137169367015784097459920475925973832584361643630566144598686697519662126439208567942038805947190838887010234053041948439008482275578452164551643317330747354064658609841421827574893942496815953803252391441650543712209745660224202052669501894322592246648654460883827360952208125556442366236543184292251043287613437572907625416156314105898727363853991954134317058796024852136969785585198739109217602263942073363952501747397887762412189376976572490910679355281337554608987566352743725066687970048193758580731646502400409785921882468968277151170548601115786942935475894852652537535597792791466322941144054115900491595402001739835051613485133980883661467911824445335146193855871090190086861420731703514339066269482445881847986544540790384855189161996524789938039179659088991319843042036988873278563032315742280725417120071361929438359893268444509029395621108415294712308834334601625441412552778530548497320926263407002970351705561165514154395759867001972278142302820479031883272664811743004973297761405493584288107555704909887839081190737205173331646641174838321965724548739190137871632865222154671190630426455261717624609017066231844036945394828032099358970887788312149121271062859221880293557486823649864830344518166606193845194578646827104722027108329791269351846337669798546458005526803436770502697309868942828073208023638540029294218248984750607763770404928537595882752044250049100948005228433810166084564332721638724024786658859941917349872923451298357364922337974222379767710741901657668724425371717738583055060668770530339353720261798161812548066926337232508729932817008121715122289200805976472148043529808721833186025848558833297319993787550730334958518678774838742458794408744190500)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [93911471983277695017136994352625953918465602759698,769322778486989097513925439735228622969204731330964604,1822460533715320677872888360061,769331914478082968277976400315108884586160872393813119,3783299521305122719464814521473,17850550900183403722107629693611158,769333375756544062489054183226440939681985554657062065,6302292208673235100264229998185939004864819803899666115762,769322778486989097514899064726892355848646000718916793,769324972122243753977967273678982310919383673734442172,2831117511216538992490458494861753013662528560509219905922326772615928648633167042,93912497986343528126503103842786875155152528223429,3050435381382128947448821460168,127825671869992913987023972241578878011807641611281901683264609799638579558016375744670933,6302292201365503906157731074561085102171135677226061933783,6302379014197608970801361695962484384889182979705338604771,6302322144247146155791607780413677229001605982918255324391,6302352075799429687598773446793107721295943647652899728617,769330087377860069286959639360796845358786654732823786,93912765595297873545942866514262281199033123089728,3109815400085126236027799711041,769333375756544062489054074273209634863365271795281218,6302367043769831216152282687921099321186036513910618860868,6302367043770054261715893089297622586266719029883718348101,696981374102783342633197795423546388786502,253228319048638126180440218127293558091,51628377713586207999244124986706267695714617172097994534956365,36749301304219056876878,28383337896203586468620555602625332718785813912071044293167000459605716306,93911650558021331096901281890014701626969323613525,28559781940608933891993492804644182,769331914656488943823683278378145892435236051397913944,307104349664727077663747418,270825949229275392853552475,6302364054268231925103989215354388991586048906406921514351,85080734143383199721572292067683249521,3464771153100051169485272464577301472836893851776372157446837476142454,6302292201365503906157730100916292443324303997836257930635,93911471983275036317716895195802590745812555541909,6302382007352962213599507457671904944796110417435016048023,2693815559385141724338364525977,3464762923970449211628983513209123361068616198675139758162612615130528,51628990804599505003111927243788441463987720949973845064035745,6302382007352962213599507457592639299678101468647621668275,310731423892980920827293112,170825757647261745665592068091436707261,769333741131953395214783744051169433270103988875046374,769333741131953395214783625194413977011352854191877607,4169488442508103744443887398376,51628770125241620315116322976066610046850844197998136044826089,173989768263810091264442551792008616645494710167026166449459899637622420511352753818940606569493406563949663857349485235243593215]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 277224960918454528555188387258617473041099232367478572114572693879349559988540406463605839923411254715774026086490260736010001860801481158210181338940163950575000647189005449734070581562786526188771175791222873248943492661723559879056859323924137636808837238371410166272957291139065775225397422633677019446928415973809955018567593363719303987670773968269308849099474224394043171531857478056458833019611414847617390634929579655610502017956034696894870471118772238143950383254160610511605766188808135531316563604232714505752639238996701175347547815774954669154461087314225541754059445022501984517786716983095598272723877581109225656678081742778871775498111677517536169179768897681198473084933016973710109402344862902757750366103279737921712341292623695958110619234121029121444527457438409992112000715457677645643097774806780039425173253901866347992203308863020809477439515355577397945289539100465518537879991169004637604687656067677034853864689617666607778804501972694733645234891138814589450391055328483371601653012017034865264583676667659508825020031069021814489436879932706082905808447169999628636715438290951811181905574441856322643062429555475705705759500420090065669765460236903941323925269372932609936578940307357814801990277007948783204367482866679349870583062168067345105055801460923669685159934222660524916231406672907049258422015924209925548340637863374576410900925603875943949075434069304424300745699527543140061483613198807202796701569686643754466461197948982282205649707451714070999158650071651120649375055022573726263727944601241103295867079707377223039519451441494872353059184440961830679169335049167999368296200996743332216869167688403216866942670395201019576279169922057179827890353965856219929773643279011738953252213795863935040909770499958174100568400107685571393491496981824900642767292721875188829285198161109161552131352827690135213274276419108240429900239659482692661818477491890897439886589735786333086243380155886659785833266253538218732880713184415146847061039281894466679556197337837380722257213627801308022582838669616417320827741000506978105160679699856127385567377072932514968095681557284391712164181612709501869476017197350487410472128098596303474063676644380590996134271345812144932546113105841138528159081290947213187504082172730176733534016304948616100892562985568655837101918191666730424049556426499792746416047157321104247291906599565880116551856437221397438327826552081071082857930037584952378935002469771229032658531842751890807874076030681649408439815749550911263213447675316016170263826335464975937746613055554436824490422914468774966242075630456192530231240605704380472266918375805167222866404964282551334491777704062854085239264205799294231067272652902047308231688040877381778596448648399212837127747393430308383465266001469219986446810323625442125155393343139463276535798395245988931601235469939108248424848245813564959570948086367927885548816776838510009724818794537269515765989332843427819083190269238022710143212208258770800644875900489468946091364260752948073820501780999941437180845818870113519011504)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3763492480381408793662777601613,769326433623919205145962595073676099033181579528908366,769322778486989097513925390211579175486538311252323919,2109704938332592719011907382866,6302292209403985918929681457287781421517857017327852465750,6302367043404455785028192627535070902847543732345165327987,696981373615975814883241521659121436208756,85080734083962077393206224299293126263,93911471983275036317617845484959647152310332960378,6302292201365414692287900723820666103900820440007258156667,6302292201365503906157730100916292441700990519349817388669,51628868219926032519934846793349136898486386196666752024456833,6302310171625554637058699089717072305361911644278532353667,769322779379057019075223388450432007429714987428621956,6302367041576195945154290801851097903331432781922476240525,422944692793911712963649807230724535253532625282624768140261994137,51628377713585477159222482729538896723156849570552469678993097,769322778486989097513925400121144266441606245995458386,310731423965091317998464851,769333741801199005649744915235220381052751078705475412,304684285785520988621418325,299847992139194518105272150,51628377746512743762081374209674815927566079505162874016640855,769322778977643605501672171896742678410439468764114777,422945697007496941920473001260264923070296101360733484501066723163,304682366351142075584098140,252573766324358365350327731258912550751,3793201830627298631186435845988,6302367044500805080381344548399465002624860539711684620145,51628917244806235798455600337356380983022570738892937901649778,422939670401352683745189215958265006645937162013391479182565060470,15603719710692494383181637236153003328155904534781228414010112592889098179426281205623,769333010381134729763324523353211119481987935369113464,2079954714274128687559286910703878406123387,769333742247159439847849080575323184482304697589575619,422945697718667662525162556437132552773827794997341260379103440895]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1770715048787398515825150876021853067231923207587420269656507627841440106303214213262244569930641538883808604545456729004906913742486062966608669819985561885912793479372233426250610972806226537999576891616403208313611856549317574775558583529372709723036853924914288860657908651054255303098070571596651608555267713763036868031825907940075148380226876361915931128570264601667021496038432984095418731683912626088909298582026349827414262096419373345345303225957765789636869516502661921476702159914576190065256367478257616785333521556874075683992661694949144397262554814226442583914719410706899505682512081055795108936155352025707918169297852954168279187427154552570926835462118388384909703056108796221243135130395042400756677152899058511936046644202227585003621465241565622986647347763895637166263983606654749852387052909055380761835544576878118351519564829346158464331514834502900445976248428569517806036293834921254426178748081284760033905289152455643568607553647621818946975101409733821436087258559730582366114315712798255751852866587573731468864644937694215158068515512131494450037918739699939522682003801452972395919703452995854315794344451808354369615596849151381122045537900615706837004035616551896116263268895576436978268282307368955226132348142167729248796065138729746030543611155487230523598899598901444099896843078224138191122214509302086612769892478292330663658100563141588866981018801817838987819963531461297555175019332262234053731061438259146085023683803053194293124460754347902210242345042757164402799441792511035516847546887337562384316985530316901939784081254506707921950254696362456277498408145255320651423219940880857942977726400864210588507782469629671300049949768074631865268233155083390498526207503083681911506015786232865452663257884171228568204409326002441906191829687927202412491439511024853751550728157664672171904608518962726908024654021278634868817749904333148800016626958427143905911138931777217411825492064523515059163463440597868834320659401209042662595681285190486101499744092025991656625275478438502925496123004895797586423689490314994274576392252239276873394679910931766413018271973803463890742364541835224004505130658482401803156633614553567230348928750345026752964652315469974207753255285172976910626825507650959405668236450322438967534569144359641068340454982926975079419507702960434213896621304126815852426751516533960079027091630306313147791622380297973188194890335103428668611729496639405310469870219794050008759759394092875105568254267884974436844322300729131353291128558963039248412541774632235049448081476058105548007130388393730044974003341001403754033154737343060799316589464589224244088182221449067104745789411446297105869295850202353880062580753947427478783629434417553503973378405248811170738449425589431880720646894895696147605193110704513826842931094060503783289357368607549879142636503909461207299295862432249525594474245002982005990359534142016341259955359304903222218698383255290532)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [304685908990675565065711621,2069084293729183241472666051686196764880903,324003336069832340022931464,24989077542822864854470062235627529,7009729205452043021144077117261495885575864456872639631502726322463596583294895507382537118357265461383671836,154865447301103000503297311634258276381,769322778486989097514817935082428249479789119758676014,93911471983275036317617845483631661722988340064311,769325337497538745181703473155497509529901214471565369,51628377773457719010981116913018071731622359327492830544539707,11463802732333378456740459653204966504726999136,6302367041577088013075186349858220153615123770943305166948,6302307178470023031853113070935556770807719131946379653221,769331914478082981570824295353402209802145629209899111,34156845569443243731684073558126697,83086648750900361437859911517564874859,345595399318425169981745421736053790046882662412636631727602284868742554071148,93912497986338875260580660247309170351082575245424,93912765595281257628058358675928442131420647010418,93912587189319669383073226390182260944528599167091,93911471983278359631134886810561919433235986919540,769328260947029780716813404466207386754363190576296053,310731128745075742011338870,10142353746805225920159437116420216,6302292201365414686842053706219495724002141659663162421374,769322778486989097513925390181354405781980768114061439,769322778486989097513925390164422065537688881809600640,769322778486989097513925390181354405782007156393128065,769322778486989097513925390181354406394575870552715394,769322778486989097513925390164419261290285314850992260,769322778486989097513925390164419704084216068933398661,769322778486989097513925390164427082781845557049077894,769322778486989097513925390164427082781845557049340039,769322778486989097513925390164427083700692034172235913,769322778486989097513925390164427083700683238079213706,28383000809649264525763350750815047280052250703460183387035254678211833995,579269232554778112315663697017303286331755973190207195208783278220,9367382068550799691383730955332871084684127985103612948621,628634369274414293580312772494023801619906679028784331748992626831,54642195797007034783113545216395755472417493461349058574954640,516740059376572282713774868080123723753454449349510660586985861266,273225343545102547842013556105623223152381836313525924027400028607047711371411,579269232554778112315663697017303286331755973485355100388136104085,28383000809649264525763350750859643327925526527983728237285450566522122390,628634369274414293580312772494023801619917559803702577195499401369,28383000809649264525763350750859665105997009468050226777202463027835711644,5149772753096001893009922455343848456512534298435325453441054604013725,516740059376572282713774868080122749979916027155103395931892232350,232515972465251537749212355011978801099977613438420548378877215498225593135263,8578325277218205603704246597219189834284169464703139915484989050503987254173816885966698202050857,769322778486989097514412286890359495715935275348930941,3464757989867331448948370061387453793581779044857480378968843385844132,3464761276858071014988854394609683683437444757215176543979276114080170,232516193321134635047229006053825446487197741776521948749034776397569368273329,51628377713586207999244129639815668188654446615902772836708786,28383297420074650604151898805173193493649611015432195847012889098344509875,28383297420074650604151898805173220724216766861416611398759775560401170870,28485069869609223139767,104451302405489967981068706697563886236597719557977500557559550995800173304584524727076169378756604351,3763491271455481086051918688705,6302367043404455676133182671391275502844833636523275727298,51628377713586938750068244261849138477298637471013995684311492,6302292201365593109138524710285738785418190036075860472267,51628377779437452826294255610872505232727705045965263942726094,6302292201365593109139189973310827786339363150305047097810,6302376021042255706221155387844466774927345541182047662547,9367382068550799718608315286935441853669304567367996813782,28383000840915257259256688518014189652204715635998199046160787068924735959,310730685032316102990311896,422939670695591826129804353275923399079994510263494938501164839395,310726995683391408845107684,422940474458853099471192785061772198874155134619789741356834107879,127825671869992913987023972241578976118462482129040291572127048455186739743796664474939886,93911471983275036398886147691666638797578955928056,232514095190278122213226520146467416269378605776595668498956986657476191728124,4745373553088742296089917005965748522603459055720001332562832751374847]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 93009828036967726242483363239734229095257559906736274949220536753912856562464535148482434430724791126221230717969247272779073850020704396726230487678020335774094853116523813482958441179179963856436806380175248969137874310098213628344907402965120594957349640012280517491475417033788944999316624174154265222880908123120349472547134307579810729512669727083445044039403996375973991845148177940896020097120946886444077210620462992188366944660761315793884441127126069252543456439160387078614339218727010978960298024439923322283477577442085759556631637384706721599545614707408589738691454925320027140625090758436891535624423041814068697562812920540185255857207587953921526244262322795623377408226254078080624098609260341982711546438552080902718647051729298659870340473488610435605506853032840236283286234783308203664082326087252868637635063621347372827472485462432423592008678992110738402237107779270925525107481609740056636729482385633023759784757475613525526328250916236496125422196174574596294362663831789451125766747374513653368301723132007211903432323881482197285246298248539624175983725848559022330129347326648870027027106861478361582023374039553310308187409835834690713471323583425252546337576007876929190694939899656156922527389044186518305899204822149362102662267711780416906228303810209095648400623584135453034167028407791375204202654392205971044224453670017303915862265732549707959626096829761383852620870147443524497379106456691953821218468591840003024792792392303990420050771677335834146419448293846254167737062836922294459475276826195360790531114038076523095106135496951390767927334839967252113867734524066509691849780707613675415523904609699117175042507194484643038867030918192449054349772130644887341152165418874624055024229194558361999749211284479140772320512063522906451737892888477941623983891937099163497359299392838521000273822100973655565043298262465551602886514666304236947984872133762755210442840633107107280566263722810961112661567460925983538179710264441323297203893481272187308498978141399838469931100975462784811427474240641153921444389400566520457354285292673686189333873626151614236138658700540399953104283692649046552403275703834988268464385151201945208504584701837826806114461972298571896151319984367664641444449946537512518824739449009559150486572280508464433997092720479583238006587442105946181305519512127981234615018031941084391107938075908309396493111463782422998539547692620371623968351454699203992975279508808755333310703470036029857053000231419057433394380453552045590246001182241177116142935384605491630170279690153381064317756643842821161738219772794996811795453550947189577361894254634188820711134327795480764722746852468420678795958343234749071718939692454581409970474573767596651939745843138516518401201476852157907177443177349554469746464813568585963312924849281453880983442612162216924137110519848617724438104578180292096959693491519726609054771231852215785785036416601573025301007406966432998057518932858121457320334687825695303987082275825568125695421337880301309498360634075709754545580993308018343561971427220588597607505349908190211669141035743308789250078657162093911868496543295180343603180643664023342689575667432935866813519767722815473149852837913515013338938045389097737522344)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [45941488406020330857405390376800990565524211207328252263742316695512166917,2831203454302309774902142787479496776367776864259276003316552941250575710547096082,232513542632646774995053369351042376580996603926804870636792463654863396975126,51628377713585477114544757114691563923622344267164903840821783,3050387024349236269293706064409,769322778486999988544644906562632458761052374309286429,769322778486989097513925390180147104302810475955237412,207399393480476415511370436487157211249085612152423106530053628285888990508329087263846960,769322779379057019075223447880016373450939421091443308,3464731658781135709555294752768927596272970789132028597314164488417917,6302292201365414686838065454205823784260118017751670600632,93911471983275036317617845480236920249529102775287,127827129101399921483794417352574380766167052260896393550115877199858023393363534321824767]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 25334416134054714159773942767619646802582562694782952800509301912824442680466744392214165055893983495868311065906158187769006234089692379433090600890670309748192533990050100373875099430707649867333566042127898598492528070401558395015785738612088122189667019279221714920171756290346739199391717247602708420233126413952366574512113771955291767880821402785979404181815620377363452980800003094372572046908152021773214333227856615841882846466048441773768705049591577932728492766144451623674215403010416234217841493117330882158956984811941999368494020664161013159416781015994670289570174040407761300237122601135150709765053616491893555280650441380798523448628027257576481409023962224871856476664137045291646744600319803018930013814671800419820400851120556074088324938888297569219516409915521181128355523549597584946457546419709339119026284059702887010372798003524477116446433181836920442705526488170800650945048214248786606102603995467577183941093796396375352091126171980889238046685646669265666884527179318067054320306212306502833375265978480252021449840788065701714363293451250742192590914276902575910968488264132655948707552005556000830681850267702134505433594824657087466319900414118612518279117893057101982593910355744885417638453737977728253987868861121720972597097188709191969394194137254067720965361144738562087378075927218790212018473070302088256819261317737835790655977254198454412445636037526267169246794433964918483063371388307364724318350668023394320757067348304019374573174963218797353846258702380916489201448923147548429374373685777315046560716161120704515083124919226043579262231132083375361620180292420638473356270608458909791230890717378741796577713683622815862907448021453034202492516909877698557773615011161593041319683627073970863671856950386074698808782190594102556995873928321275747009668854561802212270706524847488719665800557977024164378908128729031594058524305616795212373776983287692170553390985619898233867463759317489905540622215408873253172526871072688242330813113363520434871318439424522824333100755917022111050486392795405629452867386023097513208150011436359650076130100048356402220733832898360936220348384902071298870799493238135193507734995913856955125479467429526584867671820474671446785276688406949254698664829980290627749608908036193665146046126461944186161899884217825783510939637767220919751582915369900648175201638124748233487908462648990424980007827509050272518804489871410628684297782286820910643172237031714904256322115874437246542274286480714040520759302612992363710677648308211548952457273414435667725976785924685286962105091416664129278503705469071324353828881759732736844704288612192251011438538675428940259533343436810497730708788093283071922301511999565990608693457635954353138201808091093296653457828030114451635839612642084583386300636369690164317156680414875225917)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1399389981974289362395075641260371887797648]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 401 s18 13312 (Replay.Compact.unpack 401 13312 39272349419559779640740077906256918554186434663639437432457856585826300000830221315876859228005295034261095723775069996851708599330102222129927334039198164897541121825022580905060390166579090389242613932323956186386385806278306078283488910592940414457366835330444725060218305136346790642332085482728179927728240053535821155098233959328385094066675020368713808597032083740726593270957727028931067386512545131037222673540804089042438175603695718013208535325497366101472887653556288249145217144702250172615722902724826493640074077872377455254035708819397801154611799732299990714486145976904518200879168502017352873608697127791624470814866993680729710593649258252601016363276727925374421541443034633408411678633998668064565323475542801931294620263911891684757293487190709843879896627038752578389622305202706175136457174422298560182024180694099904211886112227549112427872133564392467334831133369404263733639329450999868157553777090293639714714563734191774387954989000985432171737274807364904279972662471360002354219771078865270989750648766852892746931040278883962918401474803404055755651240687029332903215580779321803604727662326218067596282806831740450541984150314314559229453543671418286503723003210457702400820966597846290316639795573120573035129998093668662814374690218976038948993442299692201019646133391774405036110022021480219201500115193182047715849592610238014700014011125505317815777115649569931409120182550480034696477357769450838149474205911378934440810042996102911799278074400070083685414283089173033753307530021433267409005931356905266145442398280641074345076458797025970596104914225899425249040854962891736237410720087201041724403007007496406224644523931993069202899605160789339262859190027466031967778984228930795710872764585785837982288259484048245558745172422023621466121502844547982055053387918985014428105134265357645226396851414976952811589835132728699378075921628245461520853784576882088628256698774183384758837085133478547891705172856680986552081664630978875742405733014224760799104009939685121439785385531027439663896501457339712583186731148517651863843343177038657235535824315564097458201432056025209992116473463805078075096419211462801)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337526957153710230062337121647206944239619362699123633967595520 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))) 13712
  rw [show get s19 13712 = 231584178501592337526957153710230062337121647206944239619362699123633967595520 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have bit8 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178501592337526957153710230062337121647206944239619362699123633967595520 : Nat).testBit i → i=40 ∨ i=44 ∨ i=113 ∨ i=157 ∨ i=169 ∨ i=183 ∨ i=186 ∨ i=193 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337526957153710230062337121647206944239619362699123633967595520 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337526957153710230062337121647206944239619362699123633967595520 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337526957153710230062337121647206944239619362699123633967595520 : Nat).testBit i.val → i.val=40 ∨ i.val=44 ∨ i.val=113 ∨ i.val=157 ∨ i.val=169 ∨ i.val=183 ∨ i.val=186 ∨ i.val=193 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
