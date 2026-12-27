import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 2348965891)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 20342374440963)))))) (.fork (.fork (.fork (.fork (leaf 37935634227203) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))) (.fork (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 1105927) (leaf 39033266823171))) (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 109410601984131) (leaf 109411004637315)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 40133852274697))) (.fork (.fork (leaf 92918464454789) (leaf 92919001325701)) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657))))) (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 7379382255801213173892) (leaf 1138699))) (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (.fork (leaf 41234571812867) (leaf 111609893707907)))))) (.fork (.fork (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085))) (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493))))) (.fork (.fork (.fork (leaf 95118293049477) (leaf 112710479093893)) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 1171471)))) (.fork (.fork (leaf 25840603766799) (leaf 81605370723245044522893318)) (.fork (leaf 96217938927759) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7600842271574514024582) (leaf 1187857)) (.fork (leaf 82209907356971112272592904) (leaf 82209907429036952849072140))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 79724190736521)) (.fork (leaf 97316511015049) (.fork (leaf 114908697059465) (leaf 6493974569610265067656))))) (.fork (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 12645793161219) (.fork (leaf 14844816416771) (leaf 83023128322179)))))) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 116008477155459)) (.fork (leaf 85222285795459) (leaf 116008611373187))) (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (.fork (leaf 29138736029715) (leaf 46732801122323))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 46732801155093) (leaf 46732801187861))) (.fork (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)) (.fork (leaf 86321931657363) (.fork (leaf 99516071190675) (leaf 117108257235091)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516339626131) (leaf 117108525670547)) (.fork (leaf 117110136283283) (leaf 86321931657349))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 99516339626117))))) (.fork (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 117110136283269) (leaf 7822230218758660702340))) (.fork (.fork (leaf 1237015) (leaf 47830836387863)) (.fork (leaf 84023517546404981246148614) (.fork (leaf 87421443301523) (leaf 100615582834835)))))) (.fork (.fork (.fork (.fork (leaf 118207768879251) (leaf 100615985504407)) (.fork (leaf 118208171548823) (leaf 118209782161559))) (.fork (.fork (leaf 100615985488019) (leaf 118208171532435)) (.fork (leaf 118209782145171) (.fork (leaf 118209782210711) (leaf 7895918115861830975622))))) (.fork (.fork (.fork (leaf 1253401) (leaf 48930482233365)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 84122774184073) (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (.fork (leaf 32437673631771) (leaf 32437673615379)) (.fork (leaf 50031738740763) (.fork (leaf 85232590831888008332066826) (leaf 85232590957988797898440714))))) (.fork (.fork (.fork (leaf 87421711769747) (leaf 102815008792731)) (.fork (leaf 120407194837147) (leaf 102814874558611))) (.fork (.fork (leaf 120407060603027) (leaf 120409073885339)) (.fork (leaf 102815008776339) (.fork (leaf 120407194820755) (leaf 120409073901723)))))) (.fork (.fork (.fork (.fork (leaf 120409073868947) (leaf 8043618172539877081226)) (.fork (leaf 1286173) (leaf 51129237069845))) (.fork (.fork (leaf 88521223397525) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230797) (leaf 103914654638229))))) (.fork (.fork (.fork (leaf 103914386137229) (leaf 121506572181645)) (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428))) (.fork (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)) (.fork (leaf 8117414155484147122316) (.fork (leaf 8117414157133615890572) (leaf 1302559)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52229017165851) (leaf 86440483642843358226989070)) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)) (.fork (leaf 88521357582479) (.fork (leaf 122606352326799) (leaf 87421577519247))))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (leaf 122606218043535))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104918) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)))))) (.fork (.fork (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 35736342749213) (leaf 18144022437905))) (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 53330676293663) (.fork (leaf 35736342732825) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 87046200935750735069642768)) (.fork (leaf 88521357631641) (.fork (leaf 88521357631633) (leaf 123705863954589)))) (.fork (.fork (leaf 88521357598865) (leaf 123705863954585)) (.fork (leaf 123705863954577) (.fork (leaf 88521223381137) (leaf 123705863938201)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123705863938193) (leaf 123705863905425)) (.fork (leaf 1335331) (leaf 21442960056323))) (.fork (.fork (leaf 23641983311875) (leaf 54428308889603)) (.fork (leaf 91820295217283) (.fork (leaf 94019452690563) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 55528894275619) (leaf 55528894275589))) (.fork (.fork (leaf 88255274378863047984037892) (leaf 95119098552483)) (.fork (leaf 99517145063587) (.fork (leaf 125905424130211) (leaf 99517413499043)))))) (.fork (.fork (.fork (.fork (leaf 125905692565667) (leaf 125906229436579)) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (leaf 8412526040113556504708))) (.fork (.fork (leaf 1368103) (leaf 88859811120682653817520134)) (.fork (leaf 96218610196643) (.fork (leaf 100616656707747) (leaf 127004935774371)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 100617059377319) (leaf 127005875314855)) (.fork (leaf 100617059360931) (leaf 127005338427555))) (.fork (.fork (leaf 127005875364007) (leaf 97318121824421)) (.fork (leaf 101716168335525) (.fork (leaf 92919941079177) (leaf 97318121824393))))) (.fork (.fork (.fork (leaf 101716168335497) (leaf 128105521160359)) (.fork (leaf 101716705222821) (leaf 101716168319113))) (.fork (.fork (leaf 128104447385737) (leaf 128104984289417)) (.fork (leaf 128105521160329) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)))))) (.fork (.fork (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016))) (.fork (.fork (leaf 1400875) (leaf 32438747488291)) (.fork (leaf 58827831894059) (.fork (leaf 90068884478223274941366282) (leaf 90068884532266470469812234))))) (.fork (.fork (.fork (leaf 96218878664867) (leaf 102816082665643)) (.fork (leaf 129204361732267) (.fork (leaf 102815948431523) (leaf 129204227498147)))) (.fork (.fork (leaf 129205167038635) (leaf 102816082649251)) (.fork (leaf 129205167055019) (.fork (leaf 8633859947400709554314) (leaf 8633913991695749628042)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130304007577771) (leaf 103915460059301)) (.fork (leaf 95119232770189) (leaf 130303739125925))) (.fork (.fork (leaf 130304812884139) (leaf 130303739125901)) (.fork (leaf 97318390243469) (.fork (leaf 130304812916909) (leaf 103915460010125))))) (.fork (.fork (.fork (leaf 130303739076749) (leaf 130304812884109)) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564))) (.fork (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (.fork (leaf 8707709976289488437388) (leaf 1433647)))))) (.fork (.fork (.fork (.fork (leaf 61026184060971) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (.fork (leaf 91277957943849737030778894) (leaf 131403384971431)) (.fork (leaf 105015105904783) (.fork (leaf 131403384971407) (leaf 131403384938639))))) (.fork (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726))) (.fork (.fork (leaf 8781505959783715618958) (leaf 1450033)) (.fork (leaf 35737416622097) (.fork (leaf 91882494582086001678942224) (leaf 97318524526761)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 97318524493969) (leaf 132503030849705))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132503030833297) (.fork (leaf 132503030800529) (leaf 1466419))))) (.fork (.fork (.fork (leaf 63225878454323) (leaf 63225475784739)) (.fork (leaf 63225475784723) (leaf 63225878437907))) (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 133602810945699) (.fork (leaf 133602810945683) (leaf 133603213631667)))))) (.fork (.fork (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 133603213598883) (leaf 133603213598867))) (.fork (.fork (leaf 1482805) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 101716973740181)) (.fork (leaf 6936804533563976614036) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)))) (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (.fork (leaf 1499191) (leaf 105015777091763)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105015777091751) (leaf 105015777091735)) (.fork (leaf 101717107859607) (leaf 135802102669463))) (.fork (.fork (leaf 135802505322663) (leaf 135801968320663)) (.fork (leaf 7010591510958326464662) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))))) (.fork (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (leaf 101717107974313))) (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 101717107875993) (.fork (leaf 136901614297257) (leaf 101716973658265)))))) (.fork (.fork (.fork (.fork (leaf 136901614280873) (leaf 136901614182553)) (.fork (leaf 1531963) (leaf 94902964506261946789871642))) (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554))))) (.fork (.fork (.fork (leaf 103916399583387) (leaf 105015911276699)) (.fork (leaf 105015911211163) (leaf 102816351084699))) (.fork (.fork (leaf 138001260044443) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 1548349) (leaf 35738222026805))) (.fork (.fork (leaf 68723839311931) (leaf 33539064504349)) (.fork (leaf 68723570860085) (.fork (leaf 68723839311925) (leaf 68723839311901))))) (.fork (.fork (.fork (leaf 68723570810909) (leaf 103916399665325)) (.fork (leaf 103916399665309) (leaf 139100906021045))) (.fork (.fork (leaf 103916399599773) (leaf 139100906021037)) (.fork (leaf 139100906021021) (.fork (leaf 103915996946589) (leaf 139100905971885)))))) (.fork (.fork (.fork (.fork (leaf 139100905971869) (leaf 139100905906333)) (.fork (leaf 9298023808194401697964) (leaf 1564735))) (.fork (.fork (leaf 35738356244527) (leaf 35738356244511)) (.fork (leaf 69823350956091) (.fork (leaf 35738356146207) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 69823216705583)) (.fork (leaf 69823216705567) (.fork (leaf 69823216607263) (leaf 105015911309487)))) (.fork (.fork (leaf 105015911309471) (leaf 140200551866551)) (.fork (leaf 105015911243935) (.fork (leaf 140200551866543) (leaf 140200551866527)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 140200551768223))) (.fork (.fork (leaf 9371810785588751483038) (leaf 35738356162593)) (.fork (leaf 96716463925156082222497824) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696))))) (.fork (.fork (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)) (.fork (leaf 96718788228420168508112928) (leaf 1613893))) (.fork (.fork (leaf 55531042086981) (leaf 117111747322053)) (.fork (leaf 125908377215173) (.fork (leaf 125907571875973) (leaf 125908377247941)))))) (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 8412670172896167502018))) (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 8412670170696942895236) (.fork (leaf 8412670172895966150788) (leaf 70))))) (.fork (.fork (.fork (leaf 198) (leaf 4899528711)) (.fork (leaf 6912925767) (leaf 5839052807))) (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (.fork (leaf 14430052551) (leaf 15503794375)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13490512007) (leaf 14430101703)) (.fork (leaf 15503843527) (leaf 15503909063))) (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (.fork (leaf 1646665) (leaf 57730333745223))))) (.fork (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 110514274869385))) (.fork (.fork (leaf 128107132035271) (leaf 114912455614601)) (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 128106595147913)))))) (.fork (.fork (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (leaf 5167996939))) (.fork (.fork (leaf 7181393995) (leaf 6107521035)) (.fork (leaf 7181262859) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411))))) (.fork (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (.fork (leaf 15772278987) (leaf 15772377291)))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (.fork (leaf 51132458688581) (leaf 59928551710789)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 59929625469003) (leaf 114912724082885)) (.fork (leaf 121510062301387) (leaf 130306155323595))) (.fork (.fork (leaf 114912724082829) (leaf 121509793849541)) (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 130306960629963))))) (.fork (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 8707854109071898083468) (leaf 1695823))) (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 114912858300615)))))) (.fork (.fork (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 1712209))) (.fork (.fork (leaf 101553901350691461298487368) (leaf 132505178579145)) (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132506252353737))))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 132506252353681)) (.fork (leaf 8855378520966094717072) (leaf 63227757764691))) (.fork (.fork (leaf 63228026200147) (leaf 102157552558725185994768402)) (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 133604958691475)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 133605361344659) (leaf 48933972369429))) (.fork (.fork (leaf 51133264076821) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))))) (.fork (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))) (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (.fork (leaf 52232775721031) (leaf 103367511432038939215151126)))))) (.fork (.fork (.fork (.fork (leaf 119311441649815) (leaf 122609976533143)) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 66526426882133) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 66526963769369))))) (.fork (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 123709622509781) (.fork (leaf 136903762043093) (leaf 119311441764505)))) (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136904298930389)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 9150562459341049888920))))) (.fork (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 51133398212635) (leaf 52232909840411))) (.fork (.fork (leaf 121510733373595) (leaf 122610245066955)) (.fork (leaf 120410684874907) (.fork (leaf 138003407790235) (leaf 9224371956933029675162)))))) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 68725718605909)) (.fork (leaf 68725718605853) (leaf 68725718556749))) (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 105180088500219139439820828) (.fork (leaf 123709890978005) (leaf 139103322218715))))) (.fork (.fork (.fork (leaf 123709890977949) (leaf 121510733455517)) (.fork (leaf 139103053766813) (leaf 123709890928845))) (.fork (.fork (leaf 123709890928797) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 121510330736797) (leaf 139103053717661)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139103053652125) (leaf 1826911)) (.fork (leaf 69825498701855) (leaf 69825364451359))) (.fork (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)) (.fork (leaf 123710025195735) (.fork (leaf 140202833862875) (leaf 123710025195679))))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (leaf 122610245099679))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690018337)))))) (.fork (.fork (.fork (.fork (leaf 141302345490649) (leaf 123710025179297)) (.fork (leaf 141302345490641) (leaf 141302345490593))) (.fork (.fork (leaf 141302345474265) (leaf 141302345441489)) (.fork (leaf 141302345441441) (.fork (leaf 141302345375905) (leaf 8302034753247350751392))))) (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (.fork (leaf 133606166782115) (leaf 133606435217571)))) (.fork (.fork (leaf 8634112179769926238370) (leaf 1876069)) (.fork (leaf 57731139264549) (.fork (leaf 59930430971973) (leaf 59930430971941)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 57731139018789) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076771388835266596) (leaf 9003074085041039229124))) (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))))) (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616135)) (.fork (leaf 128108608643271) (leaf 131407277777095))) (.fork (.fork (leaf 135805324288199) (leaf 128108608413863)) (.fork (leaf 131407143526599) (.fork (leaf 135805726941383) (leaf 131407143297191)))))) (.fork (.fork (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 66527500755045) (leaf 66527500738633))) (.fork (.fork (leaf 108807456308923179341512744) (leaf 132506789404901)) (.fork (leaf 128108608659625) (.fork (leaf 132506789404841) (leaf 136904835915945))))) (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 9150666052579048063176) (leaf 61030211084363)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 59930564976683) (leaf 61030076604459)) (.fork (leaf 131407546245323) (leaf 130307900137643))) (.fork (.fork (leaf 131407411765419) (leaf 138004481532075)) (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 68726792478821))))) (.fork (.fork (.fork (leaf 68726792429645) (leaf 110016382146554406048989228)) (.fork (leaf 132507057873125) (leaf 132507057873069))) (.fork (.fork (leaf 139104127639781) (leaf 130307900350637)) (.fork (leaf 139104127639725) (.fork (leaf 132507057823949) (leaf 132507057823917)))))) (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590605) (leaf 139104127590573))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 9298240007368016167116) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140))))) (.fork (.fork (.fork (leaf 1957999) (leaf 69826438324271)) (.fork (leaf 69826438291503) (.fork (leaf 110620845065368920025317422) (leaf 132507192090855)))) (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 140203773452463)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)) (.fork (leaf 9372026984762365821102) (leaf 9372026984762097385646))) (.fork (.fork (leaf 9372022478413690945710) (leaf 141303419363565)) (.fork (leaf 141303419363561) (.fork (leaf 141303419363537) (leaf 141303419363505))))) (.fork (.fork (.fork (leaf 141303419347177) (leaf 141303419347153)) (.fork (leaf 8892402629997261095088) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (.fork (leaf 7852679251) (leaf 7852679219)))))) (.fork (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332403))) (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 916112505662633731795905560626) (.fork (leaf 16577896691) (leaf 16846332147))))) (.fork (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 16309182643))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 66528306159701))))) (.fork (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 68727329415221))) (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104933028083) (.fork (leaf 136905641320677) (leaf 136905641320661)))))) (.fork (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (.fork (leaf 2023543) (leaf 69827109511283))))) (.fork (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 69826975260759) (.fork (leaf 136905775538359) (leaf 140204310421735)))) (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 2039929)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 141303956185305) (leaf 141303956185273)) (.fork (leaf 141303956054201) (.fork (leaf 9187586568371679461560) (leaf 2056315))))) (.fork (.fork (.fork (leaf 69827377979507) (leaf 68727732068411)) (.fork (leaf 69827243696187) (leaf 67627683504187))) (.fork (.fork (leaf 67627683373115) (leaf 139105067229419)) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 140204578857195)))))) (.fork (.fork (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (leaf 138005018534075))) (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224719085)) (.fork (leaf 141304224522429) (leaf 9335178535360133824700))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358953199)) (.fork (leaf 141304358887647) (leaf 9408965512754617893054))) (.fork (.fork (leaf 2105473) (leaf 70927023841401)) (.fork (leaf 70927023841345) (.fork (leaf 70927023808609) (leaf 70927023808577))))) (.fork (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 141304359002337) (leaf 141304358969585))) (.fork (.fork (leaf 141304358969569) (leaf 141304358904033)) (.fork (leaf 141304224751857) (.fork (leaf 141304224751841) (leaf 141304224686305)))))) (.fork (.fork (.fork (.fork (leaf 141303956250849) (leaf 9482770506747171700928)) (.fork (leaf 3162371) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (.fork (leaf 3260675) (leaf 3285391))))) (.fork (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3482023)))) (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3383707) (.fork (leaf 3326223) (leaf 3457297)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3178773) (leaf 3195157)) (.fork (leaf 3277077) (leaf 3211543))) (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3522841) (.fork (leaf 3244315) (leaf 3277083))))) (.fork (.fork (.fork (leaf 3326235) (leaf 3359007)) (.fork (leaf 3178785) (leaf 3178789))) (.fork (.fork (leaf 3211559) (leaf 3309863)) (.fork (leaf 3326247) (.fork (leaf 3244331) (leaf 3326251)))))) (.fork (.fork (.fork (.fork (leaf 3359023) (leaf 3408175)) (.fork (leaf 3457327) (leaf 3522863))) (.fork (.fork (leaf 3211569) (leaf 3309873)) (.fork (leaf 3326257) (.fork (leaf 3375413) (leaf 3391797))))) (.fork (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (leaf 3522869))) (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (.fork (leaf 3522875) (leaf 3350935)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (leaf 3473729))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975))))) (.fork (.fork (.fork (leaf 3260743) (leaf 3293511)) (.fork (leaf 3342663) (leaf 3162443))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (.fork (leaf 3293515) (leaf 3342667)))))) (.fork (.fork (.fork (.fork (leaf 3244369) (leaf 3195219)) (.fork (leaf 3391829) (leaf 3424597))) (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3490135) (.fork (leaf 3178841) (leaf 3211609))))) (.fork (.fork (.fork (leaf 3227993) (leaf 3178845)) (.fork (leaf 3195229) (.fork (leaf 3277149) (leaf 3211615)))) (.fork (.fork (leaf 3244383) (leaf 3277151)) (.fork (leaf 3293535) (.fork (leaf 3318163) (leaf 3514795)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3178857) (leaf 3228009))) (.fork (.fork (leaf 3309929) (leaf 3178861)) (.fork (leaf 3195245) (.fork (leaf 3244397) (leaf 3309933))))) (.fork (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3285391) (leaf 3309935))) (.fork (.fork (leaf 3482023) (leaf 3391859)) (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249)))))) (.fork (.fork (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3506553))) (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869))))) (.fork (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (.fork (leaf 3473791) (leaf 3539327)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 90119) (leaf 1138695))) (.fork (.fork (leaf 1105931) (leaf 1138823)) (.fork (leaf 9663807495) (.fork (leaf 9664782352) (leaf 10200743943))))) (.fork (.fork (.fork (leaf 10201653272) (leaf 10603446279)) (.fork (leaf 10604306462) (leaf 11543085063))) (.fork (.fork (leaf 11543830572) (leaf 11677319175)) (.fork (leaf 11678048302) (.fork (leaf 12080021511) (leaf 12080701492)))))) (.fork (.fork (.fork (.fork (leaf 12482723847) (leaf 12483354682)) (.fork (leaf 12885426183) (leaf 12886007872))) (.fork (.fork (leaf 647175) (leaf 1695751)) (.fork (leaf 1105999) (.fork (leaf 1695879) (leaf 14227767303))))) (.fork (.fork (.fork (leaf 14228185172) (leaf 15301640199)) (.fork (leaf 16107044871) (.fork (leaf 16107233392) (leaf 16643981319)))) (.fork (.fork (leaf 16644104312) (leaf 16912449543)) (.fork (leaf 16912539772) (.fork (leaf 17046683655) (leaf 17046757502)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (.fork (leaf 10603446283) (leaf 10604339230)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (leaf 12482723851))) (.fork (.fork (leaf 12483387450) (leaf 12885426187)) (.fork (leaf 12886040640) (.fork (leaf 647179) (leaf 1695755)))))) (.fork (.fork (.fork (.fork (leaf 1695883) (leaf 14227767307)) (.fork (leaf 14228217940) (leaf 15301640203))) (.fork (.fork (leaf 15301959780) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 16643981323) (leaf 16644137080))))) (.fork (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 17046683659) (leaf 17046790270))) (.fork (.fork (leaf 83572547584016) (leaf 86871082516496)) (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102264245534736) (leaf 105562780467216)) (.fork (leaf 9664323600) (leaf 13892714512))) (.fork (.fork (leaf 116557896908816) (leaf 125353990062096)) (.fork (leaf 131951059927056) (.fork (leaf 136349106503696) (leaf 138548129792016))))) (.fork (.fork (.fork (leaf 139647641436176) (leaf 86871619387416)) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (.fork (leaf 98966247473176) (leaf 102264782405656)) (.fork (leaf 105563317338136) (.fork (leaf 10201194520) (leaf 13892780056)))))) (.fork (.fork (.fork (.fork (leaf 116558433779736) (leaf 125354526933016)) (.fork (leaf 131951596797976) (leaf 136349643374616))) (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 94568603549726) (.fork (leaf 95668115193886) (leaf 98966650126366))))) (.fork (.fork (.fork (leaf 102265185058846) (leaf 105563719991326)) (.fork (leaf 10603847710) (.fork (leaf 13892829214) (leaf 116558836432926)))) (.fork (.fork (leaf 125354929586206) (leaf 131951999451166)) (.fork (leaf 136350046027806) (.fork (leaf 138549069316126) (leaf 139648580960286)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95669054717996) (leaf 98967589650476)) (.fork (leaf 102266124582956) (leaf 105564659515436))) (.fork (.fork (leaf 11543371820) (leaf 13892943916)) (.fork (leaf 116559775957036) (.fork (leaf 125355869110316) (leaf 131952938975276))))) (.fork (.fork (.fork (leaf 136350985551916) (leaf 138550008840236)) (.fork (leaf 139649520484396) (leaf 98967723868206))) (.fork (.fork (leaf 102266258800686) (leaf 105564793733166)) (.fork (leaf 11677589550) (.fork (leaf 13892960302) (leaf 116559910174766)))))) (.fork (.fork (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 138550143057966) (leaf 139649654702126))) (.fork (.fork (leaf 102266661453876) (leaf 105565196386356)) (.fork (leaf 12080242740) (.fork (leaf 13893009460) (leaf 116560312827956))))) (.fork (.fork (.fork (leaf 125356405981236) (leaf 131953475846196)) (.fork (leaf 136351522422836) (leaf 138550545711156))) (.fork (.fork (leaf 139650057355316) (leaf 105565599039546)) (.fork (leaf 12482895930) (.fork (leaf 13893058618) (leaf 116560715481146)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125356808634426) (leaf 131953878499386)) (.fork (leaf 136351925076026) (leaf 138550948364346))) (.fork (.fork (leaf 139650460008506) (leaf 12885549120)) (.fork (leaf 13893107776) (.fork (leaf 116561118134336) (leaf 125357211287616))))) (.fork (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (leaf 139650862661696))) (.fork (.fork (leaf 14227767375) (leaf 16107044943)) (.fork (leaf 16107823216) (.fork (leaf 16643981391) (leaf 16644694136)))))) (.fork (.fork (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 17046683727) (leaf 17047347326))) (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.upC 0 0 [8, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [7, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 19, 35] (by decide)),⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 21] (by decide)),⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [1, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 21, 37] (by decide)),⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩⟩,⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 5, 3] (by decide))⟩,⟨(m.upC 7 1 [6, 3, 23] (by decide)),⟨(m.upC 7 1 [6, 3, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 0 [9, 10, 0] (by decide)),⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩⟩,⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 26, 42] (by decide)),⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [9, 15, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 3] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 8, 44] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩,⟨(m.sepC 13 (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 15, 9] (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩,⟨(m.upC 13 1 [12, 9, 29] (by decide)),⟨(m.upC 13 1 [12, 5, 45] (by decide)),(m.upC 13 1 [15, 9, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [9, 5, 29] (by decide)),(m.upC 13 1 [9, 5, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 10] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 6] (by decide)),⟨(m.upC 14 1 [15, 6, 46] (by decide)),(m.upC 14 1 [12, 10, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 30] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 31, 47] (by decide)),⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 11] (by decide)),⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [17, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩,⟨⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 27] (by decide)),⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 23, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 27, 3] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 23, 27] (by decide)),(m.upC 19 1 [17, 27, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [17, 3, 51] (by decide)),(m.upC 19 1 [23, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [27, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 5] (by decide)),⟨(m.upC 21 1 [23, 29, 53] (by decide)),(m.upC 21 1 [17, 29, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.upC 21 1 [29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 30, 6] (by decide)),⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 31, 7] (by decide)),⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 7, 55] (by decide)),⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [24, 27, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),⟨(m.sepC 26 (by decide)),(m.upC 26 1 [27, 24, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 26 1 [27, 30, 18] (by decide)),(m.upC 26 1 [27, 30, 10] (by decide))⟩,⟨(m.upC 26 1 [27, 18, 10] (by decide)),(m.upC 26 1 [27, 10, 58] (by decide))⟩⟩,⟨⟨(m.upC 26 1 [30, 18, 58] (by decide)),(m.upC 26 1 [18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 11] (by decide)),⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [30, 24, 12] (by decide))⟩,⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 25] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 61] (by decide)),⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 13] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 21, 13] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 13, 61] (by decide)),⟨(m.upC 29 1 [25, 21, 13] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 1 [25, 13, 61] (by decide)),(m.upC 29 1 [21, 13, 61] (by decide))⟩,⟨(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 62] (by decide)),⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.upC 31 0 [30, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [42, 50] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 0 [44, 52] (by decide)),(m.upC 36 0 [44, 4] (by decide))⟩,⟨(m.upC 36 0 [52, 4] (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩,⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.upC 41 0 [40, 43, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 61, 13] (by decide)),⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 42] (by decide)),⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 1 [46, 43, 63] (by decide)),(m.upC 47 1 [46, 43, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 39, 63] (by decide)),(m.upC 47 1 [46, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [45, 43, 63] (by decide)),(m.upC 47 1 [43, 39, 63] (by decide))⟩,⟨(m.upC 47 1 [43, 63, 15] (by decide)),⟨(m.upC 47 1 [39, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩⟩,⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.upC 49 0 [48, 51, 17] (by decide)),⟨(m.upC 49 0 [51, 53, 33] (by decide)),(m.upC 49 0 [51, 53, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 49 0 [51, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩,⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩,⟨(m.upC 55 1 [54, 51, 63] (by decide)),⟨(m.upC 55 1 [54, 63, 39] (by decide)),(m.upC 55 1 [54, 63, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.upC 55 1 [53, 63, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩,⟨(m.upC 59 1 [63, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [63, 57, 53] (by decide))⟩,⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 58, 54] (by decide))⟩,⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 31] (by decide)),⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 47] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 59, 47] (by decide)),(m.upC 63 1 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 55] (by decide)),⟨(m.upC 63 1 [61, 59, 47] (by decide)),(m.upC 63 1 [61, 55, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 1 [59, 55, 47] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 9 0 (by decide)),(m.bitC 9 1 (by decide))⟩,⟨(m.bitC 9 3 (by decide)),(m.bitC 10 1 (by decide))⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 15 0 (by decide)),(m.bitC 17 0 (by decide))⟩⟩,⟨⟨(m.bitC 18 1 (by decide)),(m.bitC 18 4 (by decide))⟩,⟨(m.bitC 18 5 (by decide)),⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 22 5 (by decide))⟩⟩,⟨⟨(m.bitC 23 1 (by decide)),(m.bitC 23 4 (by decide))⟩,⟨(m.bitC 23 5 (by decide)),⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩,⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 39 2 (by decide)),(m.bitC 40 1 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩,⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩,⟨(m.bitC 42 4 (by decide)),⟨(m.bitC 43 0 (by decide)),(m.bitC 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 43 2 (by decide)),(m.bitC 45 0 (by decide))⟩,⟨(m.bitC 45 1 (by decide)),⟨(m.bitC 45 3 (by decide)),(m.bitC 46 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩,⟨(m.bitC 46 4 (by decide)),⟨(m.conC 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 51 0 (by decide)),(m.bitC 51 2 (by decide))⟩⟩,⟨⟨(m.bitC 51 4 (by decide)),(m.bitC 53 0 (by decide))⟩,⟨(m.bitC 53 1 (by decide)),⟨(m.bitC 53 2 (by decide)),(m.bitC 53 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 54 4 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.bitC 56 1 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),⟨(m.bitC 62 3 (by decide)),(m.bitC 62 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 0 7 0 (by decide)),⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩,⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 0 21 0 (by decide)),⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩,⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩,⟨(m.pairC 4 1 31 0 (by decide)),⟨(m.pairC 4 0 38 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 21 0 (by decide)),⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩,⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩,⟨(m.pairC 11 0 31 0 (by decide)),⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 14 0 21 0 (by decide)),⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 25 0 (by decide))⟩,⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩,⟨(m.pairC 21 0 41 0 (by decide)),⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩,⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 31 0 (by decide))⟩,⟨(m.pairC 25 0 38 0 (by decide)),⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩,⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 28 0 31 0 (by decide))⟩,⟨(m.pairC 28 0 38 0 (by decide)),⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩,⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩,⟨(m.pairC 31 0 38 1 (by decide)),⟨(m.pairC 31 0 41 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 55 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩,⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 1 55 0 (by decide)),⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,9395867651,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,81369497767950,151742536912911,327691245096976,362875617185809,433244361363474,327692318838803,362876690927636,433245435105301,362878838411286,433247582588951,433251877556248,50583172648987,59379265671196,332092513292317,340888606314526,464033908625439,340889143185440,464034445496353,464035519238178,85771840229411,94567933251620,217713235562533,367281180872742,376077810765863,499224186818600,19596021801,27651706922,23354118187,27649085484,55572729902,57720213551,62015180848,53959954481,57720410162,62015377459,62015639604,57718050869,62013018166,230921334984760,459649822396473,477242008440890,512426380529723,442056560644156,512428528144445,459649820430398,512430675628095,477242006474816,512426378563649,20669894722,28725579843,24427991108,28722958405,398961164933269543421546567,55572861000,58794086473,63089053770,55033827403,63089119308,63089512525,63086891086,34536232497912903700560,204529834561617,239714206650450,239718501879891,459650896138324,486040249208917,521224621297750,459650894303319,486039175204952,521223547293785,450852653797466,521227842523227,486039173369948,521223545458781,21745864799,25503961185,29798928483,21206896741,56109797479,59867893865,64162861163,55570829421,408630210234900743977504878,208931102888047,477245765030000,490439904563313,208932176760946,204533591281779,208931637792884,486042931925109,490440980271222,481642737930359,552013629591672,34536448719079703908473,244119770468474,512434434576507,525629111111804,543221297156221,512434432610430,525628574109823,543222907768960,525628572143745,244120844341378,239722258862211,244120305373316,525630184984709,521231599505542,525629646016647,552017925083272,31947657353,33021399178,31409672331,31408623756,33021464717,31946543246,31945494671,33019236496,26576785553,22281818258,3664450022650534889795930886291,66311590036,67385331861,65774129302,65773605015,65772556440,67385397401,66311000218,66310475931,66309427356,67384742045,67384217758,67383169183,60941766816,60940718241,56645750946,302267762492004626020765859,274910391472292,266113224183973,266113223659686,266113222611111,274909317206184,274909316681897,274909315633322,257312834621611,257308539654316,556419732115629,547622564827310,547622564303023,547622563254448,556418657849521,556418657325234,556418656276659,538822176313524,538822175264949,538817880297654,279308438048951,266113761120440,266113760596153,279307900129466,547623100190907,560817240772797,560817239724222,543220758712511,543216463745216,279309511921857,274910926442690,279308972953795,270508584964292,270504289996997,556420268658886,556420268134599,556420267086024,560818315169993,560818314645706,560818313597131,552017925607628,552013630640333,218839483159155665702949072,30507002302834934255472677865918675,379611858025047785011482837,2317670402008590994683928187096,35421892403824187412699,2416744296976998188237481873629,295012731564574974149791967,2416686261896018120986900336864,2525699939344351588941450088674,2476109802223759511185823535333,27451673835331179581672,295005647204103767823323371,3367337155829698736959615799532,25962752021863695240977312612389101,311907879299243541086212335,23909610725211147210992,2416152818,4026765556,6174249205,10469216502,36780085496,38390698234,40538181884,44833149182,3490025728,4026896642,7248122116,11543089414,37853958408,38390829322,41612054796,45907022094,129756600832271,116561923903760,116561923379473,129756062912786,402469848453395,411265941475604,398071264547093,398071264022806,411266478346519,402469311058200,402469310533913,411265404080410,411265403556123,33650680691584670011676,31289353326164871090461,33650536567599693697310,33650680682787769553183,33650680691583862575392,394124871286943072905269537,33945864629959086248226,191337842970915,200133935993124,472847183614245,481643276636454,468448598135079,481643813507368,472846644646185,481642737668394,508035851194667,516831944216876,503637265715501,508035312226606,516831405248815,2525699939344351588937154498864,2525699939344351588937154597169,101210296627,2476167837747515523381427867956,110874169653,86178107702,37635807919851809476920,379619974628471217820340538,257527913381994995692802364,3109892780192054758674024436029,111947714878,86177911104,110337102145,111947911490,110876397891,3050432971794649084212494340420,25475964284228668315065503156441418,473913975381508598435877195,2476177510334555939557612818764,494455678061052546466845006,2525699944067294602927847412048,2297839181240535331792960917842,295012731600610359648588123,4100197654363700845708936089948,2060145022143449308805405741405,117296390357397353511685126152612004619517305622878,2476152119350389026202514690399,2139382855178826834701491671392,113021456737,116243075426,24989077512599129068293972283920739,2060145021258005580073207730532,291385511383846930658562408,295010370147117758516138346,85080409585223917500413821525277938027,278084965896596592349352301,3060342529211794655077981491566,85080896343200216257398988732896514418,110339330419,102823137652,2416750342639168027681126224246,113023684984,102284235129,2436495720376259463441191375227,297423793991242605182685564,28042366043830084112766,229723062631056051436032383,30550979072081988686212,102284431749,3773395991840173693419877044614,696981374102783336584288512231770890441095,30551231273664879989130,232141651959884456358908299,2466273990020326973536880857485,110337495438,696979375635865440794415236090395668844944,66464969889521584183671066191439466900,478750269027835068952154517,484784271504135513069195672,272040926355635695628194201,696981373615926277934134157719443315626395,232141651671449567822746012,272040926715923665818489245,295004909280271238586569120,301050571450086497807700385,308304126367774272855937442,2525627403204806843238224007587,2198811231504886504404969623972,113022505381,27747218134252147839399,3783299521305122794240196153768,308303240906006947791933867,470287788290532664729211309,105505984942,470277161668759962972721583,67797605706495997883648211980384342451,1881890119114936044387171766711,1121696972879479797573877312588531775771067,27009186215327559356860,3723877189608053071708579172798,70456386216624327301416111297609929151,461828407236833154376339906,3763492480381354750471275680197,10304702164991478401066422056653256,111948763593,301056475002715806500065740,4120019211105230444883934450125,10304702166201142054406405964435921,3050424501049752422387882791378,111950074323,4129922732009881355041239863764,102284038613,3773381483992414502928971338198,1743223907391919235605163545048,37634727005355653272025,301050276302176920407773658,114095002075,112487010780,284125610047548079492993502,3723878399419406515654096589279,10385831768338971542009828030419425,1881880445346907620353327534562,33208120860027728302563,3179184781248341435960600039909,2515715418195150098764623778280,2079960525695456527984223687145,2377066133794935306396789117420,696982703330274003277621201394617241899503,302259054529800367040696816,1733320387077744279796490441202,297430878405763610013012467,3050428136091370625695795515892,2357267556533577324569389634037,2357267557714277038278685790711,2436495720376259463441191571960,302259202175839138057359866,308303240906033336071000571,37634654943360616010237,3733781919733707583244231184895]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 15411457867268751794991151328175264593183792039324575817929239137402760800346233578835888297945130998126855770043663828601231781243779055985223380932082142969805660641392160484728722894659952101053865652987532053179728018264007584748677642451173437278550680071463285625568364863455640048814474627660982686165045026639224986636228553594397276231128371799121484177349974795693685319084854621742549897555327009799410296889148329114427276062930896798050626500873357525680702182245587979189285355797960516496524966946717819578395116614551701671110513605189062298489989770201318540022922900067789606710583384916097509044062478015119227042796382664542542929907483135761804562206639836758390229547591213726955469576545525069556815374351754290847977629210805947876221212340006838692009454590508055816954298048230514872954655018503596983197182693605616235380832044278747239162164103750155542820796277026839970017672388368783262556595230535371744754756808852785797921656024132324329546732944886385057127833466935106194164185551248040156595270789644546895262356052780318504118650820858734843032627034965185951170054822915003376488892003336781254173506913472435231365556865519542885181614730147768815631209416366203361385385427284816432249241724298565408874093382723342972570090656243077509927211332460582307471893214869121988590354110799644933455128127647175067214262308042213974880565711133857806517932563920736069142336403016391255382557013171732931457001554825287604705715708166860669514951578636130347385888295762244471581698403004489723719453309517669638592726199722429822191635161938355158514406549266137794429706483768422891467663337384204088860974921090958577129005430953220514399165577127444403435310073635362409775709907736858035099820359606152087961188072207030839628388492657831828869249166619986338611696975163100622486921199783385625533791036916101617039028489933836422768600742837711494822714954930798856489368619469745825364516734081536247509755475006495355449649860735189827476851297523269288517633048635027291311407630451243230795388691223406576367817763176739929077470459712462158330923891400446508130212583778752598346694427027291355321503762838916991907434089452713821806764262623177395158742990416553381720568868811430528275898575914121107593695983263060305713958595587900357999520240607347399223931083315151343657893399184511312026934686331553744623255477008237331100714697892011645960566473754124433047193776615579214448225921353572933849122909528015539016326580159904956336122633444896482759642145828527009263198657030871024502998062838300996499753173237804288683299333585748302550055852213291715684472085931507429830207053981103499357285343158944664764843364678394679273015743850070416504762807660544832919931394786052562581359296108885201588820032646530268042736211139881629888814822130912179246589099477519070693119825269185956017361850725871417776855864491752730522562730658757605092875299460526284806574693290700751628509758347776516500751532604622729184930920444323702647451099115551777750879571252723138045239782253210729613061089796697231258136109853240252662397547654346659345612581285113234506695110674314816227107139338637266356476615575255579762787507609079118868353434421097609577898876022088679988059828844545163800473105433023024553378025162723104941064833289256806633896468556934618857947734736128449925495484526052632809625139925364716685515745604484145475776590960402718072314159189772643068527432589140693907238081395227995662682988426476402365440771264467662856255990361319170160464749378022993476397975876307013873924571511540318685278280706566983176488616318204602357823281776194216531569768405274686270155136578840006893008307241031187665047930575716471051595304000548419541725131552755360316869146286647555450902772735437182629279965586752900795874189147540944845660154664484072564694797133970326495970002826624998918059262024820184576278750234068935983947809729645470952822504822271629894969721237401975542839735719952295662835310261304633508296420998516558145343708963440772221025080601407019945153203283009928045751378705013535065034969080503739134801609618266631980934823666083175713616071244942620402696310098882744314286047806756770187231846950913217707117184762253860292754773754243739999839001922039584794868981605451896704459575834590874938259632148885032170290269266775448201713074798695465091074)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [295011697718145550341771776,696981374102783336584288512231770889916930,26043228021892487421968038046601737,2495908377567178661045159596555,3763492480381408740881655829006,2476152119350389026202514788879,308312391481982579375968786,301058836456188620449813012,24989077542822864908519858592584224,70456386216624323759461067773664432676,372358007887384040822149674,43204940494870398008804077117526118956,2436495720376259463445487063597,297423351269384840449135151,461828554846790351815905841,59818018515166774244110451217749119541,285332469561573088397005367,30506011840789780536677421982454328,4129908215306549972306515071545,479948568225676996370371131,301058541254246842370396740,3733781910583041524623105069638,70452816175774495827795735522111001163,297423793991242607867564621,101210690130,479958604479581744309408370,70457359891139638563532955323616924277,110873776770,696975387951878086046353748768250269405827,115168023173,116242682513,3773381483992360453135567295122,23204007592447390939370031166296723,3119763659362643182769737044628,308312981777792938081489557,302259497341767518455141014,24502240263406274219370601326875287,455783925748717205942375065,295005647204108173386584730,37635771961429442106012,691534197451419366315262964140858274222751,195868859424670205243167392,3723877189608053071699988222625,101209379490,276871759909884336914338468,3733781919733707576651456385701,287750321236822341767762598,3723878398533908688737902826153,116242879146,3763492480676610742045980365484,115169989293,84567298735,379621450313938518376616624,696981374102783336583550534367036677165745,85080734083956028483959120700346536627,25962752021863695313052498836361908,24989077542822864962569651996103350,301050571432061101766021899,2436488466673677724694029636428,253892933046530587658666959617190630221,102821303183,696982703330828645146361929322973008728979,93912720999244683520295415918656055050840877437889,36749283285420354081734,3783299521305122770042350048199,2080014525801965732134944946546010033034184,37930991895611501450188,3763492480381408725488492254157,51629064367376429621956990004148601878024189382266538524283866,3464767859077510852308406549994158347181198619362821643493929905427455]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 21277727476991148300762920104190727718354110017085330295900069054839961313357630748652604976666150530688644570625538090988373433801930095240964732780582816154115301712522934516644794224770024070587692919451890065905475485988985421590230747332774425765524107849974302680860736351884125445348290371888938785193412442035237039020830618039085213121379409355461431542647782259430119718802689894356752086854962481951919585998234155830486147249586097755387646975074824281930347690146073072259770903274332761217597248516665068878233577731084936998346597374973662841140174124874188654426494784320942199882451230518332565282534579963520640420717232596287637867289123384998740006791436643937672007923421374869546462672774695620893582361063100447937211884871893429376371267383289803789014810504531521536391663889568279607754359262042419905925734293909550347981486466592911291100256814555771247796067673248696069242360376073545726793172819567419753939134715718964843919118563900400865041170750059420906790486189979000083765151254644117770650495631333665241513235054214840656528857011706875966798740661586565265825290066659857740180662887130262562518558341367272344454367840046429478861547700260204782316983869345791433292769383068293175303696683984529360007733225849875682850517985142365042662285089529896788139936518580181735413594847877115636024129120133801436317016345435103456798356056132987482455263917693680016238151589926572093257968627676778299083348713439310819490689419866295939343764162897283946250485241735154675758334806928251485837517535376736587180190639520358587381332686426434521866220897208034014896053082120578836113299019054934105054612689222867244250537886296165977547536573230794380125824523824642138700229371717464460438170287837615828181872870766040609821344252205340172005933646951873303805318632212062961082456124884071724362629174403649444289493073999420741144402204403402823219974372164458128275881728205393910584878652738080846547403283374344736285865571367628557460706805974902500470925406073934455280642871658510019815649461629739387834522926818100798871236695096731123137981539647670010466412473832247289567363855234532665046285702548262868903734518533531198082284547413363878541766800216942850212135032272207389009194716642615013278238095809793584183890622104489332688575870331642576565892121616385431704560371330464251878497482995070315167032938483635869240719498969195937278430375277374971332721370714187744709621046051596268236456966094737011511747944178216965876361413600952459774223983568292772273815807121763740766071728245209626739843988575368232279447678775032288270201154075081137855619549062040256347308056797207251714530106755468470028329572086791592094339899339682480812063957821806306544028005909651983966707034324976845498268950709516516753403282223094069730136576721562155512268521597743974845460254878964721372345596550090362073124033591109785965877203286395254837859194354674715162458087896245402582667898245049635541088090204559586862459775463958206480990228863452528411379403860484472873748101445818146405613191436005307318247504736644621770524584001607988580671097762772568572954865554779817602)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [25962752021863695240977311001515094,67798417171261757632956485501488141452,257527913670278155382723727,2079965361398698948907810526352,3050424501787622185336264856721,114094019731,86176994453,3179136414621700494063458063510,110873253015,86177191064,295005647186089369313842329,302259497341767517918794906,2476107384224474260752938898587,305885979634683029876970653,302259202175810550217938079,241814238730091270764696736,461828554846790343225611425,1822468994867658184605565195426,4169663750920776907672069608613,24583548243775866126092999677252780,372366714822651027402134707,372367305118461386107786420,4288379048182891878979671692470,305885979562621037255627960,388074338762350189234427067,116241765564,19229903306034513293341548658431165,67797605706496000835523644320311874753,2505862675569808703868814103746,305895129976429694563030212,422944090486426177749676333424701661390285858622132941709219599559,34831632655246777521353,3464754698054845873103065190384652554451818149688253826524545811879117,3050424501049698372594478257359,111949288656,2466271563903663596975080740049,285340734711801393967174867,696981374102783355927101626065837685216469,83086648750900355681845256572353123543,2347400303698572666690706478297,252695751842387430690395355,23204334447303388507430738125690080,3733733552221550857218802980065,489630011036498777707058403,84415795448678549124482310457865508069,3723878399124258614864468776168,2377056458551455663814051927276,9317956058027188911068416241286539404453251273538647954676,32470161148251430589686,2228553225847625515833628431608,30992789678531565876407676504610043,454574999821002989960434942,379620269776376397172643071,32470107067659619964161,3763492480381354750475570648322,2436495720376259463439580763396,23909826915584906827014,28337117550869238256904,302267467254038449236808970,37487134778853996598540,3464764571885658801513071317298056027416019579304974440504309480559892,2545476756236518946122540258582,35420667275173707650328,36601258895891119215898,23909718829193849738527,2476109802223759500190170060064,696981373615926245292694270235690526577954,34684040540910610683172,422945697399953499047547967504854290871002207147050633671245960487,23909772878986988361005,32321614270791040505135,3783299521305050712447506158896,696982703574217576106217593362919472272689,680645826567375713745676341840716476749106,25962752021863695313034906650055987,2436488466673677744489534002484,37191554706249824998710,34240472037204135482680,37486702611429177890106,470287197922664710911759676,459410703171527897864082750,25962752021863695313052498836493631,28337549854633500841281,6302367043769875817628722043746865350114555606069469910338,6302382013201020692849483144524528725520132888345726817604,6302340103544105793142737408466242326375964850999709275461,6302382013201020692846157397167856190656453498202546902342,6302382012835422254283374878445457963638681384040338429255,6302340108660476702634904142393934322371941809142466221384,769334107533371240950111637023497099853797511126193481,769324972166845244374947360596151465157488764079445322,6302343099623354465645840832351628958291075682632648234315,6302310171990930117169492281297722420066003730435180729676,422939871072439804864006167300521558025359406839091213324918920525,769328991653219726535636446657993591555724015157253456,6302367043769875817642679668008016490340274619000963863890,32174472690159508329811,34535655966782998517076,34535439789602838222165,31583672463447323907414,29517529023204852634967,36750039967126250624344,36159672105764133967195,36750112020318482077020,31436639013189729228125,308303831273912288226481504,302259202175839138057459041,360275538129065881879254370,340930363327552033328272739,442483380261475680100226404,336094070185619924984599909,355439244482730615270085990,423138205676134613663028583,308303831273901293110203752,308308554216915279507527017,308303831273901288814712170,406215605402765844656952683,295005647186089374683272556,253902021276796855387788653,297422908529495076428682606,308303240906033340366493039,279289906697023172663088496,297423793973223807016080754,1257898213499540007081870234995,1257898213499503969488221246836,1267801729533547841065361479029,30506011840789780194313689543513462,3783298311641415378067088446839,8600633083084024328786146398639480,35049271596843900279592537636476281,493256788495342665231177082,493257378863210619048629627,4248752881947676631531862562173,4129915477421837873158001595775,113023030656,105504216449,105506575746,105507100035,475112864947218479671547269,475123491568991181428036999,475121130313705348586345865,106580186506,106580710795,484794307758040261008233869,484794898125908214825686415,108727866768,489630601404366731524511122,109799380371,109798987156,109799904661,109800101270,769326433668504356007804495912477583601300542437332375,769326433668504356007804495912477583457185354361476504,769326433668504356007804495912477583204983775228728729,769326433668504356007804495912478469081044877514773914,769326433668504356007804495912477582826558258004989339,769326433668504356007804495912477583349098963304584604,769326433668504356007804495912477583385127760323548573,769326433668504356007804495914897206163989673922663838,769326433668504356007804495912477582826558258004858271,769326433668504356007804495912477583241012572247692704,6302322144612387684415934430564548473838252535372534125985,6302322145708826199078117336462096323753299522906819532194,6302382011008143728858001336698371631780461387355090458020,6302322144612387684415934430515016363238540565160141526437,6302322144612387684415934674042595400486845006933017367974,6302322144612387684415934430623969595723950788569302701479,769328626322411886866397778399273436341976255826367912,6302364052076024206722942449819147214094607768864945477033,6302376024697437221479648374405296825885176847858375464362,769326433668504356007804495912477582826575853413340587,769326433668504356007804495916106131983604303097370028,6302322144612387684415934430515016364419132185877553092013,30255578934535570724270,34682797512225863112111,4863988760683451826,93911516579318920935968691245229003324210759996853,93911516579318920530211559237894200382779643270584,93911516579318920935968690034384722325915791922619,37339633152164432025021,4169536812676645655879899420094,3179184781248341367782288168384,295011403236843491831715265,19797969280834683930549271726265795,6302310171990171777491884292780581352591276389081242015172,6302295194155258677718675933552621121096681311146756937160,1733320387077744306186111587787,291385954105665107338073548,295012731618624756815861200,2505892906980809614469024880081,285340734711818994744169938,6302295201463168326787424912402731666332947611683485259220,308303093296032159240263128,302264663006639271734515163,2476148492572930182314990343644,2436534410725430145565474788829,3819512132756706783,2416735833167861145145346495968,28383351372886714398326161042796543634640995008892742163482426814219294180,4576066273292424678,6302322144611763198212838054257408508247597621696351573479,308312981777792936201655784,34240327906621554660842,1350389988104768387311612549246911767123435,30831778316589461103425851427263982,3464738239995405510810762525472310500914026515803266371285502642361839,256319725251937743998359025,6302343101084856102979402206546883622753400503589764732403,286545674791597047582168565,167502525477800362327216208234809529848,422941679686993035565947875444600396521918388545574273309281228282,27156778182317086840316,3464748113023190880583193672148968780231680118513637381199378492298749,478748793378407555699512830,3464741532812840449345654928219551082132824117236401375945697527207423]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 384636089334449788621216283351067601292385561196281217156328958361427223807567371944663337163195599491979810118665558574189204172978199431714184804213476588030655305402992332318796392892784169721747780153182580729094314416062672402880476458416664069536260817158642981259628791035820710972354094553099080157280133318874127126004120822056959386286981493724343992420410974820334034270266420387950351747059176615447514971444573658683013050526031708211668178106741568444897949341027896449371778463679514770551273757628855651859819492674797156808245087881164324605534721873679920064870257005523614805983746387158868773286075462453187600028975509015623899508081518745748679206141797121904298626476854339208661351300686361395195980328423391700259517597396735122432217446700449106659174537228343125290820211479922473149762673400995868938340263111777838649242065553076282225297371256162417270038003947938227015909627620723227803858221875165810007251960341066677896692927565841282127071940260195544068267852086610207173672112027117343933656275185057873544938721775269510562231994997982207364399025588207577674825168106689806321699242786692191762857132168859618206513032896825950673989253419718984095239829482074847980022844170028292802104095866386803927809158070323301771656604027072456943443470673000864334869944565790588720079816586628374539009985626090854048562196341870191276985486054794388037904868326669939935242853867636621739281690122546437918941417263689483477464864120246799721265248174792437170281215472934483268085830656696789196184524668378669248343559479972840551736355731719873893409539197389625923730382265799122670366554610742655040406334281428799280730251048160220189833997828813844375926175590125930732662103457376533857642377594737549882149212057556683504615689715078722299802281819589629361715560857400862374041834269683071165471667845689574607328066583723389269955072650984372185978450119492879822004792684999606600322196735721882655778303281653394929331397706567131001508940335044504297471248561315622028701385257494179719589807430754247445615355342279163770747256688404557664995687000804279589760733087030063355762324009534679196312680689409080668041000682876923258175699161011821616498924504107111638689151847472555936848253808791440661083164610522169640211230906491025262268324760389444705229748683080601184346550434207221943461388502479668261996992866787640338938365222614361088219328648197153505441053488598781877748340670164188665206084291733913057900726541288265705698770389919917376774030979225259391363671401388312339671076185210917388728021892477087434800706068194407465372938971769712595980073659891438711279841983815772160899874885031938725823567705417256473595311745982306469693658218926893382120586579038905750526854992825551553287898881094451732683801258709997235788816662826110241758038520744582028050143182497539678959073440799587344634522637015587416560545594388036197144638681190746799948743278762647212621703788232004561236658729467144284881795217620217628724406852390369920931820299034835493364890421388179542964493594448027137554895654716656202189433946534663824028550408998028132624673301142838225750711030856666223998383193161374214484218240747866433343363888237990896091383375976850819959264708621737617253332769889167129611017335833746328465955892677963793807644551054596021850693593609957625895607672704118664934357545721636600544138282330423648523348903680679261986592156395843956014790327237675553402946330710804289003542303817597293210842499979489952702618401902569472463852451776325454350177793839613144699357467460025660624573115126526140287210393938827346867872325284118130554749561990606781661288646878568270252981429293919892820449082704590258235392656)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [422942081642192437664264517604925669205665796834768574998918862336,2476164203885642158507327034881,2525624985795799388758018594308,2179039251643550627919248627205,769323143817780598978227562510081822542565170084189705,2476109802223759500195002422794,308312391481982578569745931,6302295194155258666829640192102410631885541228971510076940,2337456890013122228009368131087,2436525944407211570107343934992,264782796933714012697237010,308303831273901288814614035,2238410805652363463629657445908,2436488466673677744489534297623,2456291877425353621063954339352,2179001772729533281170834888217,164842121859851768576711426947410302490,411048357058066173695497756,696981374102783355927101626065837685741085,2228558066273847025726294824481,16950613574683404086865992612748328347095569954,696981374021505136901748923785648957855283,277154422952952319775224271699651991095,2387033735443474937917381449278,85080409565402373451361176314947868237,6302382011008143745197536474884449999450509675851226158673,3050424506805154587783772378706,2416730996874286876257057117779,31583672470044662273620,2387020430027524740010880538197,2416730997464582686614689027670,2228558059927122110506181629528,3842681951956134581177951196762,17039762110298981498460749315861600842341095004,2387020430027524740010880669277,28337567983399742740063,6302295194155437132688237148452417773138778002770904880741,769323143817780604295950911358531514560299323572491880,36601637270827585771114,37191933081186291553900,37192005138780329481838,17769470778161000238398614088029808,36306615475246240863858,769327530196183890682077474503437867359628161916999284,2337458098201018016701543388789,3109858921414632362678089487990,304674690433802034132424311,26043881727984345999176293940336253,2832520458062155433599218325122,26043881727981984815934859117729416,22392978635996709780170508754622102,117291216067217618419757989511375169434893341103787,51628623008665410126308892952474122831383827661610845467973292,769326433668428124781840582795093516857914519650178733,422939871759003796040749435731576831647005304188234990322187638446,51629064415277878008335752456869882239879239809919742484289200,380168002392596665094567311982422365111180523290695351,618735427528740226835340080152481718873680600147093658484227577532,6302343101084677675222461784410704834399898734851819706048,2069121502376488532258625379062502541661891,769326068471539103141555054156042412808497811244324549,2436553755900015493231129433798,1822468997229237788991648175816,295011108088942715088803529,2228552016921805903403476981451,14317769954312810935901962701785341818399856363,291384330431876630674151148,769323144799105957810793318123411768541075135733831405,117296390357401341439061396144050761128065162090222,2238416850724183394544560215795,37045314008291889780469,2357267558304572857436169508599,2436495720228595432264582239992,28337495925805704812282,5397357526731373475494443725714463767805499132,6302343101084677658888908172205658588157917498962108356350,2297896001934901052658784933631,295012731672674566862411520,3464741531004912508002461923627852659871718180221416956164846552225543,156867484220252687173805683497641350922,19554580314809042693171859540842253,380830524824510610303358736,2337507670653596706381431478034,295010370201160965587343123,2228552016921805888008971622165,85080409585200949090504828480282990366,2297893588806168727225953851167,307094757591989314265683745,259945322155253498645157666,29694556988227655855195027222861603,604413935096909969432821738572785043838759,302259054529806964110563112,37487080986365644445482,51628941800665908967542412654294790913343268261073617277032236,422939871709999857327852373004205402183978387053910736188145538861,51628402230521340990922137724294860699860870815793034334443312,27452052210267646138162,2387033729982698209565729756979,285340734711792596531975988,93912497991788045916078753355918561682428152649526,27451889966313866499896,34831632655242214119226,2436495720228595419067758450492,277154422952952319775224271699652515646,27009258248725089687360,297428959638095568348845891,286547741313379242513241938,28383378327897269807678817872812701773173277833377945023117711832742500180,696979375635865440794415236090394057906006,2476109802076023400422259464023,628608254103506612568437919512816461300472569293975172124856489820,51628794684085678221951962833762676719679733336992769490949987,14280529874316782128285604215363429,3109856503562993133419739551590,308303683537808117436684135,10225193418219527299371861103900852836386578946086748231547,308303683537812519241291646,28042438110221288937344,229723505172778630926636929,27156489905753658496900,2337443590648406740186889230213,227305653569584767202826119,2476166622032429292946103637897,3464764571283007995057910568065502609058199888651439048460317909981071,769327529973176436702929249415544349479352346271422352,1743228744423435303001076012945,168822178809387606603971444087015479187,2228556849082877147605302122389,28383378327897068646160184351224988790593881237665011519392022007454767002,1862070986719092325309359888284,156865536980183764192241651472345667486,3464741532411228570856559381198205072875947867803196389767452321781663,2476152119645536931389383808928,209169109619915558012524449,32209664903508998459491773013235618,2357323175976059072650696005542,3464741532812840371517769514039627660825736002753602817748791759083433,696981374102783355926363648201103472465834,85080734133492979066594167933251491762,2694010198065413158121932855219,51628696595393059718959260412378933034189105935150011412518836,264782796933714014039349174,85080734113695610434880810926969329593,2268172147088005049414071228349,259947093583189105867265983,2297859734160186512993977931712,461828554846816746537981890,769331184262531209520223579390174771263317381024716739,123626479682905264308842688850356737989,3060338901991577922423774582726,3050424501049752422387882268615,2297896001934901068053290817480,4120019211105230376705622579145,422941277952458016074900238971888700359263509462540260358565009356,691536856231969060364920366684918390986702,307098446706524521676904400,307090477604956506113710034,229723062631075845329590227,301050571432054504695732180,268414002169590742817282008,6302295194155258710385783157962713613580643624598115850201,51628794690074182652933314656551745673837793663349306252728283,2436487257009826217531498338269,2228556853214911784722152953822,3892234614885201898028365322208,273244834714925284021344225,4050661917871631396599383660515,3050424501049698372587767830500,18243686561005654557808087485114705637470836713,37634727000958949562347,3423140386208716781,769324972166861572610917277093210655294378449281882094,222466703393909317098969072,6302367044866002045626899232399628974651767870811419318257,74445774203715787254945616538280204274,6302376030908819103904759812857839980862636295373301618676,23909772878988867475445,27599482034482358163446,2387033729982806295956517427192,257528946742000473762338810,769332645050386781119242948455632560808546478230738940,422939871366684936848331069326388290205764865783344375402084046845,422939871072433820015113551244653257036910534196755523959474493439]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 188299775966186869976305574718585831547373776604486758371522384961830639530353090165612162166096636043516855439653097098341251525651603431661573941477506915491308548888080815216840239769028478320382617335678944252337563822478989784676257755302814697890121081745288460137454184388637484605609980885517752852552179448183461891680761320838552627919683988431257759848582174932186067625017225187390477658939176662162974985574514235704738636588166714742736028493383532558813766147315837676899677284623080159351105613051632221946895051466415044853707292833616721179149717928240899339993320366507642009540805356350026712128293266949581080161026899362896121380435998013560773747433840485724968415986330333681930824841471404979593614046838791674943159026115853130000386579788082152975759697617436285537663440850445254009158185889732785726660523193457876776315382947019282033454771389621374773170491705196381615380061393766582489907954317735287265955007353966544999228945701418657624543555061932519843066542983489435283368726059631113510639725093097383494658741835539187413162712281941235099485617553663669587474838929681139499887895871501411522446862612371638532069941215403608562355689478330052017513724654667688397795458964230371436281664357780142710484522685969789553577508959025947819218816089617164165069461188676014624924460090762368452602971354382858680796715792428117339810521641996739999786329935272625019338015890104968622753168106148853261331157926238395733616523499634544695192551699765400904417484760177965851563500126167386826211649694089725980472038814519498914954970775203580208628602825165288725925734364197599467278000439428377741017755075144801470136258103038232345120817759236838407625398758071162780309728104296692425867578741186323038864706718242971572215033925921882458531430739105391648598094631201451548793539800415515079280900406710005996731936491552817354339678139496333308843942998648015696091665707050848547167361633268108644085939103765945756639755671756692689817774167078343921488772683723713865661606130395614895590941314959439538279747175095226634042749846666410300604213085414722161264800200506381359025184414768540747511801430564616861432575527414706841171361068163826016955022247525056825756490653198137300163854266910338737156918795257137338646722385203865426539999598928622625322401001996386632177666746473958756484197161633809965993942778398575160291646648196296606222803495767183483537779053045188945230348960212351249412936171362014143516352481982466169258333059193535954041659088163513016120155138542256240260910124509511061313685905715996661472728392651334796401694275311730532793511786706681617767525904111302836187636340588167202832321351954973551772631897548801745320692945263309079764919576897840261464729804717375177836880107726278914395832791794661946602235371594141684244283948441878944541657384727759874515929967385547639067153647281828424673307615166110817290959591153320709251384974357107011437041149901582478714351658316025259695271286062681701141012796285803138817529055698915357333277012540925406597250395618004910829818878290291487696783470466085148137829711906141974037811252544222717295271674289335603689466885055934347121477600396078731712643233437848498907672905429407346338790184901828981421640535186644142954743167873787711222449949529857742809166312350291441981494740362790171436776953724846313511549157583772637282090844660139755750668280799050451742414254285756567695783974005278530059353831449300629639633257018083717240500449692676390840479384641272653496371585811705841207650300597728737860527609464)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [218839483177187659347859457,3723877189608053051911195858947,769332645050321443581399521219496341067196780082763780,3464741531004225908094517558230332070387285711827065331450858104559622,2832594202537151925979143673863,2456300343153096226788343453708,769327895437794199392950013160678895821191406645811217,85080895838114635599865756829499791379,374183153098463745821511475211967241250153042697918487,301058836456188616423282712,2337456890013122232409830594586,3109856504005751019983640270875,37634781048553328580636,3050435381382074904257051629604,3050464403865959064571037161543,25680299837352141428890,769323143817780598313613515097602839362331780475787424,2486008486096732184740089796773,2228504864829659626215131322534,2505892906980521313719565850792,6302295194155258650491433876224297725105083144848436238506,308303093296051953671116971,44214974365898902536844484252674918008472383723693,44214974365894249751705042562472903095274088569008,308303093242002159461767345,297423351251352848142473394,4120019202840080170391631829171,3050387024349290319090063022260,37635789863667294771384,36306507388855183972538,2436557382677474330519436204219,297423794045288006176938172,302264220284781517201021117,51629113491053050134267580535782850723643081989059774262941887,25680714304861597833409,3464741532812840455337081604124996073591938061209876132742985619478722,769331914656494388341472854027659024121763327022340292,2436525943521749829172438276293,630274048386891338086205759363072087956803476134766221748678629593,1941294314267947965133415946459,84415795567531677508404396564602951901,285334093019179959473772766,2377054044537694143155753457887,25533338594227804313825,2228552016921805903403476588771,2337443590648406740186889230564,36158464879360094443750,295005647204103770776639719,51628402308345207052564719941290057045900772448746122719402217,696981373615926269470767868599715203160300,2387036154918913922263687665902,74445774203715786664649797383481399536,284125314881608709078587633,3464723429449759091179508671005699051890023894705697838046753712380147,33797732162838648166648,291385954159734693022898425,227304768017763046341253371,272040779520321841877620989,3723878398533872664338930374911,51629113455135185716779219923974751049773115645600449378523393,264782501767774641478080771,304677643984709769514195206,51629113443159641300489801412213757530495892582539738121378058,310731423910997518628428043,1383032500635280182219925169056466133096719,297422908529501671079778576,305889374159862760184125715,2436545286334863663240038783253,307093872112330762570045726,680645160330557272028082580131252838111569,422945697032070748832410439626580663305971292545563448051024402859,232516855902293520562359438922400152369013850628335730322904954333488976632319]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 10417572814857953046470007948902760696805851826121185713849813720610632221827456576135590861641491089695682344668147379029496437747943871960930386790306036204599197897564630442153389568415124536530413173142819624443479901689254877255881249038250340143667636540271913951995129373618863153987919030832997463488870782708208543464590033722210298511773817007875924998474098126659134524803718663738817827487512454608153833411978016131360799514769757616411392226650450024710771886985606348086856905696670529368826969493668259025276724608664593880363850381336065551672880960757360908482497075881381330201081786613001040246677279383648306839151717976394789326522046797960794157856341679160184625237094743951819595813689987669817335659342453534696092990100810353997587103244567211571232453033489771347833842748333186130150952852670637326243544950883153267893191383018153334714258169550314886357218164418092651316024420466981260550552097684747033265908495926179700311350312468443057760123634332914360665594780487869194488142269720846930705315637296683401401290178551820514876451809475090861316090212790438520520185292054061961262894187710490262215585670404961540584621284497434724784671605421189216587798308969430780706276492248821140257260483232395017305528946948318901595327320622945481455667300817086457380816791565928684974885588328560351170178187355627258443328488932198242563299780663582116170494044528803661980752087460894362034671393331056342706344968794401203323860772598685394678236882097473698487725244497254067400734236626757094025825380609772969681990832865770106384392336165088583294055561761429597392741834474034988579522238594129565040721184623457059543440328928067628484990613310632500851406317346966532979460646995479460237151075062397756440657884535267968320407971227654000338312123606805864125795862863737183197169014596657355425128080832830180528295319357859148555363739690120617661272344729331855720873066828002900829216777302081075230779978138844876056169151818962956444105204291978811946764529072316112955522283786736047493184087627611430064323026349263166393672080900282440530119653186838011764992578941552325959511954791701363422745266486897864137258552058474803280327392022360360345308362983867023835676665102947375616835076353615261834698308567722285898947089586488760853648946964747847322600503376432119918010533576298081823798688895555103124687394606332719168801990059002410425907468669189133864418805069336623012933617855604657095140431535064052676381309683378363922326218136157072032840386480298149345050770060568577456145787391766225174498111724421913200005294176195646767051888759869160467176747748832500986354808162211094039899801248240137541731420194544774296382591642166112150084609146492668091359719094998339692614043542741925636313551537720154077332162515671189910904918495979815940591035961900287231565100442129279445444571677219098452925540150382833072149277772956938796768839805019532760178108287323625146727101703568506796595102185110351856813866587800588092849677101227943845422838522981541446296173320939485672284115994)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [24501794604991983818438259325311553,5709649634588562268607797672107935592111282762,422944693210810374879587957188378029794392816736080628808118836007,769333741176652890921202089109713583442352208994507694,2525695103493445145635467238319,228514579479236175826656176,226094366260204621716724658,223678285904993688700591027,223678285760878498477251508,1388518230496991906639430156033233550908342,2228504864829659626215131323319,2545513031981398008878019091387,51628623008666142170598007161172323591300832875637549208837053,2060175245436675758910058470336,93911918172426841013832817463531903790662125231042,3464772800613820625140547868231686983983904351810948282686108037684165,243021246520722781740604359,308312391481989175639514056,297423793973217213431913417,3723878398533872664346716019659,295005647150023189973277645,37634654943364911504335,1677071026637774456877597154626454841760721,85080734083975374691255843334925360082,299849023337181873363262419,51628402314331517937554295761327279757532741707775828295031767,213351479155282402505389974711704525788,30506001937269170547213320898517981,299840317068524611945896926,227305210955804592599899104,247857539806734889492552674,2386996253282290156061313080292,227305210955813388692921318,1862054061462415769924861598696,19148456740462739556785849406528491,308303831273912289031691245,769328626545419321570036134213165674436960347282086894,2436495720228595432264582241263,37488324131611509562359,232137076789023220387847162,23319422840687685049340,6302319153284223758616520583661310501114738436933535800317,307104349556640688754138111]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1743342873683893466716675691050632945710728682769984688633402608164142451259686851817702764731431857544356879522554652683214102295965826936988395591590261847332219498191342669670810203782394427486758690526247295882583526045443231597391191867462615163132872582718576487248676852161331367731776726221435305371302220043414216364775629006406585000312159681647702216882145820987469354391984414105438113613545655413308718081385285774397918962883631332463591721076487486064190967842694379431677994536958291090609479752265637407873484543800373216040185294829270858644076075849559164536332559779179921461237803166714035203410140602889804687619669860737389876657923429550044863001078421692390410198048513998696341721504436960240733920547782937279181230275486642837771817322798671988864128377318766229184443846019681743414590923818666315820246257560125334110930944317685738131636147648369502205400708553815018884672568165558667633417431759970558519068346802385147535836666679828280452640860039984028358626173449228898368652516268391139753855404834265084606579674081956706958743606656029898109608640440406113396339357555323538130420837415004716771941775057967233379547694161062042406541175616933967700875182531585961942154935944959724542293446430028559837834946148357188279025339918867869057070453155943221701316063028975176400257573783185363708899381854146197498502982970153646341980665999777576491486785734776105973009823483873557673557955030425448342479400985657811014903042150759228809440767564469774965829318193692010408736379543289312722692476911974964158065842863973992860162907188535655233947741950453543132110885558741460512777501810871028999683137900097545576379165360928956176795598979885095722007374159957556065021682050245032128124461382290948297791124421059370188315084267941466475802250137813735591254994645881057825682143531074242403774676854353881539550422440059027874639235391447326939685681449339379564903999632790004983064414355738128664297918289434512669783729019635188222670162157485817195113555486809077103081065194804425965941270628866580813216866989505014745511751850428256073806400481788620123920669549994496029738712308314928369871586882604684667197635389816401630963299560889640810804351217163358084719032985862067965184457243801756836655999993849052945642488731818484337442619291671389782599692773530354762087156438893085568169306028239426648617841949195779355524659716934978434120271196520416159053410398997312116555753867032773931721927198537226509074759626726388775939353259519328919048116573470332283151805084668441595227526894281360058563104588795118315632326940760892910859146550211064557382941538648369448996605882453124286494546993411393983328827091465967336426895210406658286749673715171024762385354860227219596878322237754447856083717220716434907256690248988120241784070347547096432491962926483922637690397023467036057725578422003409240953425373035581007935119723323362786756826559458555911999983002684553684893607555276971956586168847589849252348950719017036522728369095716111293)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3297028587833334784,769323143817802384361275845097566979890885547158543361,93911516579318921341616882105646684804284530695170,769332645050386781119242948455632560502301703569546243,4594082886394813444,769326068516140595532458294116487659015749899337997318,29518339688731844582407,6302343101084677658888908172205658588158133777297338407944,31436639006588096060427,33208084958790971989009,27894846077230726388754,6302295194155258650491433876135159997647437691909825764372,27156868263103848160277,37634745028553745964054,51628917295706320526083536793222585831451799322956301621140503,291384330359841057743477784,308303831273890294772243481,276876482798848542256012314,302264220284781502705277979,6302361059651600215764454669624581865422895675774980201500,297430878387744801109089309,272041074776381591135362078,272040630973543352835120159,291385954105702490733386786,459410703171527889005485093,308312390563164690628418598,259946208121428378947197993,279289021235282238562311210,291384329711228145885453357,302264662988605082016062510,243019918301084286475344948,454574999820965605759786037,411053227052551430178741304,2387033729835088219379450682425,2169124850849731419436969729082,51628402230521340990971145696696828270366282091908162557189179,24989127030200700483504968248892476,6302322144612566182934327046041543406993604870281574620221,2990941722028486155076035451966,6302295204386171623236608369302645245555762244076537519167,84416120135602933226397342658175212608,85080734133484513781933751926667385921,3464749761139390346588434667290661771001832674371859720614983505419330,20608176124192823071773857920719939,51628573968805910165393095577623132368074158869890603081407556,10385831800987052239343518724791365,15091123008167146522075523541244998,9087618921352024811390322480585799,422939871759003795309998617062801977997529230358332579297606638664,422945898512411314405078588690799045505505350344456442086090480713,84416120006802767036113277992681086026,3464767862292122637470725628806196962338729545286732542707743537372235,422942081642192428163745600606675477207296193297289429601727421516,59819560017913150879960194246011722831,696978712887878944851374525505055320841296,169496854308714830139764693340192054353,28383216541885979693734529406534243079161986533938421003699171807563488341,14317775398827192630992840816747663542198672470,1248192555934793988723529972610682611881254232887860311,1842276036823921285408309910620,276871612173775768615230558,226095842306254599969643615,305886274782577213576649825,308312981777799533271424098,1881890118967272017599482240099,307104351141907755173977196,307103760846097396468325486,461847149182795861154798704,6302307179566684499518779262246856607434721344645357771889,2228535090779487476296339364978,253902993706008952314042989545632242804,422939871734483864828553648588525042225341517648936834383817743478,272038565226472660842093687,11463966104427651807774432758451052516855520377,769333376960958539745353511883198233827189485334830203,299849025319003235060817020,6302382013201020692851476986518206099329488598936147336317,6302382013201020709183036756729574971762114045070600969342,2505874764828293120124231490688,2228552021201900888468440915074,139587679539010991618061380283449617961382667721859,305894243703966059134753924,422945496385536488018600044274371894176196155482301924225850940611,19797890041790804217986280237178062,20852842739851526349883797656509648,14929596692195906993150097472232658,122303824079266041312295784276396481747,85075865770821159674155958126072831193,3464769508398987450201947957509477757294231871790469688063281774075191,25962752021863695295038106232692024,1904777181245066867454131351980889156503551543047621099831675617881637747783179592,17850550900179861893186884204633420,28383391812804504995894928437083906032170452839591125081462406338267454837,299839283726515924628970873,1904777181024210962964470547539325307432606630182908734375902113384273235424976337,379621450422038109479050709,232141209256012496925924822,4169562199379942833079845461463,80390975988276670066457851955124010836098901417438,422945496532656060306386969573114548123475599804887458077906116066,290170534041230249865813476,127827432791657155546080912575355514328792644441253109681407607140353108917519005328481791]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 452449677277571263379242932311067642738970070462465801494143573135136649986172527685877467192413470785336962980166253058689955468628812723950964010547623917211760532654684928425265248681064606018372390767954688391077146322012963989347413619438072407694313712555374276503316464279029263110919149044328915661911827074319464321711243043824914828338293333460226881088004496403595832691136415158202061795487559055068673383416496260105139396196873683251990249798781511796142941654912605521590696699725675683547979619057367900926629162052646859607587259454475920888003336647836933187877480679122681713922284522947009669059678903105281202905543478302897729802749727054231475638860547679134617334933040610890849273081298462064206822820941858581745193013045632958295581737196281460682066101296719499727856433138087066760264959287961780852138653292231017364646122405478699832584929273318711669280001474856481706087471475080400436658090832893534330435164577616440828828258869202786801712081844904585519344412393064671307413732344895339637450110639609008134707652519259859344427788732862344842920856244428984566862325482527959393048011702520280587166112971119635427286224975515357892165652954771589007594345184844646477151656739743554731947454430674037430967595104488708486985720431268205520741307679814078888013724584925905542708109069502620525021098520291022742933519759303055754891348008509994337343927276896973568080171791978798735549742570802394386484810091196069820764510037579195227739518715985164468409150664739326349424083698638153595079559110754258556887649289442757334895675596433525336882233064700479348207328316724660335673720567410688345746299649170063084680372254902681073475506634641818121756677811220098207186776298601849986877150491863637829477424436507266542566497531750426121891350229185038514348537221540986988144354486654063881939820452026493641187419749560274822244703720604439857344612779290067990811252359673722413176304205987086654231333814681390571141044821581638460647260414096272044978252084709553319718184557309473041279328945080853151495851106138206473619839543744252581653926512307923008104596713284018858975439805833360227152331151558140322171873795914170368982149899386255541301892749559575548753040972899909840219367029250251334721742070448584040614255845515368313885823394879859513465929051102177165143938270287944771207719934126897215418627960342818371505832581937058937999047144437086898693812446869694217491116110477464010997853182996422172404932807860902497027412564605067369791993454117069520289429441842047430320835382411185533727939184878065198879419588702902752046379497069405856658550972325722334898208009789461820511874318534503892940451826835286053220653004735065163667053136856193351660023581064430167236805930105716649944275074022943021206683349737788305986976206867307400364013087045918668949175207998953223056197834392871714253082135243852632717455471994973165369745133196346188011886351288861001817114458150114076445671638160320750936003082880257510339953742036463057440629899476083126473659936482426580958740754867861279740312299263934907162478266177783581622598531710824846889578926629430385988914417270508435918390683411253697070696213924794063308497506729401482056637173223645098468231389975413677258)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2436488466673623688094765653533,35130401162714250326662263813971494,17201266186720526109506817352965676,2505892903733876423708277284531,1822460533715320677875035840315,28383391781533289370493716864191703594624313046705605249184672751061049201,299841940598147285410946930,422942081642192437664264517604925669235381194218765923061578735476,20852822935230077552504982394675061,296213834703536110908841847,51628623008664679375495672018561148315414408058955320482209657,295010370147117765495496570,51628402305352051743988753717630151445482426826696372792991613,2198807604727427660518250979199,2505855422014891020492617424768,696982703249649497592664515666599835148162,1842265156787323341012868407171,769333376202733214293750289245188355054395917132504965,6302295194155258672274158306206531831901540987438718394247,232140323776226381211770761,227304768017760847317999498,296220033944594922343079822,2436525943521749829174854393743,2337458098201018027696659275665,295005647258153567937765266,302259054493771569484636051,383169560621908991149091840032848311675872798493056917,37634727007558166060950,25962752096817538851017276697386903,2387033729982698209564119113624,3050424501787622185336264335258,6302379018948916703159025945964107423530183287849308528540,51628623008659564119765016517939340975847721413242127050481566,51628402230519878954066922056479422527047223633732652747726751,51628402230519878954066922056479422523420446174888765223608224,217627899350856430331076513,32322569069099636367266,28383351367950200652799761240985003262292869465292978801278984410889592743,6302379018948916561598238236864244333084087078583031701431,51629088887299602622031280866289162915908655141806627395739596,2169066817982630898791155376077,51628402230519879087871393247744310818089991058574518034767824,422945496164758344679680258303818123018145915545319388337419984853,6302379014562939773197177840133106862589280678941268778977,3464771155711595306403756909123485389704046219707364179367383050625013,302259202175839141010153463,15603934672379305665180939409234576552310454843680482173925072575531989376741099839487]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 955564975010397636760298756715898750308400496906446141688178455456338868142306525581915633628371783037620433602548622040159666941056260585549324340104800593088893063775225518846656153455150866827279183040978241884014957897799715724727536345467309036015681807750061123144073558692811508832146774550122875696749614664735533728383056765624609330763698967835364589457205287489410986234297624815491061538887674251800590323834805888592265963550947158340395096344230997448644306983291584303937562722353884084050587389933648488312618170591549218111895962924363984572443015163709921215255193614423818859636790147194234442343314333451501986919170305066656099055353420433590262639845143488727132029634412433969305508575469530694525257044700233417540814990769504443377499205711187215912566748558756713342557493681974096095247468555390242085296387532300523473938922666865297105386676634456554642621087689677274835129042972764402836210964584863307993282752311057492983714679882930882862789770694628073149665675548771335048899098189527098583513305740978389716836095411384796633206155957715479439447927841476392780059402528413996117023560021848468199806589486127269318323335958439242206451543898353851660363276693304806330014581563262976776947189864587642501101607056257752267660539204528230271050918061465334641232761345088545723137273067184155693738547493533745508257291352936198349470513779860142423451724929193251328772773951866042686019078071574143138681191433255295662342595946706131677906880932828519265055668092018628201996784882027143503530938995990423624942986883421727549254833473223667653981454617795330166847555238708136291954591021450262621697090824983981450007273302552422618399020601843232580386505416049248392019867777900847267757588983516202917646261466485477985545304555487366844443734437205301591267887281989513983548631101098825058340178411226907270967551641226990132462895780901348326294184913517024490094777559603164443732104070909926346017045209427441444023810148454573550061507254116378713570499051772465866601551218843860991473545263218972720593186206329873511262225696437089439652810878559101213442149007400973767532364921085866520207999407473920178841223745459363487373257707092795129614850744624961685625915638774980578335993413241745704552365545077846711797683445844411788829537653943504461475373283393245252959447367041846485539029129969450396372361237204897876105368695019975545979342524616333445562789344652991748482167445061965845953970890145035936306869821569990140497779555142203449157141122505505219515717888256525568967305855754819534807514870940275477037456888873213517756507765822636671841797846328917290138805135806816118153312750320190001077068196800370578532156366361227085236295437190525560541450910573429538987260362036511847651230779963040911125824399601899272797422160101790081930237622794620390591704582297894886302134284011942788363593738570835589771933649249267127835055391832897094460000223149414974143853681788164436294543936091604)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [51628402230521340990933031412577704893140778503326630847717393,691534197289219502148406094799458301419538,2047303563141056075351601885639641086566429,2047303560868891409645643513775436011085856,22433835009961551175839,37487243104964090765478,769333375801140109032858623061912698686165902750392576,308312981777786339131891969,2832519253416520878227651764483,46773628005604124896119467856474943560161574461701,3464741531004225902106379484005445224916129669130180668486899597713672,295004909280280036022067465,6302295194155437132683584039081657160229742910682036576528,297422760703314519340654866,2466199027616472814692344635667,1822452069906255648387078725909,18498547963760391418614599689314583,494463942418609938515960088,279289021235262444668559642,74445774203719413442108641271005520155,51629137927156910375098023448402834405524295939331291283202337,301050276284162521898819893,35130401162714250272599271438590308,301050276356224514788041067,2416716485631804297076852040077,2030448969196167534465169662351,2030447760270347919835995939219,422945898267209031421332448371046985183330186731166240768527835543,6302343096698700728927060228663645416487747646299172086186,2476107384224474260752939000241,3842681952546502449131768652212,51628402230521706544813665923419587030960443793531933261406651,3464723423825353321659246342846476475444152286456099945623821595550207]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 294928840759098398503686578995646575407094502963960727328588981778413556605440023379197057270656518178881908065147810748985140451187407843628080705651542800533459741737932020647472795524105535469946374973239852708648802066567581398390145112362349816921373497517884848111310276973362624290521244864433803678715704025650897514142149601415351869965778538709986065551610851845562662199265735614866361905111786227469262222869929894024225194942784822178716360958118213422987120487348919542655645027467280406403785947634480517382867480029710553161971411268637191756609812156154607341818228482996422728732459255833871700443238485074664554610220768794564365131141528351436376806890201747902968618394296405453726227017274624273246682894166730403085566806002094021643544843760562596703931327610358836185914990873287943588991322526863288545311276053127427723814901822539147147088451568348417500280600323189182640931889067374225293640225704916356964110119916585155465419339667750168687383348276981347497008731553500923505782343965860404286346159160218462429186583689514909345794813834310983334956026943469297601975533903070226220785403989090025496040283998101768541134264951673159289712509715601237951122904591096176262637165787856393642946223530281090933137863146942074965585659536746724433311233567765058999832150885521645193928831777143549469517934909888391627881028708025720703330874620441529990808763144663342475387838609306550366588067643846299580850555545982336664558760226686571523116600920456786111450706714585009304218786645791197750311236049808472462217705074772146449392480186723261406907931292575946080236450228204660020377147625435885707130092888078518996789098462550399546145585208847303824616138469545458003549318200080269950611207468750256611175125023660121604628234172652656629727865596975181222375376980356121523423460021357965157740366883133201381345592972152482867700774409216500158200329099580250154490440838386806733363271824671049595316533875062384889367405311920722147976422762880382184384070023679606034159726141520608403925534512929250907584582166860938207469297207755043955219712728218302630007188283514147916706763910126065835044913712335629673455211871842099890927593842208151792406522656446489519984187931019804064475106070557994783986878133544470721349700450040457084647793995942759370990603686577874620805940598466605363010468036322771053494500045666220587498801233980977128682070579312570252522277759097463758094252814429565562562820958702687655924837033433220158124200916674697800076253581669635341865363075068187279616405158249244551423969894265968852771923124674549898380302608180138259548844562506661772188857675890131467293489685112686713132375591341547769901224290321392416901899300352202904652479822138075013537205231330265911287213689804972493689006676238008627244374387347484383588160994784899990690377668446240843376743489793900060659619454039330436611231741699973440150014595896354099188348)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1904770848202807819785730936166703394421267656208215642283794904046388521735692811,227305210955813391914639885,85080896392764966821276935598674092604,227304768089831635495461437,302264220266753909519622724,257528946850100063522169414,11463808176186391666284375159049040926584709703,769328625920818780938782496067836799203019299436634698,6302379022968046064255561669959354417778248849114182984268,1862070986719092325310701675085,2228539928253725423486414692943,28383351367950200873482114839813778415870223767725154391387560433186906704,6302331125540261369470396411212139310935629162939875205713,2387020430027470696815352226386,291384329783294536016405076,19229903343511213503241068321841750,2179001772729515266772325409367,2387032521352044518913269244505,302259202175839142352953946,769333010827323881568020738321560552862505517870096988,769323143817802384360789067269500881293281118028964445,224886916450593578097123935,17850382531872038398223483368841826,291385953727318742602654310,307093872184388361979372136,1881861102090981854325932237423,256319723558434733344596592,3109815400085126236027799544443,2991152077334816495581725663868,1812555803146926324958976582269,295010370147117773816504960,37339579100177643250305,461844935573579579212276354,28383014320888389893719357127304530465766481963444525198488700920612921989,257529536695491077269889674,28042221911050895467148,28383014287976490598680509459607491570645820503940677357260469168651772559,78947133719417052544649375893414033383845922877865289490506384,81960142552402659311290554816554208495206963912477645930242707,79549735486014173897977611678042464591423659421803456677290644,80554071763676042820191337985755691218000036292917702199354005,81357540785805537957962319031926272519261137789809098617004694,78143664697287557406878394847243947314216731802243512946401943,78947133719417052544649375893414528615477833299134909364052632,82161009807935033095733300078096358588890328865430875161109145,79750602741546547682420356939584614685107024374756685908157082,290413231804744997826272791357406783930009487392517574624953547666542628643484,3090491791218541726875246838693254879805128504511438762461276704608637054582203037,15603727120481248401687586870103079758285593689585897552251059908349557102289851982495,646734919429464494445767687327492287326901310411448897940161995424,28383014287976490598680509459785919310305872947688283186143314849885725345,673062992346603791120247194239769020512776192649473447232004104866,45169180348124061695920268743494194042692966920606363290579316119137624740,15603727120481248401687585664899546561850143960723605515158099914663079986961884258981,127825732570982386906624708348875412811187784954432159837956483333549144840950673735557800,422939871072418847660429916679993478812709195938587132726294618793,28383014287976490598680509459785984652496501256883046721525195337537626794,187009140617200258698825412890275925029013028555071781148458227170319195470207919082119854,1904751845761871142784129281163223179748603894396127130282064628526838784511386287,232513653047103410984390778394089738947998913442106054678952150287347641164465,56377825827973983314610,232514868320688444356400616997287780580812280210250865560581757204184023048883,232514868199314379489734349291384625159266526360431744823137903452777583354549,290168910709783553533026999,422941679686903228115649722602536898198492154886644151241373393592,2337458097758224101338476225211,308303093241988962637882044,2337458099824367543779434046143,51628402230519879310878845232969164965910015351021066869547715,232513653047103410984390760437715291870899942841430425718598737518361200173764,2525685431496448285460955177670,19959772942531243344146863953224391,19959772940112653673016272932676298,2525695102903041231291102733003,285334240449001960394367707,308312980876996044913451740,85080896392745624008163101531878466272,2109703727635435256167126377186,232513653047103410984390760435157218007005098519079281367339804386503818420964,422942081421414294690720146411615498323635360958723272803827983082,4120019211990746222419983147816,297423351251339651318588202,422943086076582741415563376195103991882629803285178297497870017323,2139382853850607218198875579184,2228553225847157128277437031217,232514868199314379489807915063656938955117206980205949034685179227818830471987,1822460534305670535827316450101,2386991416988733892787251749691,422939871072418847660429916672678667779506798028353696085124981568,4040782583748739252703300100930,3464731657976881980856802948333826627688555329135232360740155186094920,16815458862395420647613830927671497452791636812,6302295194155258710388442181940993810337538544011648049998,1822468996195931855299094815567,51628794648163794853383250008858364755008741248812724637803345,18255842529252478087832706872779610,1682441102953482770619957652218176937108316,3549170796561998685,2515698492201018331530660881246,769333376291936175813336577146696844736671480198472543,8578304904369883385663810575938204573571481287910048518588712297493664895820359988300759064781677,2129479336930903436314551296879,51628990807584987294347328055754551060010498880052326374450049,1279386418870628244563490517024501846881169725629864203832273402979384837634659454929617429386,3464772797801163985495490615020590542213203871556032020049664612246425,5575817906910601542046142820508365289637421978,28383014287976490598680509459785951987383443418445126801278668446444168092,2238410805652417506825185895325,276870284008211258962715551,3464772797801262163987521424807853115986783887202219292739502131782566,302264663042668083249226663,2179031998088632935745348805544,257528946742000473761555369,3464723423825377844584344285861383873650150234905050393827709927433136,422939871072421845931886639717621892680944998916935958155287208887,422939871072421845932109685284555688595199609490548079802239558585,26714002281350650700730,1792741509553738363145053381567,3464741532812840434375493478605921666909263252492435304509883316315076,229721734285345357396648908,28383014287976490598680509458804501385363123725713299737696384568277476302,422944692695736213722594807859326730807927408698530133321429951439,1306841153458520317080786596682976068150225,156178196325512524040968768523083808933531480761265518985193172458295532614096640182264797,19797474050411551790983690829243360,222469064811362123680359393,301049538378353181895599076,304674839881480786272723941,229721881895335532666102759,28383014287976490598680509459785919310305872947688283186071279251717956584,232513653047103410984390772407778809449501464171590614045609604971229522502634,297428959638095574791594987,2337507670653596706383847400428,37635645818847963882477,1881890116753464543982989550575,2525695111019770718121760629744,20284291498607521620078488072299506,3297028567968916467,422944090363799593889259682021043577293330688141231647629510058997,6302385000873646258788153587571922680045813570218617086971,76338777517414509705991101849929426368953963391876509243057151]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 88457580200782967221777459438795437059398058689003291257399191938075569457105368767997329997652038673407103036863680802020905293391909076164221140027207642019044125344329026165349097427233162827104568354076547231192004549474665169854825088802933428896495714716670800019078324503713578056643125931719578156111782202977302713679493873082898004461950360171626345702529272375464427357391345352570241891961780707081605588075240818704684657886062625830339500459179833097006924557995140170334476808938181070854504426123912665265829720815011673555034311607869339417933045511110524102022618067803963340652540709099497623504833207474934563189250031467129516923623925021890970459028560830572045309467803141461283186168370913168085015626282578736237162602360100863395905672880862523400241165678971990916692742938706342525059962185254868427781707237899874376436049426315184956985236246787608561530911407816825823779832378424945696479067678829621913231031137180200878463624511839545361876016998211125923484454878436985485281462512187556530173529384092157448974157810329729400384738539268376071809261707868199426090970186086181533848354712049142154349232441712148363052104024477391401915102291941207560554227153716043993717125782286920287588075838611453578804236410290007966587666509213212748218227662381556930267298296384155323938102291129410604984143347609167688191129261165540518626828344884691106310994034189531036468338814151816592628981907966499137824694814061178397992564628202346938173907160320199539810111518218419201883550286402192287890851199229614837766274929020309014157440020251390605603897388072662037209709055448879062629533375806836409805233680700548986337496983897200110706785627437798557805188591692433895684542513192464648173852848621682280757637969894330046475783776692219787895218536352126175747913406044738738887486005638037381643682094075203229408163517089363127925214361402583297505748442170538126731891791772261328626056264383070058663545887145122243209485747762880662540022829744760778353122234752209190827122017586579879016732038414026180622098712215810609563253272570995603006582286047702145927824815870911207900858319233065277949095093245421267942245566499763655069974727196972567210949933197553756187200068660445950287202014890035208657973187456238983254176198585730936737854153969011065844559592713167877922262434827235836632826235336952002757443238483430897008508208790927383094540660794986804477910911401283248825232806586272136517064747861389089746091645210112181264575859050799745022098544045503685602246811778421993261419394636979245859083147742114567008226420599035836343834655858427593379171918077720354970425363492528682936821659991671580384760184648700436911356795712950863310239651505262685634873890376762503979456785045068483151483389316361721281668746672285071258581083594924402505219653691199943286580825595347468386298270550873618013068107680580312058230757690075902299013073821807353062922741691826775009330512737631023070282838932340273817845233381050375300774133103168213013124549805111086680315000808661114988375743575176805497048781553719657925537352324206540830878707454361660411649162937915964646011372191004991038388216795030025281668578322674272979986792599188071389486798707361466754818616816036273675283888522025661811334532717875770642473055602686898062691528357250720289006334895646905396600130371496687629458507968432988593952629987458060530373877108071478193509443858606972537529151160061379320013719932305452882888360)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2228560484125450226187356775469,1904751845761871142784129281163223179748603893066817975144545690745588103231251517,28383418756296126254557602044236345769523729418616358265549226986070647990,1881890116605854540605524747447,169496042388359338019327940928885761226,25317308753662293826562022102575143978653508055973898082171997924331186833384230036700,18700092839518404178742604982457532702902809760452547837908011903658044111903988589802,15603727120481248401687587071289151239323245973881982066683174785552356964756722230522,5298052459966173138499728894586816818025443696434057818708759215514875,308311210656097713647494399,51629137972066298240822749810159489270327494224704641915299077,1339479017504862911887697150365171695232265,1904761801283079716421177432088219424264204857972242215208989352054205224754357518,156867727846851209610860233000726570256,17282643431280419404746526927562002,422939871072430825398169440910226122989078327712011485020608144661,10973012111399755795027998877694579765382489367,30992789678531565876407684022773016,28383014287976490598680509459785951988712671434037083302748559905110566170,221260138991747494505653531,28383351341613288693585855888827534526004865071313756288690154211590415644,422939871072439804864229207419614737773317356088742226291674457375,3464734949991142130414984895805939973414817102775930593026288196658465,51628672060497167061472301681466611346038702518074089066079522,51628402269434187460288543371221834505371817145340125617988899,422942081593164555536043083464748949629558114888427666075018470695,36749301304219057399080,307092691520710050530141482,307092691520710045159007531,232514868320688447168542194450520762779245941807285419974436996324071484826924,28383162621986618590055462559983474750887027094076489199126225319554852141,9456528729581350510058807721378352490615711022,226094661426368320423241009,422944692695736213722728634111912873144304524892443217735458366771,232513653047103410984390781392726347882318609913297894101828225168190029899060,162180745131974369380677215600582239546,303467980349412797192119611,67798417171256920748978227516539086141,14605068239851836117954946819597632,301050276284162521898296641,127825732570982386906624713288402559570256714160466429077002053094937545864820641960764807,1904751845761871142784129281163223179748603894396127130282064628454772392232953292,6302340107563948854303558985080756738257173374737461814767,422939871072421845932109685284555688585296089176265037603046565360,3464757989264484372303345874760156978454452702374090850594550982256116,1904771752938744153932207441722665597372929201660644518461181095841964397556016639]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 4624708861732159384187794070618145514768486409198403873819076879005910516601917398303962973449113836942823851851783886144594415101992723904399043375883889159215799479143289902953138655388225713832361909582347259859927514564082717862214642612901475199209623245660040508587483092390652902704580267096326341419537965054729243498842962057038377845414622424358151693296710769289264612167398474738230594000271566632886454432809686447412557089528744073568514443804349230338849902886914850770234764589865042194117617347775679883516873687356463705712191503696521834253187491652650338520087914086338169647722867586289811662919429596731062203750958346621370073082764663149072288098231391441712666640084592437447957596427631512075456173945679447135604987081369540225420576459199853037922322332761924908161148655478025937078462644489063945386594335439625671178152114267318342727834314427786389421486327342189956063985238042070404166863503666046540378831001002663523186647071142706507901953262768557143625560032809998797267261615698135241314555703971840753701933770248500746862746832554828152482198556326482845649835561290476924846712447177711553114465184635848662529588375367199599656435861298293296473788251557505034592404382893578302622504610094536469194506842852749424628053780303459215869877237685684680498498355187999475051730680726172608116440228750414744727940085221159171104371302580910820976449959956499823567554220366898446932716102749130677762821614592124013809432701897586073599191021127674819307625487119364066513681172032533014211868129492785833301418051992163818640943539961041272256674992155472637517942110621159796812589774808097066189875776565183354906822724310012790960881353351072279374532254727541790409744860521541741482362457908450918271860026506667498794869694271745140632800052776401791996980277042477212845917553001583414099057461820587889165286691380258991744844947675673794783335063282361362990307527701668302095874094731209955168079199525101032054883950557321097102652775409746854940603973015321156987332176946227877165735850885266202633438045131183920556042550563206625485921339756364988772255090684737234109351549146622736688812065980645221371025997168102113566654287521984632668698412468183132369451916919561440782168284236142371436508814041181480708601925423673189294322829559561488726501261323680607969166034905854668928703259588290454825076581842128847836639237001238832620099221939184530805909804755919214631201051390201764673165616931435369686167952627150265800365084168782242619460353785816733654252084312083530946992650333133470077754996123407998754836113283345977277850161020083291871913939367251283995585954936739183722055134693915767900346825163179690713202678103954860156190962445055114948760610648661943273449263208185765968568400803375478293270736938053104052338583064419036559970148929029245106428846296040161069341714733149853512604391376267644372634366250694758174815333395410924097473643285213704578004541936380698769)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3464759634769041693509388029718449170835472056277702636751625779553794,232514868199314379087999823260129539186664004796308672303554440316972028012036,28383230030087437970776256274703586314548481286237841674231269939819718150,422940876217881098986511819932730530272141512752564126112453895688,3464731657977396905344844593459493783734027127239192413705209780774410,27451998048306876818960,6302295194155258650493428123885974213609467115707022321169,37487135018548069377555,4107678717906167318,28383162621986618467446837997641732098474950281604460793394155702602573344,307094609675629017053275696,93911516579321580122166634188171494236908546303545,2387033727768998828933336573498,31436548886215157982780,2337507670653596726175056700989,308303683627880109984097854,2297893588806168727228369774143,6302367045962128137506147315399593364785791672886093948480,377257298732732144393951030113922714819961975648368989558261316467351301072449,3464757988260148094642573123403139840502737189088577471742099523380812,6302367045962128137506147315399593364785791672886093948493,51628990840521753702450360137306082220527141321223589449705052,3090491793758829236427138694901637839022403765158112617906664180181878708104341098,3783299521305122723869572933228,422943086027521932020337468294735864066704111764360533383987996270,139218781199998666204364634943507388860629688002165,51628672048512486921844956771911342690244974527044932244743798,12750704599532868158814546586481911324814489332520523620810697969070474227826036379239546983753342,9342814253794906134891663837504775531083794387887055349383,249905167870109046894199469206602000008,51628672048512486921844957436849958173982922074753311658223263,1307904922539311049771248756672109181881053180949147201723396932171257629864129252311853639331,422944893562991748654631613028459765404531682469899405512685266597,18700092839518404178742604982285866260638960030691832018222317110671387581001752585894,1904751845761871142784129207564525103671854442217198614309329349187085875976283818,18700092839518404178742604982383934001536659209015281217408305314090186883977776932525,1904751845761871142784129281163223179748603893066817975144545543117583519785887407,224885735786915266647893682,18700092839518404178742604982383934001536882216467266523639720671272913367592836736692,163510459945215945475251109507162023605,257528356446190115055904441,769323143817780599642841590113100701483184181237655228,51628917247799025464018735305689296492894817139882328879146691,187012236982919295854602467908187093398500698148786305994744519348055422816606365094717143,6302310171990216378982281354026864424322969590983606806232,51628524928940563841126931143969845914073333793589016151860953,769323143817780596983574222926124819286208563643819750,1047159345307793287495442487259006660822319991880206813223935352755426308888042204383972960010,28383162621986618467428877969217521553816865575645719136055522997830428526,70272939645390253513445771986678771954489650881248155543681619792229131876519679543091284912544458625,15603727120481248401687587071338203072541102802791312143188725975072004828720120670083,127827493514891378224146447974997395449837258102714992661960229191131203108930006132467654,1047148402435722480089636301262736679426087240638148405765492970288725732481297907246550525905,4716002117452916946189730113331010111167831825741113017823425344065139867857846912111612733454137086920173537,21238985370219486278485103215103073012225667649146632182991071538968470948513589842927613476877506926083928976270424913029117,11329932879069858251712602592622558770048575487]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2281076768855590605389217772252812336343602534319307755573778426198751030556662081366587002887247789141538165672041094944128076439512599752312881272145726844180657686792266015881138457884400942516143570009817640508083634463597724631315747748614617348131509703631334217467175890179651196680811283285138585948018766096371639914511635143886858845060275424117975394439137007174518349135178156787966116964496077466650471815035008540302252512073350432863989106201982440234628201056971960231555016823728453245917119895710776337438939941245484393518896724204390481641088622646300315317495830711325806580914683530362209126871235133150398346601766105256560870761169947023805642162994625448958699593195033917276040169176720494979330487883817318630294851897158837828607578860262387100230516386339238413493877420551908893359597730129058232536792642321733940632681096725003213235912275609214107669603152164115090704164458864558914217829890364225398198266844267112640327766400193355306990832751863663762828264068290804168624389355623864784263818569284485015145319707579758290180473737866820446569742809460504981515855469975451120725066811786677125713028616935358088301989777172436341416308108207180870819775363605035034021631419732257957462698321121416691821590464569682414098814144112862021212608454274967067750053630437589657279338840500954568810847393026904149028571782637928152658785789953063152101996548471118972104578331746731496867237790495815841666213142189076734202507200562395088512820939560965076348524973509947061378394934859414849116466189785235077365445186262101754525592927806843565785990119252428471756438251002210854803034416555470592281380019022427658734000450948943369660962551807195866809756125825352143176934170964790791212750633978527708340620502936314837628015086061771752526446603880892537567587705417706040084478535394987482730134162428258161648138276669944466713749409509231643667006056087318218373157911367597081768867299357686217928272428063217597581532754756318917380382309368638188758501082206013005750672783866832540506792757089068787406110739150975922408666685678424819778812230666559911378596087210724382488937342249641747377433103302922513367296322668498014627444561649943686913681882990116431524774792587440832275231075735850844119325279201778788209747399835473318388796968318826242687188329464380709474570204936741954462023548695626854637372432503073695655039938211239753506550076159840544055835473193171696767274442389206701734198378925795973933307056892310805785268237552001055681278864215335437191114585401684127717929263326148034044299953968316930373526037587195965867581184351719978632800930631994681942829712073792577846568805339052135201273949605729579914873136578830947201320116380852545468969325931027499016866986925404098978237955445093560186818311873223962289557226587722566202231040452658751486067062705472238656645650251235688999800196186924181931613979114326176142803040013880003374502465766330522112557082727003571499799865541366868116855940210284007945468877519976174796630290205)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3464741531004225887137314205226748236549910348589565324225527709706634,3464741531004225899113224353770099063324698075627865335297772407237005,297422760919513692418058639,2436495720818981314615835306389,1904761801062277807523685510915656152202384105297586882172899762419331222637783448,2387020429880185005392179800473,1904778085870912346603668450933641643593579281567574133786459057575625733216414126,127825732570982386906624713288402559573253159409023578302906584500497304389924225138239919,8578357867305268052659277716665535776579214199676506332641569824199235938721829187357898846251462,1904751845761871142784129281169214242298203101886135155181350188117509985895655890,1047148401221487713539069866939813011594603292410574029020119760430532053323016671251938453989,1904778085870912346603668450933641643593579281567574054501476291847553636687948275,1047158847680933315814065060711800304302050663316137152408930607844826913069983228512011332094,139589731207569256435390458395538234098271261239807]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 6762855375045274256360575654461652676529888183313562332439457753348213481608224601839747190014671026895256563212451019539274041567651473073812152758852409685685436128534575290521539142367311554957955652992840847259839762189292963855436858529670072140835957288006578421574002679292132799245243976712755806838964257358828486190763390481448432637694047423437274312689405548244123535857217882038915469214111867089631112971856790860500783340620927730135454585076651384506066464898501723626212654268525188972617362669823030502201632193438437810481681062877170224362729369706521528407546164005122338216147865709747308695375755501084430143282804358438943957977606479559386264463462496486720976075769363743630156778152173372883010691625261116604194104653490626394089482956229261906290316443145551640902350371873771818476383282582777764467719412755820227401205820908981391278038977567463017241441302944147382411458242013964216961508261887190040795853471816994753350546188192727597869171507933445012264594563211485659992047235186868280735561812977316891492790208498374946850622014643862377702377788151163491812535597113798666971302832660101688570605147982868351963633658056554052678619855883038053108553386821552794738045564922966214125749345492383163435911962680313417202970504724461703353469420571435426732033108873024733391164592641598774969004741007116707367313905910634673336478725720937091796170864578117404223987781611708200335826795261735802060061165295190848951810290632293746113236073334907771270369237422421368140927807049869239102956820810125661783535281993230162828373031996345980089717326937102406063213883094182072329820411344584541292659793408570423580762378243382434553902109605643884607974177761482863386161076051641786446873024363846724226092241171792932562573479748610916438655848247897955255077309825637435768760802213532177846462459552861851100720086745863358441242307898869245812882893462367143243314330251443969136912700182352512013183529195243442929692778990594780478599200372495052524574777146302029134622330391420908263219358161472756425207957632254258376600345330174532706081851803462944924063861167897621012440402693718694384434868400584245694181785271706576497575480280584676127152450584475669161758370637863729145756084585742756610404836819392236465449755989630041021208109079814048934921164834074036567750345844093019264803833136037379376543480522343228290974647362991730658279310156863671838398692546602355605270599086016995983486753346930530485038699002435274514679765621680463949497005362412895578687521832237056146815051295080289542267982260422109726201384691350184581630799532606006752732771774050546036909031368747963474250911264311202108499518282732269349491155679971011157559472007932063938859789044036049983461402935996562533574570827266741171072287116)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [160191122354867158310196391759728618079,51628672048512486921801397969678154767211543383796300914109343,22828642209829015607251277820823619799621667232705131765422256397765539698673035979680,20690553704102861487131775561771942,51628672048512486921806845146816197582331024795839751794207741,28383378301559955844213675376801741460513877855002476503159987798317345791]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 40144604433294069047484506317549345105824718698237492351860265782011783771137575219225634903058156937634774426536610940595554856648897191497450537071115350735869267458240305826444345325365625975194970453737625958605263431867505114144974784410401509517791763063286593689845328623558513350425755176943980108720034730971783043956405071422368096543700121773176426984036484512082483753718184175672467302743149741566799229586179943338391440042690375249083908159620510181468653479692211282342131976811109383689678519480671271597358067465805454261902130916057052134962006356267070620786283173457890443598912916817960714749632071071727593285485088866476865054717083964409881972249318467842497647683073392071977967355840222477245374122957459947747650204984516847855208170647668285708664002095426704503496122215762613107931428184725941914289083663362849787549898940366053764664096455730860092827746441870520553056068715789532400196715492857731388844845918601412908028942716727405732901005624770369379295149438195116336090118604104836766671107587568869656870165341185352266397497354467896776667432137704116042997895941688082702535092742409373091360114853907365507611446766699301386136971651120995498313243402117217223034978102162059384864763129235123824429230324623267157221990261339847388646062619215668759349272858912627283114005908165544305707020526034331597621449314070642262010153319556244847809476923307811838534504218163160947518198776485746317330525681768529894114434407906415373279133268239528621438788791543779718893104248475531449304961135216966431731158751457844287706713421593445928322859509007282977020531617608138965931389570072577431337514995467264073480038197367777115387035180780660377924571365222241437621149883628244078861692274772459415139187194637314009082472783608406137728710975042952456582601757522752294087219316666712444167368337152210273056045409881882048117434034533878649225453528135835308910792993205964502797396209581545209962966912329443597977067662270728429296026118905235215176856096928444257870295981297677165025953228019262562342039780843392422196861318588736825324474193538068925632726949042038804062696450729448437094192965195180438532658516466020073724763396538250159961711931293129863568086443912245095961115251752435556591919285073685433890961308914408856168856900436731300115691913596442182921684797971188530303198072025430556714126752175572225029391624187749073762962470635199837934109925970422135395883708672073731117613240211349063486312383385084624791255938076656062144903334582768315625221285138305774801501420972426761256935696102022770303905835549256341155897559443495001158067879287517364990015839549907389171842558800502529145901942139545703641565129064275932592460171820532426752190257167630359462808726988675165838305091788388)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2337507665930563710560560655426,2179001773910124906287098080324,1862083079224041540361086676039,6302295197078663414794716238941135924702811476547064966359,769327164419181450036188929821225326530445265905921374,2387033736033464457321937743199,1904751845761871142784129256604383141461963541443916083650928696557186748369743200,1904751845761871142784129281163226835420817226988386996973876041664005611469352289,422941679686981057828743863133673726752257541284681894753088187747,1259016059107283383700806060150284106089377724001091884316538473441830649689325140894293110124,46051916349210466844964725355703456398921139605512583302090660471814434157,2282726176699023947600415647263663818546955469850498037023251095095269906589101422,769333375801210891088248167724602762864029361239240047,769333376514943627798642808562054027463155095258279280,769333375979725743033907853165196788919594419114749297,769333376247334685416275330863625408191374757186514290,6302379014564099439170090786201625768403906178732885552499,35126762546024131374452,6302295204020796213903881990714616720522643324551176662389,31731696813386354175350,37339507038185021812087,93911918172426841013832815043908782655176845962616,31436620998791220079993,33208012896797813878138,264782354121709476276448635,272040041650622666780880252,287751354254497071139171709,247857392611126455057886590,259946208121448173377924479,6302385000873646280575530802416263636484807470530256186752,301049538270257989645086081,221258367852090647583960450,308303093242002159461674371,259946060457416992473525636,422943086076585734571094948732253558228557368538934863634049150341,51628794648155756371370476063659969878090186401612194643193222,6302316158301502705735796680528131727354284637932033027463,51628402314331517937554290444415346133051641738984814720462216,51629137972071414968424369809734666298409571179104731798056329,6302295194155258704941264881331877002581489100861815401866,769334106551958771824725779732900717760969383802711435,422940876217943958171978099787535862272220108305565431795079851404,51628990807584987026683936506265470069327076257096398120824205,10304702149267915897954249730960782,5513815960464362999990267180602315949378345171989130382916906461113743,7302192384999163925776390898789777,232513653047103410984390781391995017059155748584223701002856625749883552476563,232513653047103410984390781391995017059155748827642330435725288524822163434901,232515972681006812130073394992977228747954854462653263016410920101239485509014,10304662540022361990200774129495478,93911516628325564028731609045769148946871959825848,10304662530350955433283740732042681,10304662511008142319449673936416186,2282726176699023947600415647251691196955534748897872474171521812609447494588509627,302264220266747311642553788,297428516934256595875507645,422939871072439805229693819737122598372236759682417299475452538309,28383405299359856481713636117477811066312082913516664583729324336453266900,70273907742684822829845348023221296067318737042345383277468642300043038851385445705265650000871763434,1904778086091619895690838721501829593630942130984019460011642656900112805935721982,22828642209829015607251277820823619801814053493172677326466632861149600118325970677247]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 66988877148435983059248295096006576250272086938898518722004007855238016908177321035656903765593511282948669755597957226840960203083774731485596074215223385039928025307114837386461866366015219371830415116141787926963958095872943954646501677031869530928615705272903682443015459303917327080861272430231095425631269035804222499107857642663734035478499089710322750410804551962623051298145934096152944279243254710162148960278059227079999777237713530411452776158039057902449368522202961024262710787062001304089102914681545372550758829358790100796242117140642883766548844682837098849805345177089743131818822556424865761596261442405188970334146574065188912309553112815160310174000748669301210815196807726829496236284416426678705909247373195741572746434842429482677869037849348414558067714611446777219201292792911466919989158292618250653199352850443772016317771721722025294347763012610556644595463169523256517932006314111716942317936990825296031928410650800638294525821425469481707421169191588727804482826344617966180286937222646936174293394034698808144826606847964971253085000884604942785712915559856898072692196674185508406254861208279315794351857843629173463883966115774963040205179915926993655192626235308124141618699748987646979716457610274820685199566976968371103554371171735668274297833667295755381838136920101580819255396127183877491106406947327808830747214634404710583331439919435585101613926646882326102312662085937278589540933532714819182892324496229462216445090534142334521157621222765335718646702067944679213270446600995370919037956874882745131600795815855785193132893590213525595157267623533649949615130593381241532779311176871785171257158990643004907736197317711595614463501759069033285041560498166019989037023864047157583831851365871586829054897964081340244733338509024374122326021188192983938819963087610328370658702466232200074793307011286785062372760297601793485393423375476241480649025491322259434516301415924503832527077311822635152812624358296145428898313890057533491006989397596866029564398547409172196143231641826530838386949431970716361506275123370098121687447681929230676671640840260030144584289459953693324030052673033370373241431878212781546513507935141990827849530386520463648000288315510315657280726801836895742995719759470838919680781801299514084426059566633420331226845380825568828581256491946470961009280093846601419334539265778686451280360013210372355064875766575121625097792423813038432508316730415051814496033544530767821771594275501977121372567314424479993682682444222455056878143812990986623224493364015770851469345103993804945497931239919879677480994868487725002352133618758105253237022088928193928652566868423538227021919276560049849623320696917634067792139355830713503099339001220667883061626526967269820592524892559532261104760757294528151087065493318205954067435046514844896890406459104111121330928936571789549945606377679160260100583953126272019282984008060213363935400262574342962885160885211883783009842628100392081908835500355288661487525771384614628744819975310926124733695910909286406904382516764103208806707481012356147921971578860)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3464761277058913741612012317312935279133543079440484606600245555768930,25560520339521447113231771127294193262087551850122202967182617598960873849742860430947,2545513032424336043826134101604,170825352048625964995509380821403283050,18256337735495470359552639581990507,422941679686987049255241368064918206233058666482220007174423588553,28337441763843861491403,5149968548853448087524768800466336656951495453456585930833270789058263,297428516988302005459693420,10884005153190320713434165346983912170620530543,626962950462492773579693691499985039325782430664754841797974503283,3464749758527012496163968935055914988621448578246706787348023889768309,2169089789344289188200529375094,422945697032013875591517021585634444034520130281160399454003801979,4468072241212075901,3464761277058913741609454511014422021428026421620414961534414169059290,769334106551958771824725779732900717382543867116924915,232516193334612962273424555796955716776116925431155841801079100503241436442623]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 980497245355403373119036913273818237200160265850155970699237899589656151608996525104880690094121768112167753962664119307824540922943588677822890264729847138586340532155200550871978845942313677423076097428725544662823060876197724796362901339825613240382528037282915094494643560213290061843794907854049605918458993139749532636498963788104423017450765850094940694034517784027650383547064822467446196244130240267149430730065294214449817140808896016577711642048733679736169018206023064204558615171997157115650458178857196788034615661236591959985950897451765315694479012505325606239942260704429079831696620855507495964469973190015613889078966503694973199361619354311948947134938105372100003999762699889609153306492224752853730819550063065449377735978674603491260906833557365081812880787966921453260511463119916228070879798533713765110344136160236882519308347383866677737504379903972412105610863183665045078036772852843761981621146777032189112479105169348348533321119022650897161556336767511693462904032035201700564059826341827700310921242533445957515589067384509841257496106144036760959022812433606182047426574327274027749383077093327995063055176000800082057482086687579399621796548061413696820421782628768487039826230486868368545287053351917096750537574017496016182667840535299161168241964381716509123377759773899233117245156406938598170433593689764291409243389588398188676046071512832612381297175436807481970534644273947190465293522824839846924502387051168699278387866442252837734262879016543242864192316650354765978446775930581014866027461126099829400068769836983323002550362369443605342955905057987726820763021368522245173031412561068124683376714500940115109986069464076623217880760930271069702119073755287191709638340673117853877361343697003443607433840938045036998370332997065566113035181162834978616723561844062872833740760677654201349152040786002265725923549890321868586018343507314153065652337022247214839619325410586546550761806118578977639085954105376370693081286797408957783702328862762679508977897967529951847921796909059500004476313261314304493923869373552409295112237954697852967387008224110167215818551898507700440432565434676017547170603233358846853092921230227451374264985991412712324912502637392842651775860986506091037881879348372758703999990080923926008541182296164128184717059106247369456250167376515432622726394695712298947055788215910182988757028618986925588734504539252102372105245611697632769577828083848209989976718924109427606402552927762511198312393774433482673249091339981959188903272596344969811258783950903249842015462692476590759876804173839850737113064177268565596178999487231938692650517447490638612851594331760042790170856118803695268696309727090652317389233974398099887314653730498378604430183038741331128334103747018644632120803658594665925954043501336165741472649205218035269274680422504168499894294665647740)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2476177510334555939558418133002,1267801731894731082500184092687,299849024472097779044855824,307102579389785554093092931,232141209364057107346567321,6302322144611763198212838054297034679648405681119948058821,3179097725453571856390997422289,290167730046105242083799250,769323143817780599642841530691975716731926600727409000,102811064549560331046766844255558796389868617658312276077923184693582372773790610279119266294456791406,276871759891869938404864420,2070083603224908504726619173356,6302295194155392531193186977825468149888901053246310986222,291384920349360462299771375,769333375801140106373591295479339877401491881376100848,28383405305946495467060291051206964038395301693663417852051660840614769151]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1935530037739212913578631086038800742126439865231332910390528304569514615968104931761600020384352720042998597913473287869060388315999248955420887012154438815021722002034018810940084350543945633471974401713492739902758819241206485300633659209098671816368457464889350764951367679604373028280551890420694037852134904427967166460849285748375242006256571741163624167820349623670581054208347409615467663048246576810664031068948219016410783890920095757536048082558122590781095706736479918592735366555094194878195246125275357128090736194827109424850290238544997974937844179135519178527579913065094331654733420314676467153143485767305312029349015924630875319294542494578158293575551730139154087538319791750789357176520920000978575938507304413524267881992045446286278843560340878583120662998053291413597850978908713270781777036977763305514934101225353899980778883121941002670284285017747809917462947840582586412346618117391365276451191080963139820474524616657481280772921106435386203830726260441451821093076712129084810786757769789322652278027609412042770706617459377495992036554002097817723816611662642646248038134674363802593613334239139831162284397831554155587735581181310404565945490301085924913605849205873607691761135874374935562129129867467087897479729785274557521395908114552294702355379963693177683005564888757879113095519474913944126162117876397695785678610926615908728127219219825358217324017642661321063271860879993487937810711765933809112146826648276116890002194960083118929281370063241824591416710770043362441870175909424098886734334623876435753610601123950110089063517675676493481578684169656867238706146220850418031971921415076442890707803297705948341727413820018708874342315307599660810076211647807048400519463283107446359457154765472532836864561416869779280182741868335998785748472198172378880336256828015264344026847059518671994726808946411954783474848453679857386352334536985969273784498296512099036777561648455629076977352047960899264217352341222798128612773607717289593208135438082022355737926200779041655201246877193254647775579515545843051553518547278913767131339701309317565381837241267637753833396677443167657595584636778223018250166174539622796370828300976268087585739946317595219138475065855461786894761146670966473319807985481469557207535410744218408037395296760987520441062060934354652885636375114738982514923583626992409487923089706066309376767314617056101967636814836654581424029905077050806583086710813840679235290167515948498654177876637489068105913732376202899867023451001523364858827312828395684042332084724284152269622622423528998205277583277445899906346568204833069622176411995068049417380090377053766087752986987167231741013959397739606105237960326135264166207626098951867558807741066780253247847683072699280648055503104258037265133365816452198400961717558972061391680684623815023794727548057912989151990040287461371925076007163885583878735501023352849095817767995655849063598359828809893199721)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [15603727120481248401687585664899555545701199282845319341534339967541239188751917462079,117296791770814914990277943786979668798572269744704,307103760846235939498373725,93911516579318920854839054039547582673548611957348,422943086052029883667337104758127422024952208801660342765610087022,2792901540659365219891254506095,295011107998866309462504048,295005647204103772118823538,222469359995307095705203320,226095842198148417166553724,295005499630151179220660863,33797804220431612359296,422943085757757807438960223679242584167198601086464037705938776714,422943085757757807438960223679242584186998385060717156374391698059,2139382855178826843498389615245,257528946796050267701949079,257528356446190116398084767,51628402230521341035599864000429420578750864600221732025152160,1881894954818214500703236731554,3464749761139365817675929802380959175772952429725247778926373765526185,6302295194155258650491433876135163624129388219499282969259,3724005336778148101696511554220,290168910637725959495103150,304684726615631593969070769,2495919259523102728636450878131,302259497341767516307960500,422943688359458552219494083709247531694755504910979404897463972533,93911516579318920773709415624941639691247019242179,280497946928776286155485892,28383418772751172514396510636010706153895944046375863039379257023889027787,31731822944967077966541,2357267557714295065875093500623,2476164204180808097878546821845,3723878398533656460770491019990,6302385000873646280575530477828385338957819052256463827673,6302343101084856102979402206546886042376107307909325927132,6302358068323213233519705433901137735618018856621368029918,211586961295182409473635039,3723878399419406447471489757927,17039076246625870066642097822872361,6302295194155258715832295438598834191684470426197944447890,30830530399284500837738257286869908,30992789678531565876401078630069141,28383014287976490672276230460506744908385442947952465086632602938947580829,23204007592447390921342438517289890,232513653047103410984390781391995017059155748584223701002856625752084186346404,310731571052487992084411301,6302295194155258666829639786117444453811987588786192397224,310730685608772454025933737,10304662507381364878620179015971756,51628402230520244864748594031464332739736819982197603840701380,46408252830416905764208795625849718115499338052566,422943086052029875994096675064322135432502528893593320507781166062,4169663750920885000660196275183,1786192511376088974111268021223338725916410904084529177547532459625588036985467894,70272939739106342234346975393354065481606621169458649724028910616752845326289008609102550947634918399]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 245755525910272621643531484184513208690141774032082437983900496638450674630341937857641668583353403172347616147755146336826104158040218060914425612378958476009658432779559866704491631976995760379641400000524393091110174883379977068918563355505428033136228383549309221776241424383963164844828672946113086026239071329130550929902191407957478876154134254023768590536667434966814317511460677046458595785051202643668494253606196682807668109415117317750508874321329889954149369462663175078274605524161804253017126440897603608655545714823334614187335422308793171867047339432193466330713633670026256002581177855668346771413371262241018587370430130435811238872718944827327945583761447343388289269247795418387182227214467804222022297457621614820444510580435236835857046547339817126248572859455164581462752845424762266076677207277945076668208478115507590571285532588454775769589440696060035659186331139523192432155079892630289735421047092087048162664457056516562396682667528851838945301473058567670236591278424667238676210713370298038597001954429786311864334422104840585312238508594993165902610168489535277847652058401627396141769517987689133980336466603997499913697670767691228983694294167273149301641332938869655362094217268503785761412212205199989499129038816769398917360953009087795326653282490713492456765672111096516093810504576626192019799798173258077957552647505247737237751231480930821990408711232891004150670819162430106476633860595021852273909251938336462967447582748907072293927824701820412817232874632836598356775653851037025479794806939270328582032660935657085045639138185647817445416947955187678200527796805696724915594725797820745851306250935003941820006521780309654915043581065215411011192631601417929882198900385214669978643247278799128228973935209236412803880213798218104715285080820569282998804272274291929819096379374415946878910431392643223305912616013700202282444823416086193244780681488749961300390207938285107261107868581805855746267117954106787339275367169724369858861558699336917293316945930476522947595670688100465586101013802642515174294770052267460528919806821453539690096223202193028266243506212863371270881248574978453908582142229939022336643119918408996295383814952012480084611152070888073640702744057879093759159794949526358970549374260599191591279261894731889706925894557797842034241414537482485166806714735401942741964550277309038524119584505821554600132063355597232239856238380893361836609579395634803744826374276242399860959562367638745037781798757929898086872286941553199864657624177291547931791679889834926637721457465334402248250341694112412260717579172564315770435578225625312168878434552208097377421518023191737028559850225383586535770789898725974371215717058724875562918499429103847584899141283318768735889414441269851525459724852285202112781694770882236113937464568631250756267062080768507817183923832613339925995253553142021376488539525759818850182959641563467779896668186958953925206186117258344993842592818851186325074294360671478834532632453516210106277854247031838121530120604171120824881609675689120918799358)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [15603727120481248401687587071338203072541102802791312143188727184440618391701469476054,137757279540889691803220888449577798779914090853657,93911516579319586280163053293751896807858129614212,187510288720163667145186427941293940452688064138449453720755021447596412503170060934985196,2118574872087773475790835472355239711716041721048966448024194844676916948217617506301049412023609529579361633831652800082346715133439]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 555141619625784982641530682490394300080167093991347394677420714647103139925021114705189150150170225060981254435869788239637192310021852799280201345334099065490665691954974536953457224681965222004337382090327445322628134576913558619269216137416227308590375337762684215149766451978419249893232653133505408000990983549895445567727428627756918368396364617146775476706479755152139319508531791048691488025853707829339068060456461052405517892985488173297673750046881908156409320324503547101642851041875244418013139961982066067655808355302895908119617083107085925241343959262533704968851612857615729281343667387290890698302607938858698289332211378873643524668545238308231063178699613003734614135105359069717959340969195438143747428209441201396050691680182309952077984302718435127448021873372088811145931283502942694156602429778480785815458707751055708027072969429464087071622570264172605963600759816856621694665053966262532312475139695638651894970110158814461921820449068559244247111909840190307890253599231234558856530484433091771481367774525176111327502127388404166748811524372086680800784866627441017675685689935397173343343183987941366470918556573250275515803838704040183149644682962354146417417515324599936819523322755077628902986663304138709569514598519921771399125592904319072923792950781058099530009965863178887759573030984716499866993865961363695091374530742080698277543297803394678264291680819092404970035906735761580229032604085807121294184991579805412390997211506656129395702211431014009159819259436309668496618304527872742874604726160780015606965077314107345400639463758141278292792680509333752838347053808602528919093867383047517332874073621672679618310568879137647677212608626088249968333523454915268847606020410557087948945983440389129971119738439796299510055028886198769794761670276252618978561604770313771894784982040680964944697613668022903464485664568980852814635675974377484014441902972083706126356744779883250629719463003647532747254095014759772288576870852117055409475818944331244691627964941193084879997086166670136418882926716491334656395660928570067682109279482925234993813238222423518921133552696525358677898988717843539831637221914064410183221094259842401311890954510158491700915662840614678846390943276329426743875660500286120599224861153780012929619232262234541616338834055760635674472667719223261796250832941840041921975339468761672328655497080633431804866469057732589186703582584018047565114128981661893825416942572384211942674126155189317824530363080580810033626718398428368897610284437250208994400810055024728330700913588574557496746900501355425926156928358188183909765902188484583673748891266844936711835769452018287321970322291210683924985875635862356559898089928998982160791537114166223544309390374658507328)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [302264220266753917572789800,11463808176186391696009449853570242315583502004,2416734624242149623488997406392,2179031998089119331102979897017,16772011610451488073078474793501454906436499131,226096285172231957805479612,33832327020622881016240913838126781,2416735833167969238120587769535,422939871072418847660429982014872054397338600845146681121695741636,422945898267167115188819966444826536102521623763681511029781968589,379621450331966111025313489,226096285136198762739939026,2525623776427347999349089089239,19472965399064513455555105546188518,93912765622525115116443824894604709486737161991911,37634745028553745446640,93912765600725110965925120048012413315664345052913,51628402230520244864732255825067245757834033921162917702809340,232513653047103410984390781392726347931341867625871091807482310734880447608577,16771162297569020027418616557773287077579601864,769334106551958774484317685275737000511316641937897418,11463808176186391666286799652524969426257459147,6302385000873646280575531451512806586023143480329462101964,93911516579322909674780007965317996572855973984205,769330087422456115165906741891659537765612800586299342,11463808176186391666284375159049040926584584145,2327554577443941059139283236821,93912765660636740211588932802502665519095201675222,3179340750389873600911684614105,6302343096698700734374237204447149858604545290712718391273,28383230021853286466654946304205620061186741753093259611997845768759130107,422943085757691954732140800041295239903067574012508674889010362367]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 23892603172573993895879511080599488583686021603634341455431519623717418135839707837275263381658727539535998406857509595062209181646628749440064960861987747135974925766312599779793611120750832566927018913687566153161629164385898009174481387657916860231610132338643204576338122599419812008552915831934806111493564507305137399719283299678062369675900832658904114837582237773570584904519433553011056573663411405070947897828354117236994070574550212114200731360121960121648813988233705180674830480673344723283231401399633216162145187403769575198793409119122578544068505623070673887896704853494261884518540791174132589594577753742479021907809657435562813252854096916467352129099433440533286416245124270896183560953369542362770074964461222713102412924013674985585854467750089510704182950505145864654442130630693251654684396437075156319550904554138375264292140042343111368340045691057754517376725160751195935011976174572687786337739540221129794906177861621692936593353848101046672243357707298399430278061048274422870612289126810126094442502630951304590877095316119166293909272239437397882808769910502907042584379473314096242672101360821580252784197863278105574604372030715122740299122525387548926670798831575363077546144716506056928432935851473680374669507287341963444523578850089045577949406239202820750446610520833557779334222109643619647747142730673773805807426621360689547855968248404399420987349164669520646326516895800052431681189156561384278405979857573963698137830920918460504545417245371057670273267875003566518324954550063537713546748020405384498093818018104660399007075865516418250512474198961640823013531573799008361717919572495074775777966931219987050846901947920798133028754892697825952258139198176860720532102728464343571357789483466888157714781545440378561999446698076075698549810763116096642268273667144982067317974625805827148510560770567284035439023833590784403011282277654097195974769522106076349644970838013122097379717667998258122545441985344735477318635665980562363925586500096802349936049455102086248843716991032198657097138765320387488776917018729757042299260475968739372936139509749512139512532181513367084567759997833238481014436277768621735843653127426562368987287990924946158377052195480108061582835497111439959993891888424024059763102771284501194798533175811000770889925908301761502716762483509844335534188056122202037258657550913843891715630604420365283836387683538634008314368367782464869051187806259026356612170255728464453174196966197769363323931533521565634086628155661824322572182091292043870219918619369628197125597406928602300617065481192035189093106455085725970160104144310498740556895665940113770968822050150343386547097488217517979621442460575678361218578711014369192215344466681083254081657036398514326486935167760345505830276404027783892198995045833391070507310356667443458254288152654186553612729946433260140831953459384741703252435643687798718163177470969381601822473)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [6302385000873646286022707940498668662396308204936324462651,769327529973176428062947276808753700627945780183054396,769324606791316120956731110487338481406414955113363517,769323143817813276055797944108642550993417320497690686,93911516579318921503876168609955953927635701348415,769323143817780604959753573252762274637028754418055232,51628672048512487144863295799117099976658828442643187906132033,51628672048512487144863299786882266495887614745467582439241794,51628672048512487144863299786882266487422625250971153717278787,51628647528583833379871776748614750988315265383266642201688132,51628402230521706366369587392842905579847442978595509575628869,51628672048512487144863299786801087331406447154064368747165766,51628672048512486921817732188715723453393747760127214806644807,93911516579318921179357605278351782796370166167624,769323143817780604959753573260019371329578681700202569,93911516579318920530280891135567002180112518232138,769324606791316120955757515202606995762117504648099915,93911695164955581171357118555005358361850636679244,769328991831647473506118348668978294286285456180262989,93912230382840345906391748410461444718637022984270,769323143817780602301784399127501196939189240777160783,93911516579318921179417040909118203856191537559632,769328991296228113665161262414135792505402478747203665,769326799043772119969726686673124846846493052667967570,769327529794590782761756221472857847155496376927008851,769327529794590782761756221463184079415337908706752596,769328991831625682142355450758157909273339220211284053,769328991831680140613342758761470778248598905928562774,93912765600733751353545914074219696540501193013335,769333375801140110362411236435690141147178110981257304,93911516579322909350241647266262703705301567420505,93912765600725111128184396877225776707242355341402,93911516650103635511671668287211562638324540913755,93911516579318920530201636373142931458524896835676,769323143817802384360951346365459980914377079383144541,769323143817802384360626807997507370703821749928343646,769323143817780600972231884796182223113717875641432159,93912765687859329565264009879572634113636658591840,93911516579318920530201641210026801537759006963809,93912765655192222340853917387088671800186910292066,93911516579318920530280883878470309630185236084835,769324606791316120955757515209864092454667431930247268,769323143817813273396205899847596271780647150856452197,769328991296298901038679814020870962788268606978537574,51628623008665410126308892952149515142414466114389207233607784,422939871759003796040749435731576507039316334826687768683953272937,9637101284108526921954269518239017747051504257551915169902,9735180998723943808889203727976637534803103561371665709167,3464741531004912508002461923627850001010009082792924286097699842046064,6302343100719302107995394733515245697624008110687338641521,769327529973176436702929249410706874502691672005294194,769323143817780596983411924025542203967528291349575795,51628721088369794942531530772296201375282459821621485860305012,422944893857329667358424290497447268498403279173900529315867801717,1904751845761871142784129256604379853306346885935778509796271961468451794713131126,422942081642192428163745600604016615527916579154668109049892190327,82161009807935033095733300078096804261813500079281426664077432,673073237361372436522249411694618646164348775877579392445911447673,422942081421453207171814087143671680527518829115030769245634181242,51628402230521340990971143037916238915084898850405033815849083,51628402314331517937554287785634756770518474359138595990943868,51628647528583833290663348777759794498661817978248110437316734,769324606791316120956244332654432989677010962733086847,51628402314331517982155778182290354868770137265738969672595584,51629088887299602755857536775826116271877440105984263657371777,769323143817786050807825899328150098847072987823487106,51628402269434187638748958114678078301909305347056113710020739,93912364187311537090170211706028212777602830841988,422939871391204865502006874208168628189221777174596224499607419013,6302328130921934465925695774755983639861559377748127135878,769333375801140109032858642868953327252250301136386183,6302370035096880017576825534765981647658186928187084388488,769328991296228113664512047014436848677036635893020810,6302331125540261369470396411172510722272738971129222543499,93911516579318921503876158937959101200243598047372,51628672048512487144885082511068839996827859292146871611701389,51628402230519878864798573812582845187928075931195519541590158,6302340103543347453458482549724188277123741341891767318671,6302328130921934465925695206729657986733555625284678727824,6302307178834461662875547901936051294965972332245310257297,6302328130921934465925695206798997137814259727305243113618,6302376021407586497720624630910105896746247957054309546131,6302295201828543736128127308121441011581846664464731224214,51628794681092522868676486945492049444982335194443812795857047,6302295194155570937156104450845999431289378690098647021720,6302382007718293005098977593203183120493135697012354988185,51628672060497167373797075318842616136368551418800711251802267,51628672060497166124819225272265456323959303468517465334757532,51628794684085679158610486420669811692812061801708191732742301,51628794660140435395927893939946498717536482978501378299934879,6302322144611763198212838054257413343950101337928619014304,6302385000873646280575531208123891342203098392962446669985,3464723423825255200034241877295471360517959439173986784386765694318754,51628721088369794942509748048515276062788471224577254189447331,6302295194155437138134749023440387393936674065280302069924,6302325137766581212236518725652459734866635471955395098789,6302343096698700734374237204447145021129568630038452254886,51628524928948237081540295384220686312526425769575273523984554,25962752094399687247816815367076020,51628402230519878864798573812988949009642201290406319667558600,3464723423825255200034241877415273353146384841114734422956654906128585,10004900213916340247960272804755147567906386437722221066442,9612581355454672700220535965804668416899989222443218909387,9539021569493110035019335308501453576086289744578406004940,9931340427954777582759072147451932727092686959857408161997,10004900213916340247960272804755152404200032764191663470798,9637101284108526921954269518239078200131535374867598948561,686227028805173439457486947710863596184847377264257690787189635283,3464723423825255200034242278861362010344938885185085457624900005705941,1904751845761871142784129207564524007010266979210352146206510168588782403147938007,422939871072418847660429916676670084185846168355214119378942703832,2786653349059824030083796574030457809999779292271610813564929770944988610383067354,3464723423825255200034242591142580166285857892374319184262390726539484,3464723423825255200034242591142580166285828178186155992286954332666078,34015270720407723599678511131758448757930926529303754328401071011961551072,3464723423825255200034242546470310374319537181851374274854962844678370,28383014287976490598680514209933953041908956203120925940535227297889007844,34015270720407723599678511131580042793684225512987555579280101202581043430,81960142552402659311290554817284434680197591421265927407417575,340173277405336731780339446974152621621216345320718441978829312704241879267561,232513653047103410984390760435157351876813160822748118835150599685326273853675,422939871072418847660429916679993478812704359645012863850890148076,187012236982919295854602467908187093398498505227166376944543097183481596171557661791828207,3464723423825255200034242591142580166285828178186155992286954601298161,28383014287976490598680514941264656421385956218312239418828081054846859507,232513653047103410984390781392726347931341867625851279929969928623241720477941,51628770128227102338666546854196994540373949378534539317754102,2525685431496448285460685863160,287758586387105632583104761,307104351142046298204027131,6302382007718293005106953285696446274157285304936797321468,3464723423825255200034241877393499270402394766013439254876728897321213,3464723423825255200034241877415277342209892995415369384514673561188606,310727143599617568053803264,51628402230519878864798573813313507177382475517226225203689732,51628794684085678757197072847118595152427557752160918994958626,51628794648155756371370481381139959529119264229378389672474916,51628402290386274933107923749231221795745444912784035691116848,422945697301852833807631943718155220865405107074003320420749818167,301049538270257990450395448,6302382007718293026886353996632325497849643080690175457595,279812878904908067903166835543838964031,2436488466673677744489529850176,310731423983055112666364225,310731423478434250561698114,51628573968797871549570403264346295249854013096151618164111684,2139382857244862179753859856709,297431321127621364546648391,85080734083975371739830841334800857416,769324972166845244374947360596151465391675944702720329,769324972166845244374947360596151465139474365569972554,769324972166845244374947360596152351015535467856017739,769324972166845244374947360596151465463733538740648269,6302295194155437132682254811056104848993805374897880250705,28337549971198377376082,307102579389785553019353427,769328991564038531123750870977805001630395050724047188,33797732176031713474901,302267762221753456221337942,769328625920818780938782575335898884001805224255961431,276876482906941517497284952,308303683645916501410691417,284125610047548080298375514,3763492480381408760679576811867,51629137972066298240822749810159489270327198986727470015068508,28383014287976490598680514941264656421385956238124117226412149866964662621,1904751845761871142784129256643298181566595489930709947236835672109751601713854815,4248752881947676631532667877733,51628794648163794853383250008858364755008741555057499299002728,4120019211990674147220067957097,278653097741580071728566363191365212224970150371692863546084857327008181172586,2545505776506883874185662708075,3464723423825377853563809810322888234607383900760616035663416374081905,15254214270175963456093280316832116,6302295194155258650491433876135149114067064977043035011558,51628402230519878864825826313299141542438724529567443820001782,7009773984761657039256091403536028834354525528902986504419811926863668318350171230886045802956994303105153535]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 201399388026870863815043077084481764300052815147550358102180663373473512230882057565419650945770419164301057026899874812585429244681416375113267376612258999559587222796413589669620875231468494794625129575220213411877328690626403467230185200053864289893364700326169169503715319220694909817440846103421883630709564531097284685361225816730740756648918386357651654625191566401393033934696745665017519068021612141903751581853575786347444731008408071323451964937465681108699812567753309678753136495462625262849748579305667575883977446962364252548320698217319566980334886373499978751096642267597820203495211963837655645897869824996068977906723702948590250081669006147803112470533706387355361363986092175786832923380266296663418517114221695820693665705188607196235599290520970958261681951982749310867835534899404535441224325844434376494622498898818243793916118943688552657992571759355092247169612796231450178738333486307419224333622622822978305965978738919133138456765777004738000657045537426240859537312365832446470106461655544270244497739019527814986459085457752436787733475620016591682903464679577595757441269680242075287320354124480653111831275423970775933557398860009560575542332566796055429841065515924704065971740462645849257255423007921331101188724420357713100196205888347516709724827403466693844346830832273040741840801085609377283912179259010024657238428124571753871903818097620329984394100657468606352845097639173763248076881837986781524468102702302449063263406735259339031845391370384562473842286761896570124403778470110168700595267507662426595215487708346712972269313978085498336818536135185788629562264122148982543641786586361448174947471751725789083368116252722806908511369572192136374255664389992917864062591774227755023786494533209753608149730091786454055968183346932833132844092446864933094981854684768197097342078106311141566889691539420977798279022307383743836903164259711751628407277717609358695184501744280454707792359118956495247760648004278526536367589778164009348505621888633920839592864291210330858647738868974407800828650632149550195593857019329516756969319616221582780995785503555910952185192047823172714990573110860359564057005085422302212960812534628345117893801154230040878525604979287586476694467762334828275126469162549520165021187572508915154821321918749445081016867066342776266115903014771789407232638719303429125048211648022275317003114442444010565882148529540314823650716865070427367773796564156101201978860706518616248803181248236044064369734766374486173011305151427752344107227108116894071320847286234276213643979863136397709070341356137161734304489027563207517747894156716716126114129249969119153831772572187673798495483823797233467694062824103461823136044686501525708463723309982193790268928972941424905221743784361804266708586697825342104750087144533749535101457223055926558428943161142698214027192184754781284274770656323194834341037316350972207576576533880752025151273812370015591392555879830094758846729895507499031012101012566299905743989454821173621026268856187143121989473693173151361454347266552022207437878267872111695248433948488270125527670710342530957724028305136859899003154821954276022156583663304942905620374099666496888242517992259273519386553133277443364460743473894570460231862453896232341433448177478569281730854398393015451905862574887860245484135113575456244614523900385613468091532359980874626863038338966493028101186121364114130474643434646768698299401746629419187123872755238986415245695292510705027267988168072034510733494885306111084813307728216835678129147379008520677437781982440114186652479668672207421515571644439852876401654111311636133036004358710894105)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [28383014287976490598680514941264656421385956178694531089017088004974361135,28383014287976490598680515306729290516968788777401130227228046441134930485,1904751845761871142784129109484807930225617983237419224080148453478136441933052473,769323143817780596983817611832903944588264765557848636,769323143817780596983817611832903944588264765557848639,3783299521305122719464814524995,51628402293379430286296274058884393693201411392701758631590468,6302295201828543736120150641953656503355512485164589791813,769323143817780604959753543542203692971143591661681228,769324972166845244374947360596151464761048848347183695,6302307178834461662877541257112276844699874533043439155793,93912497991788045916078753355918165242512420387412,769323144754460908612310318991846896877708758763190869,51628941800664445994006888681786940428009222187059927053515354,33207904783999414319710,422943688359458553680995721038156202306099370621894230302304516703,3464754695041371113576337311904856916155324603235680787535365934430816,769326433668504356007804495912477582826558258005949025,51628500409022140855200224284387313396238058667743403364858479,51628500409022140855200224284387313396237320797980454982793849,769323143817780596983817611832905272753838072645565135,769328991831625690782337423360111083148085112033524433,6302310171990930122627967776293888975705320022359233805077,51628402230521706411009196725753273793911216306130592541719318,6302322144612521565124333428805232534897973106283839240983,51628623020639859576150630381415549632147996496163598132067098,310731275904538832265820955,51628402230521706366369587392842905579848180848358457957694236,6302379021506544426925324501806243579041716247699605699357,93912765600742391335518516027393571286393015253791,3109815400085126236027799714592,51628868222919553248543422851994958731448778115529676875381537,6302343096698700728927059741737247615252689031951033842474,6302295194155258715834289442970685052537653488121883671366,3464723423825255200034242591142580166285828178186156064353346879732551,769323143817780596983411914082115973434021218423159787,2379065194944471022192826706799877105285509906842115461463996696884477984985037817,6302310171990171777491884292760767057817100366633369877498,6302343096698700707144335960871359871108543390209849834491,51628794648155756237566006866318274231111454885602538347183100,3464749758527012496163968935055914988621379246349918474256811023416318,6302343099623399067136237893597912029727224539439927933951]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 7614622103335946907301732752954679172348704882493247622108176563570648299818721599161470646818434247678270923682434558500104491562889883009640445802935026320052389767697372500072020040596449801710375964209260106210558575967479151790353158042016998994124973619321360676352751919304414213592078542132725128269922599947526233987075902296248233695246125157181646398732350357549676217624816426309027725746059507181877823475188776215014016724772061215891692789044289687678300101569134947169694271501542169820249737600338914668271882456062128562026283625359745831359981538642209838112246711289835873744121998124394726213554735442395395166103444961179398576588106142768903188536713228713756718839582051613452588500072847544026462185983165000178857430004341217977012261025689256707512565569470443994764265603090713116984062888482884986075745117402214973962645533098890291305680821719506433764838543676902980437742027518510859411606899687795555345303440719425070564285430726389732167617272853412501160176402822675329547952409014667151782834524733630056948934095987536382320198410543818302477587261933322567169398471297750737942247887361184744419308055948119980761876702197340708505480338191971239594835434613587719043892902176944207784869537919817850211451847289060142152622423514497009539588345203132166119409068101184211844417496776580091411566293911141254828474637879618914669321632248052456235644392573284645034956277276137465691668651263076968144151772602487623921954823341804320081472282803252094032589539302768622620511628913966504542605847694336690309814345282407243511797358967573041051625026967771209210078011439201165599344140735415147688505296253882205248586520737009125521857896749735216514170075842637456761154225946073488974058243398773902959968371746087580593022654667889512794037026902699136656069731459808479891318311833623064889938034134113285329313069782580114492254785612633560396836471136132650513794406874884702225024856137143550832099311005154045742983139314086212702971728955821925901186439526287468710955536659451799801947885783317799685923422900483176500733456488303850574714897164514061190771557725114601471608955894317339751650753380603071254296610833028041526359762073942820157806578827293580932544615028808991532874143389396404760922522236918618720109044239781639842972401263562155339390611219583467172486182310244627498026394383545991927962228796681296449078886549794948071001854326686916102263177202663207633019008783792060650981704961324668990013661425691099821873962175835071744872429004748174127619882430984388475411560867861976062024356682819554253258855411380694707077219789770334596729767931433530533609296618225101880742511073868847940420849652220140552704108304481644793493289256906028880357855470888165150927072960559935655067107890862963401021565928186627944021994038105131311325937206032596429031922034682687536178023462328616145548206303066727589062273547613432144731521663153473382284262765486271398777311817075287559718351943002728073630136193399999914962706894065580632698315416)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [2075226752785753327049693656097930038092878264656146616504047247081537838695201797,272037975092747905303886856,276875449727126210991504393,2505862675569754654075947465738,36749301304219056880651,24503517949301797123170526361598993,6302310171990930122614010152032737835479601009427739851794,299841940706200692461288468,769328991653219726535636446657993591159284099424992277,304685909207006681148963864,93911918172426841013832815043908566359246208515099,297423793991242603572083743,422942081593164555536221489426337194614690400634212413051334048802,769324972166861586568541538244350880616951465043573795,51628402293379430598604722117853928689085504322923325449059368,1904778991159231082321673622458281076040656794923058548189146422177917967382363184,6302367047423629774837050395862552608273503044502981721185,769328625920818780938782496053322163060026281754377339,1742405241573313085080604090019103802113150,3050424504739119251528302050483,23204334446100956482164211436698842,2832481768008691151386056277212,6302340103543347497015954743520813945490611224862933663074,422942884890436422358356351832241452805162324869652804609301036535,19489302104130283198764605827645065974160983639814928162427623135990938111199365021183]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 793094130909631554267803976802338728182035667077217017088798595772672574878036532963015310679002735384013161333336860204504443976993280503944534492105622644254167278431520668130935775074716967236216193341062360876419016653434175724744435619792820917271966235425189808210427770469047424636429565370584385727436930049363760301993366353633165927508929246968480373132386640910238146471342019741894046479843499887229361133332614184661439372819357133780099107903485868418600774667741410632277333481094416432709752254599441497624049145072737733917820745641226644753575479173107555535858241758147481321533619201910430524981778628743481044791918790978043894800677754182706293077633379811600410870649254260562687670113597524224858791795850812352007062458471878975126071208097644684670837098244722232879317220503006888731312815616514515454256089247042616342785637195372523818865014686857062435952411619375600168153813874878195331033991461614710063954035868716471524421233609966243198608293086747757095091510303618657367573006559949025731762075230409842570414761061547912201255764634943411144376154549199266669427458942042855285051036235505533709214666204852438770589811475540440227361683835578192098509881789431890161380577692130042545630625282475861904272937431212872245897582088676904170698994130429239688714928428799426757784443406388572235810899467762330411074788491425125615382816585643833700035340266066180471370297523585148223305748746196540436814504757267994869172092760191766314303977769314833552748637639336802638939608098426404867687446101372935558688249643123707526773884778719209293657731070461096844217770743272404430205366864405782421062306016689173708112305476130872881010808500959815834211635394155431446742383655886144692557310754928499551763481285157080254878938773505627642885216398651566067892890427300344830437207767603942484529372745670168197000167230520614125904459659416756859209029662041316197997528229642950026394812443306607528846262933638032013401717169497544775413493412042490129261301840279568137238100693006932770641283074222411008214678388991401049387844200087223186868313393569566227906416064321360364101323603427483577054536892422149368132963664964227472092902968045341773380767652561222959626888836133442805310450562502616964555089338854871936438451287275520233577897221349545972143130102107869580191010576409342016637587805472255778549426224306248753457938771060553493168726435982962683991512802120525956146594272876144607109683825884801455630045520100372362509295079854823749890342035501770892767831881459312282097720715378446605125034822544344491765147950231576555196736493201622594248096217321573931456916876316259255284748294911736002234999835922914291961748101791528674815373843394104244484047960230633249608546719553425662409263105271200950797866489758398870932097080140732822228108677452203590967109203909440368618177345701809634)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [769328625920818780938782496053328066018129868810895088,93911516579318921341616882105646684804282383089394,35450833960540160867464940351245923525886619246070076002156226339320676087,769323143817780596983817611841368934082761194279812857,769333376470342137401581522650387582113634576338534139,6302328130921934460481177336063981722400266008396951732110,6302340103543347453450506207758008502112781714100808073118,127827554267762041048381093633294033317270459556837452171353372743808198276104863014469631]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1136018022681585089741198268736539004343992565474839872548528318966169949936129620355579492486771345618194632633117968274781545793375344553678024354392107868053092425378279928081020872217351621733388550333311372612913276421304999092993444189391227512710200806498221000686250332711223262438798165801546505718789400178694812679489634563716957375296521937482674243860494337499126170325171292677777551750349243351249156621985511971764225488909412212265565477649764702490424176329937172097298244200231029842727538301560795172079819877687196712648373617512552470661193118349379044313750630160251478480284894834086918853624186180521574430924470581424739946435918090017118871397919479843399613955802917894299214712464783635578298180412756184256026749617761461631504669682598305104820356937801247293165803000980503412913423340189838090200220304020775052553661360121882782677111831615147254246280151622048895202015833751089157081546952729439374420857918627723995249839871345916017029638014080808864664472164154670001883698450234553850438571225875244319927091390274353569280952725180291639443535380345077439302468587133028262929940552702130886637471301935552530843769031583506495812338183827809257350334845625627110986363009134839197161687123491198558885951053939912685217077728576488288424007598426547735370368852756531054808118021508417718198550460270312962339608442750836576823539800180369185309383444787376723130995139712341912113632985545500047004942753894682644006143690477614118669144840457240857622282611235628479076796520856208392267523584872252441250868056200674579143602056108500091078168319552719829770373675925228327665040961039211353316833574656314327651095887604739160730028252497920971801202515122837511048929628596471087046128148225060098067886134412929819008487266867202034876020456555744716285319793606805337597052751415730768654846711803255242585710109743564869525198635464263068076469458503633611694027627267801874413914232938379631245858065953310715524787068571794175039208504316462863133574403252573067617236996885804299198167717544377211500159099575067599921748355696269834811998679349403115652423177387512005207598055860642772999890539151012220957184010739072664176140054633179056111062395520084504862699563089930046970540737390097335254520324399359225333840352289522316010202381698344631657571009897636397410111184468011627045854648020269566025580695613602975427188134493744763448829508328924506827140078647955938942483033454055418681872118627255579174426953260385317441865884574727311795136392212591632215701258821740557626321757324857414674977603870379859948298115082097960279672299289593239320803180057792551735621150709188413888203767240306685180761484742048481948250445567703205539654342665054412390227646873455952361846856063063023317622087714099699225)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [422940876217955930793391114544242030286902672097840037122708619356,11463889865887444927376247883637568726749167820,2228553225847373309856448692430,11463960644619764482576648265555914534537150675,257532193476997654453535014,93911873592717173891518163465873803552276922777897,6302382007718293005098976943859049741999547526790734168363,51629113431185556913797957286642584663927045103550490979090756,769333741176549439098996208967169157796762167177855303,28383405276323797922857498171909327863742606280505590027900422753109688657,769323143817807831537927149672105251301445217048346962,1742414546169283596416676143470514222940500,6302382017584900955275642042984124604816066835032787140949,51628402278413653520027826847331834478602220390514768699867481,217629966953473944232968539,25680714168521618997598,51628794660140435395927893940433335976399563684617082537001316,3763492480381408793662777606502,3464749758527723660899724776601976883921447207270337709586966201516396,310727142518753657482920301,6302295194155258650491433876204496728810106817297857659249,3464723423825255200034242591142580166285828178186156046338948369793396,3464749758527650074175365034653573094771496548286952949050834521702774,422942081593164555535061687329842601509280897971618464708515086713,51628868240881043709690846290737010326106935007327531457331578,232513653047111641922558408273065462092425393116377674990895401800405638988156,6302298199368401923589412524598614948249828573749636776317,6302310171990796198357443150208732474304634224117122613630,51628524928949333207768293561409388598589122686756353444430213,769323144754460905288104326410358459269652009815654790,6302295194155258650488775420202991941726218296120149230051,51628794669119901455667183397420101583259458418702226350686692,11463971533655505952607479093543352351119917541,276871021986051799087104486,2387028893541549979299991536103,6302343096698700707144335960861456350793557663320263377385,1904766323417269222861769170731199744645927458670975977071826127358637205250589178,28383230021853286368575232784914966592877022316052196987227250389596783103]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 27170997225389769882197803620066558833723657761353352102706577836932614403935473239837506796456576953847421769518056241027893209632092812883277542873317691991668071064770315388564359917103076632766504956859643622004205696711754590940205675249484080231066188819391160106820810766915807563288175466348247172837588874336382897234408108917851970289553358399166042373060663747939003955606336984139346650211569617865141935203384691678407476018985416911080123247691874210826626534772508355661841405885465355506182710518286282131541837915798377426097516905284696123210236760565089152265812512919664791613601372663249247180207818777095932611612366033158173075197018902141202187659061448911826232085308701616494159306068000837488798910222124034559390305771203128625337298144471665509882876507785812397223408127322084498188370032130749632374760966261033571274542115307723260151625658992051469000944870073944557424922146120437104230232010124063135455841563436511130530546976025420272177274682775813834369967784580949697223519171445094464423128248763676674651130299828527179519677351456609897761721786809565173122258708459820275766853736258183190899463066810359453562135586329048314445124118570191699177644165000574454362250777878310555383600799433492476077783875484951728623146695829976724744102577329902730142374651809288036499382539650372315509268080351315563764741702468967641095390809967659531856533865704256554753925443611217830013415741824205576700288785439364054759153731126305288855831098659294774738779769619599885619030225282490378095332128362107240668716100541955150570100308089475045031701109390411270309552738444635673264051911055520095027561656808196760686156334984401075062528394798937892759177288896126652268928949279132181315507979550747402284455983048048487283575799331236180838122561747992125044474783383147420528462454010163656656806327795726396274474553660451013144578666114741050155095506614355992373432505791388573910586087553704111429051638129363191617475075626052996258450782705198254139215242157166758597050968905002875676843643607045330730513412162760152499884021621076813668340460719723967366539538075102850239680490129238137857427214917466570441767189216912619569378104788631843880655009399804490921890212407110671013832632969718587412443879283655609409173760947148458175448337342107466221049882158377624593122292579216407472684519817258242330865972593272786513824733606172439638795724001659823630072270811992368546461083552559725026822670606560313054127867301600787654514546904681345577980760108758134074099468554817807267254308748804934691297960624026260827407967784173217700575324637122732883744384825682844214697094615737947421701430658688762684980715476824362386934501909732411874220534669537262710365609702789854842505255955573500419511582254111262806184269322580648840382526653453009867136544730373323746959058347424821920083447536021580327662520870996127822009448041878098846244369270190067934108149100784545894695688890148249388)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [769323143817780596983493093253855123161689897456059062,51628721121309120405861925497374992833973278432946638229357239,11463808176186391745527051424985453311548474041,93911516579318921179417040909118203856191537562298,93912051976887398373605384931234971792933001642683,93912052031345869360913388244103947052618718921404,11463960644619764482576648265555914534537151165,11463971533655505952607479093543352351119917758,11463938866548281542514986609581038901371617983,93911516671881706994611729949457833324316412101312,93911516650106294697968647644288486722319768896193,769327164419181452695456217772781745740925865934734018,51628672048512487144863299122187089446204574377042638154252996,93911516579318920530201641210174375490348683379397,2823706818830917449916721018947595164228591602770348478998356678796580016669082310,6302331124078224372693941048913565937297023651250900845255,11463971533655505952607479093543352351119917769,6302295194155437132688901519061402244499451321448840577738,93912051976896038355577986884408846538824823882443,769323143817802384360464439774699374421847129629934284,422939871072421845931975880813364667085911827305047712810684138189,11463960644619764482576648265555914534537151182,51628402257461566091929726893931826654076188120131640212341455,6302295194155258688607711837281937246422674542148887790288,93911873570931791654601284766916857737812215349969,6302307178834461690101460812437849524798906560141705102034,422939871783586581687817426875259967153872747724283042965862236883,422939871709999857328075478471470817203213764339522506834182423252,6302316158300521429390917799203456384693640645285518787285,769323143817780601636683563983434915290478498859467478,6302295194155258699500735668387514895689172591246191117016,190000548288287026895897217486025664232855282832315286275701537175566871081002700112905012,769323143817780596983493093287709917060167679553586006,3464723423825255200034242546541095754563715358680693252393566709793625,93911516579320915508129113134930315468715783898046,232513653047111641922558408273065372862222009558971453419829792474169460671428,769333010425730773647537117065749814346348042820469701,28383405305942678989205174852551854006053172527429543068876708969578775551]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 447173284886874302758110947630000959126690252256379751272825449447839204070800140071420358467666936915071154056356324640429975321708725457632008103261230499891094506542584215949082630692545720602023366575877271471527627507968405211158989193968896539100668819425696110029412339498251781683842734887327206425213662233393787921833521449218820342776363885932617243427257697627301247189767804557774718121081756706152272556033927534576562262690718474271322407878822430716570453492605542762695196243711302768613048627052898947643424218319568471330257373305244196854441527741625708434262628636085925069976231506691756730560478864648365101382199125898013110340979516032148894999565759701880045382253102290021351567374406237760588708707065329803538079767818600610260857810321302832828398127208904274447401602476405054870422817996840266582450821632743132415710852603625023645750912741941768757102947394339184837478956386334525476808180359809031525015653736133299478139837771040533164144996507158941132404156567464068821744001132333863231119267833558625334681479937211445942664849474355807447042050957558959397229819873595682104277596668417914258723609460798215291001513969218420719662297343748964222199967250456561613030152091783118840368571830176101762713944751760593683285743933129433117901790861722128099712498153327365417141228595034460537698644331545901257035791952375989941833767680715473589098305918904044885010311138674637558906040276988344858209324974148596825273028705331206804562506068739984011617516603008422468136669028782889761554671328163626011998114697770730823265072572670874023642130997636015724494753150095510845823175683347614633658274376538911893940511090931856285650293921149101747081859861197291722532639698651755560886510016893457273640228529774211731795338808734093578649913983570535004886058698700383835844608686586254158344913669557313526152198006367959845460651814248617495817337659841022316718111745933851955253912913656200161602923419448806290445651253974137909523207060932351514237314215223748675748693062097371602902153628402255839414827537320052994685944659086829081459674680234633368151832921236079476558446359054553909777838710073953517616939999930636801959310334127151516762288469447664434600360700370253733412088818028040388078824070064605633446686398268842041407025972651820037613074409950417927827917308808560896791880700906508118790391674402140879928491183987461731434380113812759221034251203229409219339519940667029097650266717600507438016590871679956459492883999298705138416587630995872874227575271952285734740718536649010802690467110254803234458495502094261981961803794133003978405615120579914510447504712554878732865947580360702927206628461835511077431667452182353199785681926845097358442014233757804362943657046398898888242561472752863127869748016137966051973936251371044992869019334388794406657510730575426190925619384212326608383484506662721124886082121823131318370383461492734033079561056571511011066379734270828625526451259180840)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [93911516579321580122186441228504101645046129116296,769324606791316121621507367646951125611788646661506210,93912810202215507702514185664937641332612569253070,769323510665088125438160708567957051725926653385524431,3723878399419406489252932535504,51628402230519878864804048239057130177162839393245048022713555,51628672048512487144863299786882266494678688925852953264538837,51628402230519878864814937943064303415067152247720284374189294,769323143817780596984061050279049586099660304929801455,422939871709963938002290173597328715112493188943957300554868475120,11463808176186391666284377226093209887939249393,769323143817780596983411517884483593442540500139623666,93911516579318921017098328450319011025509567186174,93911516579318920530290787401736071724177957340422,6302364048786173482963918056920404202428013662906870941009,769323144888265376479288065259573359201352537557189973,51628966287656333172440416722697599461885979060774976819054006,41634798687264506021006481603801558624939978019557923953260930240848610758,8578239702806427349312058583110400147653270764542990884284505783860833038518542678557810737792460,422944491828480681348631893792338734871011402492368344910910473723,25074475142134077692697089364222210101999556786653486102937278598859767570022104286719]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 9435253497561762846099121711296233728803063623405054531585403595931890582385785769342861146538497709879577455728966669445743508419310288722196530737947832315157121752630722107313150291663347130607660534859311590971258204202969378761588388480499954607363206964518904997262449108476150890226918557745012099282257917588363398358755490763064491278982760453999509767758136366172336144362988784519236621569773863901586629927531934927383493764057446548127261474858605793214181218422899817334026666471893408001844615864089713481586608223305769793089526314335562427370456447962690805860224005955300112881219763710883156668423594141324434520577558904922622754693458004478621066059254865327423206618779067329648085314258797295989754888977073412658395113762888266870741834387923273312349846503393330045243154424371327118686865060786663610135988563082603735977258130855169608473120505551220169857085304782641726183776664577008520998232042250576943366808915436247879092931707836951955099297975227069066961961378983724023042151550547421547340866336707448579555722878972401997898788504727118394084024619680450366699465053583359791378821813277871201194618412361799317647420990895070285109379619389669089433471993017565687760339911772564137833344436827345578086380626693102237713845339952235847088233121198384641590719272883906811217583089878612274782380697544405469512791759375529644024841182647729785753923842747608574581445133616918301238977011050222232282967850876396937208340073464550819116724329347773745122861114791597356279034783885683218254286749362660919481216861705893071930598281132446789114232182679873680058786160867870607325543450052806270567765802810585990743731292086133249433218810412150790740697705498148829611024927237024905882615097211956168807537975363528498515743099418186493213511513938851839588013091678699535934206474431412912304825337416080722944875669292938391861557791228384825860570898299917747339349869477049159265365868918387851737672592940484207865624748691019322296436389622799250375920446961695431769265177060730176054959270540945579636898989636347487823715263713451329326116317964769574516653417175266434608487066577885431802540051683887730065464477352492614546296421660266583162585124054164763806657592212626004026176282222088168696712977809976899129519955476797298373702469549338515000294038843208681717677329594306868213882943791989484298032630469814971277297474428676256598825005491969125113182111298804940115733827116310470641515195738963015001564474698429924140400063000279951430404580268733100024474012997350239163963364720566409570519304817354113190264322883127872259778501921827955319488691373418410135603830040960942959901066513614255776642642915986577665873854109354625674727834357411061858822027441771157517822189872069080462600146270351915436302890021676646002016835053716095430234407756)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [51628672048512487144885082511149969634033540154228031442142896,51628623008655179391818337269769010192855577188119180469356269,93911516579318920530201601304258125045267233523438,31436620939409270359819,93911516579318920935968690034236589803823797913356,6302295194155258650488110400477663525122888861567700485901,93911516579321580122127005597737680585224757724942,769323143817780604295139496077730126000520513992050456,769323143817807828879308839389813968431237466135217954,93911516579318920530261076840793222597580378359653,11463808176186391666284377226093209887939250024,6302337113678067969075988422646246943120692603223513909097,769323143817786050806852323860137141579690914904033134,259946060457370807347824511,6302295194155258715834953894590452392122377657589442037637,769323143817780596983411666494107821210067657389524883,769323143817780596983411666494107821264130644127270804,769323143817780596983411666494112544135016672037980053,769323143817780596983411517911078928240212632014669718,769323143817796939842593694819491000733506160618129303,63078620532359523573672500232762551876641485805367421714417561,3464723423825255200034242591153477846309666598803848904690923637852058,19064343256810728379540004089839784010570592405847352746151500012800976243693077153692,769323143817780604959753494018556459440191322088294302,93911516579318920530201601304258179095059831736223,51628696568441140999106816244864673226583560618175538631296929,93911516579318921503876158931907722467336919467943,93912051976878757661327373448449489275335950485458,769323144709859414891043030603635361128148596992264163,28383162621990836900501356659185952420631430524109653288432762240017156095]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 57129909117524311073583399210314218393118043779849808063729604027631892647258089136432034940165236691547890041233334293751125818008859165265494288823853464290232856162249009561465104300555494172985028021725683739862712635681261371950303996263183951977415612873589798054846706486965645401659087354862424286944758987906547184294829606094642126689556519243213313716212646635222001157649530425650133328482689412289076476604010261106262366553099579049977682265108663645909526150948181566258253514886342249348913133701173606519889082162356593505005110011863106317813267183901191768408825729634513644331147955114276509933128871321256868814843519204265700413062380613688720350118139587500656847211520383317788968752558892405481272567596486306637701460074888108921368287353069144242632468788287326072921600639462469183829569805790217842782258451334791717540004212993855037584245720489439313557391152960866546559769299874943286539137429518506609848037288122045950362392581611832986884667243525326859471470683116395579228187168733159144438828025686623567775389064115650785077472156401881950623748394268098997183303809670828412874718089044896081168271543717003861159675082254294318886199217403248778023732770492405766883609893530568352674636177049570649553316957664208797278084135094665805142870352437813040185130809367746816309362665216932629531130059913070389912425034105193022000895173636775197007331985977000823131102047333109381654710366269728745462101213302299121255808795913557149389483524287294771887102473080887421722814099104849871598333783957826495563545462685505147399793972694045608822425994921449481874611256186443877524646431579504100889296912881752992903848365096939889615327548762226821283984478179084239362910786762749502060103009457034638942209040544629549862401722182978919274917907406307622418323856687570082975402969550270915133733362384397133261412710804103709109028097707514901787479169902674035314432550871363104444031607365217621185746271188035421649958697378357165056907046212674892497649502943881776229227945022089987807185874642648311346058551237892147717860292584089396635723004438180819337598062638153621634120440802883881939760995179783911312060793046816942508137946399488221590273249019800749857083274636271831466829828210693946434791743412626896411886131618906466785209505903685479749102771467369594503814124011868061662951488460834174077460853711172793053308297645745963672027095759655698334492452175467638148453444765526071270959393267050579589046811620787931038819494239178029451863332571987433243263038459562469153393461377522043110445783086304442396749939048277734065606886081031830921316043599290004077625223023794369223632366620631979046689536583732394750009835996428570143150117222826897760355272068330625089423779844210630079141758675242904710806975269888571239238306648243920300229836086087203209070532325145777359759605187113284599343772024874891697479250082139962630319502145946252540626543789810024589503177902532482509)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [1399390646507127888950729389532353628752182]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 311 s28 18432 (Replay.Compact.unpack 311 18432 76847777205522154026034663166216707026712535430016933674814159609830129688552842612120229584053289512903779390034555086519012083172677981324761650204168915747690292439762621078182763238833611218585881148799540086484995359779620058959827262253392331942946894483815535004918104763900789459696682870356516991313461193792776554434610221738041796347040495766036414575717089352280344781717131902243489260315038768538484813735862859671231505087661470745303646895593098216389393192331543776516735935324360233309471394960686204478395183903611011798962096859609891297065841955864260457304634775421899311434348851538133585517570169983641170607472336282781741060984417980270703668643105455123951736425774957148781594249990434805558897903496022926703123905780094232399390240650852706832687730244905148364822755429281203883099194157281281251208676650187747027079869137931445830055533948068714063891946918977449136595500095091414800276093951690074746373213202342401241482861424837969195720291332348781748656905441983731069405243529077260818584455694149926293404789960275345578199437238275523771026014681595408685717091011926504904968142748742198017168944380396241224889358315599911516486392892160390145100871594748582388576187152643858176831312806650498777009718135273546775456080945886193494607593565070089501137741159046117988130022804594637330839629725165236516089762658775865134597088768073866486793780239517762310989397050390466068380645420814847249908780389250638580315210016949034002094611784275873804203450773674966287184682370352848865948713186879990956511682870132897493671742153499072333508959323258607441182652872437612837116276526376514341918458594980337656008479173166616822853700497366633710234625615842974942658446334065866077211083189741424448629612490925350524)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284187732612054894979773370549055339239303221760383551501500416 := by
  have h := step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))) 18742
  rw [show get s29 18742 = 231584178528552284187732612054894979773370549055339239303221760383551501500416 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have bit2 : assign z 112 = true := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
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
  have bit8 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 28 = false := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178528552284187732612054894979773370549055339239303221760383551501500416 : Nat).testBit i → i=40 ∨ i=44 ∨ i=56 ∨ i=112 ∨ i=157 ∨ i=169 ∨ i=183 ∨ i=192 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284187732612054894979773370549055339239303221760383551501500416 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284187732612054894979773370549055339239303221760383551501500416 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284187732612054894979773370549055339239303221760383551501500416 : Nat).testBit i.val → i.val=40 ∨ i.val=44 ∨ i.val=56 ∨ i.val=112 ∨ i.val=157 ∨ i.val=169 ∨ i.val=183 ∨ i.val=192 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
