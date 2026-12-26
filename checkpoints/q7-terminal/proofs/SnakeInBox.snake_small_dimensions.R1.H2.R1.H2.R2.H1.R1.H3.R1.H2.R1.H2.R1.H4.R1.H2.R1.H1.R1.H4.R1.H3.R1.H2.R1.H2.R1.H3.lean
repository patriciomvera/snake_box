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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275109379))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827)))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 7147429601283)))))) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 81922811273347) (leaf 108311090339971))))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 1105927) (leaf 39033266823171)) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 1122313) (leaf 79791760605869319544422404)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701))))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (leaf 7379382255801213173892) (leaf 1138699)) (.fork (leaf 41232558546947) (.fork (leaf 41232692764675) (leaf 41233498071043)))))) (.fork (.fork (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 86321394720901))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 95118293049477)))) (.fork (.fork (leaf 112710479093893) (leaf 112711552966797)) (.fork (leaf 7527046280383705464964) (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842271574514024582) (leaf 1187857))) (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 88520417992841) (leaf 6493974569610265067656))))) (.fork (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)))) (.fork (.fork (leaf 1204243) (leaf 12645793161219)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 83023128322179)))))) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 116008477155459)) (.fork (leaf 85222285795459) (leaf 116008611373187))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 29138736029715))))) (.fork (.fork (.fork (leaf 29139004465171) (leaf 46732801122323)) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 46732801155093)))) (.fork (.fork (leaf 29139004465157) (leaf 46732801187861)) (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86321931657363) (leaf 99516071190675)) (.fork (leaf 117108257235091) (leaf 99516339626131))) (.fork (.fork (leaf 117108525670547) (leaf 117110136283283)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117108525670533)))) (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 1237015) (.fork (leaf 47830836387863) (leaf 84023517546404981246148614)))))) (.fork (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 100615582834835)) (.fork (leaf 118207768879251) (leaf 100615985504407))) (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118208171532435) (.fork (leaf 118209782145171) (leaf 118209782210711))))) (.fork (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 48929945346069) (.fork (leaf 48930482233365) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119307280507017) (leaf 119307280490633)) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 1269787))))) (.fork (.fork (.fork (leaf 32437673631771) (leaf 50031738724379)) (.fork (leaf 32437673615379) (.fork (leaf 50031738740763) (leaf 85232590831888008332066826)))) (.fork (.fork (leaf 85232590957988797898440714) (leaf 87421711769747)) (.fork (leaf 102815008792731) (.fork (leaf 120407194837147) (leaf 102814874558611)))))) (.fork (.fork (.fork (.fork (leaf 120407060603027) (leaf 120409073885339)) (.fork (leaf 102815008776339) (leaf 120409073901723))) (.fork (.fork (leaf 120409073868947) (leaf 8043618172539877081226)) (.fork (leaf 1286173) (.fork (leaf 51129237069845) (leaf 103914386186389))))) (.fork (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 88521223348365) (leaf 103914654638229)))) (.fork (.fork (leaf 103914654638221) (leaf 121508719763613)) (.fork (leaf 103914386137229) (.fork (leaf 121506572181645) (leaf 121508719730829)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428)) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724))) (.fork (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)) (.fork (leaf 1302559) (.fork (leaf 52229017165851) (leaf 52229017165839))))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 86440483642843358226989070)) (.fork (leaf 86441664369572614550798358) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122606218043535) (.fork (leaf 122608365592727) (leaf 122608365592719)))))) (.fork (.fork (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))) (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (.fork (leaf 35736342749213) (leaf 35736342749209))))) (.fork (.fork (.fork (leaf 35736342749201) (leaf 53330676293663)) (.fork (leaf 35736342732825) (.fork (leaf 35736342700049) (leaf 53330676293657)))) (.fork (.fork (leaf 88521357631641) (leaf 88521357631633)) (.fork (leaf 123705863954589) (.fork (leaf 123705863954585) (leaf 123705863954577)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 88521223381137) (leaf 123705863938201)) (.fork (leaf 123705863938193) (leaf 123705863905425))) (.fork (.fork (leaf 1335331) (leaf 23641983311875)) (.fork (leaf 94019318472835) (.fork (leaf 94019452690563) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 29140078338083) (.fork (leaf 55528357404707) (leaf 55528894275619)))) (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 55528357404677) (.fork (leaf 55528894275589) (leaf 95119098552483)))))) (.fork (.fork (.fork (.fork (leaf 99517145063587) (leaf 125905424130211)) (.fork (leaf 99517413499043) (leaf 125906229436579))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))))) (.fork (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229436549) (.fork (leaf 8412526040113556504708) (leaf 1368103)))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 96218610196643) (.fork (leaf 100616656707747) (leaf 127004935774371)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 100617059377319) (leaf 127005338443943)) (.fork (leaf 127005875314855) (leaf 100617059360931))) (.fork (.fork (leaf 127005338427555) (leaf 127005875298467)) (.fork (leaf 127005875364007) (.fork (leaf 97318121824421) (leaf 101716168335525))))) (.fork (.fork (.fork (leaf 92919941079177) (leaf 97318121824393)) (.fork (leaf 128104984289447) (.fork (leaf 128105521160359) (leaf 101716705222821)))) (.fork (.fork (leaf 97318121808009) (leaf 128104984289445)) (.fork (leaf 101716168319113) (.fork (leaf 128105521160357) (leaf 128104447385737)))))) (.fork (.fork (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560081976655523119240) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 32438613270563))))) (.fork (.fork (.fork (leaf 58827831877675) (leaf 32438747488291)) (.fork (leaf 102816082665643) (.fork (leaf 102815948431523) (leaf 129205167038635)))) (.fork (.fork (leaf 102816082649251) (leaf 129205167055019)) (.fork (leaf 129205167022243) (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266)) (.fork (leaf 1417261) (leaf 26941055131685))) (.fork (.fork (leaf 59926672416811) (leaf 24741897609229)) (.fork (leaf 59926403964965) (.fork (leaf 33538393350181) (leaf 59926672416805))))) (.fork (.fork (.fork (leaf 59926403915789) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 130304007577771)) (.fork (leaf 103915460059301) (.fork (leaf 95119232770189) (leaf 130303739125925)))))) (.fork (.fork (.fork (.fork (leaf 130303739125901) (leaf 103915460010125)) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540))) (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (.fork (leaf 61026184060971) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131403519221931) (leaf 131403384971431)))) (.fork (.fork (leaf 131403384971407) (leaf 105015105872015)) (.fork (leaf 7010555477762724118670) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (leaf 1450033))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 35737416622097) (.fork (leaf 35737416605713) (leaf 97318524526737))))) (.fork (.fork (.fork (leaf 132503030849709) (leaf 97318524493969)) (.fork (leaf 132503030849705) (.fork (leaf 132503030849681) (leaf 97318390276241)))) (.fork (.fork (leaf 132503030833321) (leaf 132503030833297)) (.fork (leaf 132503030800529) (.fork (leaf 63225610018867) (leaf 63225878454323)))))) (.fork (.fork (.fork (.fork (leaf 63225475784739) (leaf 63225475784723)) (.fork (leaf 63225878470707) (leaf 63225878437923))) (.fork (.fork (leaf 63225878437907) (leaf 133602945179827)) (.fork (leaf 133603213615283) (.fork (leaf 133602810945699) (leaf 133602810945683))))) (.fork (.fork (.fork (leaf 133603213631667) (leaf 133602945163427)) (.fork (leaf 133602945163411) (.fork (leaf 133603213598883) (leaf 133603213598867)))) (.fork (.fork (leaf 1482805) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 103915996881045) (leaf 134702859460773))) (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012))))) (.fork (.fork (.fork (leaf 9002857885867424645268) (leaf 1499191)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 105015777091735)))) (.fork (.fork (leaf 101717107859607) (leaf 135802102669463)) (.fork (leaf 100617327796375) (.fork (leaf 105015642742935) (leaf 7010591510958326464662)))))) (.fork (.fork (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))) (.fork (.fork (leaf 9076653868811560468630) (leaf 101717107974313)) (.fork (leaf 101717107974297) (.fork (leaf 136901614297269) (leaf 101717107875993))))) (.fork (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 101716973658265) (.fork (leaf 136901614280873) (leaf 136901614280857)))) (.fork (.fork (leaf 136901614182553) (leaf 1531963)) (.fork (leaf 94902964506261946789871642) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)) (.fork (leaf 105016045559979) (leaf 105016045559963))) (.fork (.fork (leaf 138001528627387) (leaf 105015911276699)) (.fork (leaf 105015911211163) (.fork (leaf 138001528610971) (leaf 102816351084699))))) (.fork (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)))) (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 35738222026805) (.fork (leaf 35738222026797) (leaf 68723839311931)))))) (.fork (.fork (.fork (.fork (leaf 33539064504365) (leaf 33539064504349)) (.fork (leaf 68723570860085) (.fork (leaf 33539064438813) (leaf 68723570860077)))) (.fork (.fork (leaf 35738221977645) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))))) (.fork (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570810909) (.fork (leaf 68723570745373) (leaf 103916399665325)))) (.fork (.fork (leaf 103916399665309) (leaf 139100906021045)) (.fork (leaf 103916399599773) (.fork (leaf 139100906021037) (leaf 139100906021021)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 139100905971869)) (.fork (leaf 139100905906333) (leaf 9298023808194401697964))) (.fork (.fork (leaf 1564735) (leaf 35738356244527)) (.fork (leaf 35738356244511) (.fork (leaf 69823350956091) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 34638576148527) (.fork (leaf 34638576082975) (leaf 69823216705583)))) (.fork (.fork (leaf 69823216705567) (leaf 69823216607263)) (.fork (leaf 105015911309487) (.fork (leaf 105015911309471) (leaf 140200551866551)))))) (.fork (.fork (.fork (.fork (leaf 105015911243935) (leaf 140200551866527)) (.fork (leaf 105015642808479) (leaf 140200551833775))) (.fork (.fork (leaf 140200551833759) (leaf 9371810785588751483038)) (.fork (leaf 35738356162593) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712))))) (.fork (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (.fork (leaf 96718788228420168508112928) (leaf 1613893)))) (.fork (.fork (leaf 55530505150469) (leaf 97926090784102505085681668)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 117111747322053) (leaf 125907840344261)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (.fork (leaf 125908377247941) (leaf 125907840311429)) (.fork (leaf 125908377182341) (.fork (leaf 7822338331541218279556) (leaf 8412670170696942895236))))) (.fork (.fork (.fork (leaf 8412670172895966150788) (leaf 70)) (.fork (leaf 198) (.fork (leaf 5302198343) (leaf 5839069255)))) (.fork (.fork (leaf 4899528711) (leaf 6912860231)) (.fork (leaf 6912925767) (.fork (leaf 5839052807) (leaf 6912794631)))))) (.fork (.fork (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (leaf 15503794375))) (.fork (.fork (leaf 13490512007) (leaf 14430101703)) (.fork (leaf 15503843527) (.fork (leaf 15503909063) (leaf 14430036103))))) (.fork (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (.fork (leaf 57729259987013) (leaf 40136939708425)))) (.fork (.fork (leaf 44535120453641) (leaf 57730333745223)) (.fork (leaf 114912455614661) (.fork (leaf 119310502125765) (leaf 128106595147973)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 110514274869385) (leaf 128107668906183)) (.fork (leaf 119310502125705) (leaf 128106595147913))) (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (.fork (leaf 5302231115) (leaf 7181279307))))) (.fork (.fork (.fork (leaf 5167996939) (leaf 6107553867)) (.fork (leaf 7181393995) (.fork (leaf 6107521035) (leaf 7181262859)))) (.fork (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)) (.fork (leaf 14698520779) (.fork (leaf 15772262603) (leaf 13758980235)))))) (.fork (.fork (.fork (.fork (leaf 15772278987) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (.fork (leaf 70730204155725631133859978) (leaf 1679437)) (.fork (leaf 51132727140427) (.fork (leaf 44535388921869) (leaf 51132458688581))))) (.fork (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 59928551710733) (.fork (leaf 114912724082885) (leaf 121509793849541)))) (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (.fork (leaf 121509793849485) (leaf 130305886871693)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8707854109071898083468) (leaf 1695823)) (.fork (leaf 44535523139655) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 114912858300615) (.fork (leaf 122609439695047) (leaf 131405532717255))))) (.fork (.fork (.fork (leaf 113813078204559) (leaf 1712209)) (.fork (leaf 101553901350691461298487368) (.fork (leaf 123709085556937) (leaf 132505178579145)))) (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (.fork (leaf 132506252353737) (leaf 123709085524113)))))) (.fork (.fork (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 1728595) (.fork (leaf 63228026200147) (leaf 133605092925651)))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (.fork (leaf 133605092909203) (leaf 133605361344659))))) (.fork (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 48933972369429) (.fork (leaf 51133264076869) (leaf 51133264076821)))) (.fork (.fork (leaf 48933972254741) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 117112149942421)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))) (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 52232775721031) (.fork (leaf 119311441748167) (leaf 135804250415303))))) (.fork (.fork (.fork (leaf 119311441649815) (leaf 122609976533143)) (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 66526426882133)))) (.fork (.fork (leaf 66526963769431) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 66526963769417)))))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043033))))) (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 9150562459341049888920)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 51133398212635) (leaf 52232909840411))) (.fork (.fork (leaf 120410684874907) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (.fork (leaf 68725987057755) (leaf 68725718605909))))) (.fork (.fork (.fork (leaf 68725718605853) (leaf 68725718556749)) (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 105180088500219139439820828)))) (.fork (.fork (leaf 123709890978005) (leaf 139103322218715)) (.fork (leaf 123709890977949) (.fork (leaf 139103053766869) (leaf 121510733455517)))))) (.fork (.fork (.fork (.fork (leaf 139103053766813) (leaf 123709890928845)) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))))) (.fork (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 69825498701855) (.fork (leaf 69825364451359) (leaf 69825364418591)))) (.fork (.fork (leaf 105784551419033653416149022) (leaf 123710025195735)) (.fork (leaf 140202833862875) (.fork (leaf 123710025195679) (leaf 123710025162911)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699612319)) (.fork (leaf 9371950412022486253726) (leaf 1843297))) (.fork (.fork (leaf 53332690051161) (leaf 53332690051105)) (.fork (leaf 53332690018337) (.fork (leaf 53332555800609) (leaf 141302345490649))))) (.fork (.fork (.fork (leaf 141302345490641) (leaf 141302345490593)) (.fork (leaf 141302345474209) (.fork (leaf 141302345441441) (leaf 141302345375905)))) (.fork (.fork (leaf 8302034753247350751392) (leaf 1859683)) (.fork (leaf 63229100073059) (.fork (leaf 133606166798563) (leaf 133606435234019)))))) (.fork (.fork (.fork (.fork (leaf 133606032564387) (leaf 133606435250403)) (.fork (leaf 133606166782115) (leaf 133606435217571))) (.fork (.fork (leaf 1876069) (leaf 59930430971973)) (.fork (leaf 59930430971941) (.fork (leaf 57731139018789) (leaf 107598678076773038304280612))))) (.fork (.fork (.fork (leaf 107598678076771388835266596) (leaf 130307497681061)) (.fork (leaf 134706081079461) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 1892455)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 61029942616135)) (.fork (leaf 57731273252903) (leaf 131407277777095))) (.fork (.fork (leaf 135805324288199) (leaf 128108608413863)) (.fork (leaf 131407143526599) (.fork (leaf 135805726941383) (leaf 131407143297191))))) (.fork (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 66527500755045) (.fork (leaf 66527500738633) (leaf 108807456308923179341512744)))) (.fork (.fork (leaf 108807751488355205487591464) (leaf 132506789404901)) (.fork (leaf 136904835916005) (.fork (leaf 128108608659625) (leaf 132506789404841)))))) (.fork (.fork (.fork (.fork (leaf 136904835915945) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803241) (leaf 132506789159081))))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 9150666052579048063176)) (.fork (leaf 1925227) (.fork (leaf 61030211084363) (leaf 59930564976683)))) (.fork (.fork (leaf 61030076604459) (leaf 131407546245323)) (.fork (leaf 138004616011979) (.fork (leaf 130307900137643) (leaf 131407411765419)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 129207851638955) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 68726792478821))) (.fork (.fork (leaf 59930565189677) (leaf 68726792478765)) (.fork (leaf 68726792429645) (.fork (leaf 68726792429613) (leaf 59930162339885))))) (.fork (.fork (.fork (leaf 68726792233005) (leaf 132507057873125)) (.fork (leaf 132507057873069) (.fork (leaf 139104127639781) (leaf 130307900350637)))) (.fork (.fork (leaf 139104127639725) (leaf 139104396091621)) (.fork (leaf 132507057823949) (.fork (leaf 132507057627309) (leaf 139104127590605)))))) (.fork (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 9298240007368015970476))) (.fork (.fork (leaf 9298226494919463764140) (leaf 1957999)) (.fork (leaf 69826438324271) (.fork (leaf 69826438291503) (leaf 110621361578709332567834702))))) (.fork (.fork (.fork (leaf 110620845065368920025317422) (leaf 132507192090855)) (.fork (leaf 132507192090799) (.fork (leaf 140203907735783) (leaf 132507192058031)))) (.fork (.fork (leaf 140203907735727) (leaf 140203773485231)) (.fork (leaf 140203773452463) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9372026984762365821102) (leaf 9372026984762097385646)) (.fork (leaf 141303419363565) (leaf 141303419363537))) (.fork (.fork (leaf 141303419363505) (leaf 141303419347177)) (.fork (leaf 8892402629997261095088) (.fork (leaf 114) (leaf 242))))) (.fork (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679219) (.fork (leaf 8255365235) (leaf 7986896995)))) (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (.fork (leaf 8255332403) (leaf 7718330419)))))) (.fork (.fork (.fork (.fork (leaf 7718199347) (leaf 916112505662633731795905560626)) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (.fork (leaf 16846348531) (leaf 16577880291))))) (.fork (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (.fork (leaf 16846315731) (leaf 16846315699)))) (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (.fork (leaf 75566940623010503428030642) (leaf 2007157)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (.fork (leaf 64329148571733) (leaf 64329148571701))))) (.fork (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (.fork (leaf 136905641320661) (leaf 136905641320629)))) (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 139104664576181) (.fork (leaf 134706483732693) (leaf 134706483732661)))))) (.fork (.fork (.fork (.fork (leaf 134706483601589) (leaf 9298276040562678857908)) (.fork (leaf 2023543) (leaf 69827109511283))) (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 69826975260759) (.fork (leaf 136905775538407) (leaf 136905775538391))))) (.fork (.fork (.fork (leaf 136905775538359) (leaf 140204310421735)) (.fork (leaf 140204310421687) (.fork (leaf 135805995376823) (leaf 135805995245751)))) (.fork (.fork (leaf 2039929) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 141303956185273)) (.fork (leaf 141303956054201) (leaf 9187586568371679461560))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 69827243696219))))) (.fork (.fork (.fork (leaf 69827243696187) (leaf 67627683504187)) (.fork (leaf 67627683373115) (.fork (leaf 139105067229419) (leaf 139105067229403)))) (.fork (.fork (leaf 139105067229371) (leaf 140204578857147)) (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 2072701)))))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224522429)) (.fork (leaf 9335178535360133824700) (.fork (leaf 2089087) (leaf 115457138711704186634747998))))) (.fork (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)))) (.fork (.fork (leaf 9408965512754617893054) (leaf 2105473)) (.fork (leaf 70927023841401) (.fork (leaf 70927023841345) (leaf 70927023808609)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023808577) (leaf 70926889590881)) (.fork (leaf 70926889590849) (leaf 70926620958785))) (.fork (.fork (leaf 141304359002353) (leaf 141304359002337)) (.fork (leaf 141304358969585) (.fork (leaf 141304358969569) (leaf 141304358904033))))) (.fork (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224686305) (.fork (leaf 141303956250849) (leaf 9482770506747171700928)))) (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (.fork (leaf 3227907) (leaf 3252619)))))) (.fork (.fork (.fork (.fork (leaf 3260675) (leaf 3285391)) (.fork (leaf 3326211) (leaf 3350935))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (.fork (leaf 3514795) (leaf 3547567))))) (.fork (.fork (.fork (leaf 3383707) (leaf 3326217)) (.fork (leaf 3244303) (.fork (leaf 3457297) (leaf 3178773)))) (.fork (.fork (leaf 3195157) (leaf 3211543)) (.fork (leaf 3277079) (.fork (leaf 3408153) (leaf 3424537)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3195163) (leaf 3244315))) (.fork (.fork (leaf 3277083) (leaf 3326235)) (.fork (leaf 3359007) (.fork (leaf 3326247) (leaf 3375405))))) (.fork (.fork (.fork (leaf 3391789) (leaf 3457325)) (.fork (leaf 3359023) (.fork (leaf 3457327) (leaf 3375413)))) (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (.fork (leaf 3506485) (leaf 3522869)))))) (.fork (.fork (.fork (.fork (leaf 3359031) (leaf 3359035)) (.fork (leaf 3391803) (leaf 3440955))) (.fork (.fork (leaf 3522875) (leaf 3350935)) (.fork (leaf 3375425) (.fork (leaf 3408193) (leaf 3440961))))) (.fork (.fork (.fork (leaf 3473729) (leaf 3522881)) (.fork (leaf 3547567) (.fork (leaf 3178821) (leaf 3342661)))) (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (.fork (leaf 3260743) (leaf 3293511)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363))) (.fork (.fork (leaf 3260747) (leaf 3342667)) (.fork (leaf 3211601) (.fork (leaf 3391829) (leaf 3424597))))) (.fork (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3178841) (.fork (leaf 3227993) (leaf 3178845)))) (.fork (.fork (leaf 3195229) (leaf 3244381)) (.fork (leaf 3277149) (.fork (leaf 3211615) (leaf 3244383)))))) (.fork (.fork (.fork (.fork (leaf 3277151) (leaf 3293535)) (.fork (leaf 3318163) (leaf 3342687))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (.fork (leaf 3178857) (leaf 3211625))))) (.fork (.fork (.fork (leaf 3228009) (leaf 3309929)) (.fork (leaf 3342697) (.fork (leaf 3211631) (leaf 3244399)))) (.fork (.fork (leaf 3285391) (leaf 3309935)) (.fork (leaf 3342703) (.fork (leaf 3482023) (leaf 3359091)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (leaf 3424633))) (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3506553) (.fork (leaf 3539321) (leaf 3187075))))) (.fork (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021)))) (.fork (.fork (leaf 3473789) (leaf 3539325)) (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255)))))) (.fork (.fork (.fork (.fork (leaf 3441023) (leaf 3473791)) (.fork (leaf 3539327) (.fork (leaf 67) (leaf 195)))) (.fork (.fork (leaf 90119) (leaf 1138695)) (.fork (leaf 1105931) (.fork (leaf 1138823) (leaf 9663807495))))) (.fork (.fork (.fork (leaf 9664782352) (leaf 10200743943)) (.fork (leaf 10201653272) (.fork (leaf 10603446279) (leaf 10604306462)))) (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12080021511) (.fork (leaf 12080701492) (leaf 12482723847)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12483354682) (leaf 12885426183)) (.fork (leaf 12886007872) (leaf 647175))) (.fork (.fork (leaf 1695751) (leaf 1105999)) (.fork (leaf 1695879) (.fork (leaf 14227767303) (leaf 14228185172))))) (.fork (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16107044871) (.fork (leaf 16107233392) (leaf 16643981319)))) (.fork (.fork (leaf 16644104312) (leaf 16912449543)) (.fork (leaf 16912539772) (.fork (leaf 17046683655) (leaf 17046757502)))))) (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (.fork (leaf 10603446283) (leaf 10604339230)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))))) (.fork (.fork (.fork (leaf 12080734260) (leaf 12482723851)) (.fork (leaf 12483387450) (.fork (leaf 12885426187) (leaf 12886040640)))) (.fork (.fork (leaf 647179) (leaf 1695755)) (.fork (leaf 1138767) (.fork (leaf 1695883) (leaf 14227767307)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14228217940) (leaf 15301640203)) (.fork (leaf 15301959780) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 16912449547) (leaf 16912572540))))) (.fork (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (.fork (leaf 86871082516496) (leaf 95667175669776)))) (.fork (.fork (leaf 98965710602256) (leaf 102264245534736)) (.fork (leaf 105562780467216) (.fork (leaf 9664323600) (leaf 13892714512)))))) (.fork (.fork (.fork (.fork (leaf 116557896908816) (leaf 125353990062096)) (.fork (leaf 131951059927056) (leaf 136349106503696))) (.fork (.fork (leaf 138548129792016) (leaf 139647641436176)) (.fork (leaf 86871619387416) (.fork (leaf 95667712540696) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 102264782405656) (leaf 105563317338136)) (.fork (leaf 10201194520) (.fork (leaf 13892780056) (leaf 116558433779736)))) (.fork (.fork (leaf 125354526933016) (leaf 131951596797976)) (.fork (leaf 136349643374616) (.fork (leaf 138548666662936) (leaf 139648178307096)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95668115193886) (leaf 98966650126366)) (.fork (leaf 102265185058846) (leaf 105563719991326))) (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (.fork (leaf 125354929586206) (leaf 131951999451166))))) (.fork (.fork (.fork (leaf 136350046027806) (leaf 138549069316126)) (.fork (leaf 139648580960286) (.fork (leaf 98967723868206) (leaf 102266258800686)))) (.fork (.fork (leaf 105564793733166) (leaf 11677589550)) (.fork (leaf 13892960302) (.fork (leaf 116559910174766) (leaf 125356003328046)))))) (.fork (.fork (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 138550143057966) (leaf 139649654702126))) (.fork (.fork (leaf 102266661453876) (leaf 105565196386356)) (.fork (leaf 12080242740) (.fork (leaf 13893009460) (leaf 116560312827956))))) (.fork (.fork (.fork (leaf 125356405981236) (leaf 131953475846196)) (.fork (leaf 136351522422836) (.fork (leaf 138550545711156) (leaf 139650057355316)))) (.fork (.fork (leaf 105565599039546) (leaf 12482895930)) (.fork (leaf 13893058618) (.fork (leaf 116560715481146) (leaf 125356808634426)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131953878499386) (leaf 136351925076026)) (.fork (leaf 138550948364346) (leaf 139650460008506))) (.fork (.fork (leaf 12885549120) (leaf 13893107776)) (.fork (leaf 116561118134336) (.fork (leaf 125357211287616) (leaf 131954281152576))))) (.fork (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 139650862661696) (.fork (leaf 14227767375) (leaf 14228774996)))) (.fork (.fork (leaf 15301640271) (leaf 15302516836)) (.fork (leaf 16107044943) (.fork (leaf 16107823216) (leaf 16643981391)))))) (.fork (.fork (.fork (.fork (leaf 16644694136) (leaf 16912449615)) (.fork (leaf 16913129596) (.fork (leaf 17046683727) (leaf 17047347326)))) (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 33] (by decide)),⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩,⟨⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.sepC 3 (by decide)),(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.sepC 4 (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 21] (by decide)),⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [1, 13, 37] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),⟨(m.upC 7 1 [6, 3, 15] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 0 [9, 12, 0] (by decide)),⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 25] (by decide)),⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [1, 25, 41] (by decide)),⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 1] (by decide)),⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 42] (by decide)),⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [10, 9, 43] (by decide)),⟨(m.upC 11 0 [9, 15, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [9, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩,⟨⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 28] (by decide)),⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 1 [13, 8, 44] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩,⟨(m.sepC 13 (by decide)),⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.upC 13 1 [12, 9, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [12, 5, 29] (by decide)),(m.upC 13 1 [12, 5, 45] (by decide))⟩,⟨(m.upC 13 1 [12, 29, 45] (by decide)),⟨(m.upC 13 1 [15, 9, 5] (by decide)),(m.upC 13 1 [15, 9, 29] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 1 [15, 5, 29] (by decide)),(m.upC 13 1 [15, 29, 45] (by decide))⟩,⟨(m.upC 13 1 [9, 5, 29] (by decide)),⟨(m.upC 13 1 [9, 5, 45] (by decide)),(m.upC 13 1 [5, 29, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [15, 6, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 6, 46] (by decide)),⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.upC 14 1 [6, 30, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 31] (by decide)),⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 47] (by decide)),⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩,⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 21, 25] (by decide)),⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 1, 49] (by decide)),⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 49] (by decide)),⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩,⟨⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),⟨(m.upC 19 1 [18, 17, 23] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 23, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 23, 51] (by decide)),⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [17, 23, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 1 [17, 23, 3] (by decide)),(m.upC 19 1 [17, 23, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 27, 3] (by decide)),⟨(m.upC 19 1 [17, 27, 51] (by decide)),(m.upC 19 1 [17, 3, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 17] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩,⟨(m.upC 21 0 [20, 17, 53] (by decide)),⟨(m.upC 21 0 [23, 17, 29] (by decide)),(m.upC 21 0 [23, 17, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 29] (by decide)),⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.upC 22 1 [18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 7] (by decide)),⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 7, 55] (by decide)),⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 28, 56] (by decide)),⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 8, 56] (by decide)),⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩,⟨⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.upC 26 1 [27, 30, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 26 1 [27, 18, 10] (by decide)),(m.upC 26 1 [27, 10, 58] (by decide))⟩,⟨(m.upC 26 1 [24, 18, 10] (by decide)),⟨(m.upC 26 1 [30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 11] (by decide)),⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.upC 28 1 [29, 30, 20] (by decide)),(m.upC 28 1 [29, 30, 12] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [29, 30, 60] (by decide)),(m.upC 28 1 [30, 24, 12] (by decide))⟩,⟨(m.upC 28 1 [30, 20, 12] (by decide)),⟨(m.upC 28 1 [30, 12, 60] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 31, 25] (by decide)),⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 61] (by decide)),⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [31, 25, 21] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 13] (by decide)),⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 13, 61] (by decide)),⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 13] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 21, 13] (by decide)),⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [28, 13, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 29 1 [25, 21, 13] (by decide)),(m.upC 29 1 [25, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [21, 13, 61] (by decide)),(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))⟩⟩,⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 14] (by decide)),⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 22] (by decide)),⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 22] (by decide)),⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩,⟨(m.upC 31 0 [30, 23, 15] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩,⟨⟨(m.upC 33 0 [37, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [35, 37, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 38] (by decide)),(m.upC 34 0 [35, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [38, 50] (by decide))⟩,⟨(m.upC 34 0 [42, 50] (by decide)),⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),⟨(m.upC 36 0 [37, 38] (by decide)),(m.upC 36 0 [37, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 0 [37, 4] (by decide)),(m.upC 36 0 [38, 44] (by decide))⟩,⟨(m.upC 36 0 [44, 52] (by decide)),⟨(m.upC 36 0 [44, 4] (by decide)),(m.upC 36 0 [52, 4] (by decide))⟩⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩,⟨(m.upC 37 0 [36, 39, 45] (by decide)),⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 53, 5] (by decide)),⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)),⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 55, 7] (by decide)),⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.sepC 40 (by decide)),⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.upC 41 0 [40, 43, 9] (by decide)),⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 59] (by decide)),⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [41, 61, 13] (by decide)),⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 13] (by decide)),⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 13] (by decide)),⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩,⟨(m.upC 47 0 [46, 43, 15] (by decide)),⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.upC 47 1 [46, 43, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [46, 39, 63] (by decide)),(m.upC 47 1 [46, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [45, 63, 15] (by decide)),⟨(m.upC 47 1 [43, 63, 15] (by decide)),(m.upC 47 1 [39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.sepC 48 (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩,⟨⟨(m.sepC 49 (by decide)),(m.upC 49 0 [51, 53, 33] (by decide))⟩,⟨(m.upC 49 0 [51, 53, 17] (by decide)),⟨(m.upC 49 0 [51, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩,⟨(m.upC 49 1 [53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 50 0 [51, 48, 34] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩,⟨(m.sepC 52 (by decide)),⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 60, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [54, 63, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 63, 23] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 25] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩⟩,⟨⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩,⟨(m.upC 59 1 [63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 61 0 [60, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 55] (by decide)),⟨(m.upC 63 1 [62, 59, 47] (by decide)),(m.upC 63 1 [62, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.upC 63 1 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 1 [61, 55, 47] (by decide)),⟨(m.upC 63 1 [59, 55, 47] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 6 (by decide)),(m.bitC 3 5 (by decide))⟩,⟨(m.bitC 6 2 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 9 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 9 1 (by decide)),(m.bitC 10 1 (by decide))⟩,⟨(m.bitC 10 3 (by decide)),⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 1 (by decide)),(m.bitC 12 2 (by decide))⟩⟩,⟨⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),⟨(m.bitC 18 5 (by decide)),(m.bitC 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),⟨(m.bitC 22 3 (by decide)),(m.bitC 25 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩,⟨⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 0 (by decide)),⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 33 0 (by decide)),(m.bitC 33 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩,⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 39 1 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩,⟨(m.bitC 43 0 (by decide)),⟨(m.bitC 43 2 (by decide)),(m.bitC 45 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 45 1 (by decide)),(m.bitC 45 2 (by decide))⟩,⟨(m.bitC 45 3 (by decide)),⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 46 3 (by decide)),(m.bitC 46 4 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),⟨(m.bitC 51 0 (by decide)),(m.bitC 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 51 2 (by decide)),(m.bitC 51 4 (by decide))⟩,⟨(m.bitC 51 5 (by decide)),⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 54 4 (by decide))⟩,⟨(m.bitC 54 5 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 56 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 25 0 (by decide)),⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩,⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 0 22 0 (by decide)),⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩,⟨(m.pairC 4 1 28 0 (by decide)),⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 38 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩,⟨(m.pairC 4 1 38 0 (by decide)),⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩,⟨(m.pairC 7 0 31 0 (by decide)),⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩,⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 38 1 (by decide)),⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 31 0 (by decide))⟩,⟨(m.pairC 25 0 38 0 (by decide)),⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩,⟨(m.pairC 25 0 59 0 (by decide)),⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 28 0 31 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩,⟨(m.pairC 28 0 38 1 (by decide)),⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩,⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 38 0 (by decide)),(m.pairC 31 0 38 1 (by decide))⟩,⟨(m.pairC 31 0 41 0 (by decide)),⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩,⟨(m.pairC 31 0 62 0 (by decide)),⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩,⟨(m.pairC 38 0 55 0 (by decide)),⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩,⟨(m.pairC 38 1 61 0 (by decide)),⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,28589718409230,46181904453647,81366276542480,46182978195473,81367350284306,151736094461971,81369497767956,151738241945621,327691245096982,433244361363479,327692318838808,362876690927641,362878838411290,433247582588955,433251877556252,50583172648991,59379265671200,59379802542113,332092513292322,340888606314531,464033908625444,340889143185445,464034445496358,393666775060519,464035519238184,94567933251625,376077273894954,376077810765867,499224186818604,21208797229,23356280878,19596021807,27651444784,27651706929,23354118194,27649085491,55572729909,57720213558,62015180855,53959954488,57720410169,62015377466,62015639611,57718050876,62013018173,230917039886399,160547220000832,178140479787073,230921334984770,459649822396483,477242008440900,442056560644166,512430675628103,477242006474824,512426378563657,21208928330,28725121099,20669894732,24430219341,28725579854,24427991119,28722958416,398961164933269543421546578,55572861011,58794086484,63089053781,55033827414,63089119319,63089512536,63086891097,34536232497912903700571,204530908565596,178141553659997,204529834561630,169343313154143,239718501879904,239714204815457,459650896138338,486039175204963,521223547293796,450852653797477,521227842523238,486039173369959,521223545458792,21745864810,25503961196,29798928494,21206896752,56109797490,59867893876,64162861174,55570829432,32174977212080062009465,208931102888058,477245766996091,543217001664636,477245765030013,490439904563326,208932176760959,204533591281792,208931637792897,481642737930370,230925093933187,244119770468484,230925091967109,525629111111814,543221297156231,512434432610440,525628574109833,543222907768970,525628572143755,244120844341388,239722258862221,244120305373326,525630184984719,552018464051344,521231599505553,525629646016658,516831405510803,31947657364,33021399189,31408623766,33021464727,31947067544,31946543257,31945494682,33020809371,33019236508,26576785565,22281818270,3664450022650534889795930886303,66311590048,67385331873,65774129314,65773605027,65772556452,67385397413,66311000230,66310475943,66309427368,67384742057,67384217770,67383169195,60941766828,60940718253,56645750958,302267762492004626020765871,274910391472304,266113224183985,266113223659698,266113222611123,274909317206196,274909316681909,274909315633334,257312835670199,257312834621624,257308539654329,556419732115642,547622564827323,547622564303036,547622563254461,556418657849534,556418657325247,556418656276672,538822176313537,538822175264962,538817880297667,279308438048964,266113761120453,266113760596166,279307900129479,547623101763784,547623101239497,547623100190922,560817241297099,560817239724236,543220758712525,543216463745230,279309511921871,274910928015568,274910927491281,274910926442706,279308974002387,279308972953812,270508584964309,270504289997014,556420268658903,556420268134616,556420267086041,560818313597146,552017925607643,552013630640348,218839483159155665702949087,30507002302834934255472677865918690,379611858025047785011482852,2317670402008590994683928187111,35421892403824187412714,2416744297419774144179768430827,295012731564574974149791981,2416686261896018120986900336878,2505885644570463920013420826863,25962752021863252519119547878772977,305884946454854524398768371,2476109802223759511185823535350,27451673835331179581689,295005647204103767823323388,3367337155829698736959615799549,251482546378130106297258239,25962752021863695240977312612389120,311907879299243541086212354,23909610725211147211011,2416152837,4026765575,6174249224,10469216521,36780085515,38390698253,40538181903,44833149201,3490025747,4026896661,7248122135,11543089433,37853958427,38390829341,41612054815,45907022113,120960507810082,129756600832291,116561923903780,116561923379493,129757137703206,129756063437095,129756062912808,402469848453417,411265941475626,398071264547115,398071264022828,411266478346541,402469311058222,402469310533935,411265404080432,411265403556145,391704363136410020340699442,391706724319651455163306291,31289353326164871090484,33650680682787769553205,33650680691583862575414,394124871286943072905269559,33945864629959086248248,200133935993145,472847183614266,481643276636475,468448598135100,481643813507389,472846644646206,481642737668415,235322603573568,508035851194689,516831944216898,503637265715523,516832481087812,508035312226629,516831405248838,2525699939344351588937154597192,101210296650,110874169675,86178107724,3050428136091370625695794991437,26714110299565811962191,379619974628471217820340561,379620269776376397173166419,257527913381994995692802389,276870726549865660946780503,111947714904,111411237209,111947911515,110876397916,3050432971794649084212494340445,295010370093067964573847902,295012141304800008190693729,114094936418,4209126706414113260082641113443,25475964284228668315065503156441446,461828554846805744978694504,473913975381508598435877225,2476177510334555939557612818794,494455678061052546466845036,115708039533,2297839181240535331792960917870,24339961177120204072243441976840560,3723878398829110705291095970161,158197117715687752731464747466059223419,295012731600610359648588157,4100197654363700845708936089982,2060145022143449308805405741439,117296390357397353511685126152612004619517305622912,2476152119350389026202514690433,2476152119350389026210031047042,2139382855178826834701491671427,2436553755900015486631912182148,113021456773,116243075462,301056917940763964056211848,3050464403865959057973161628041,24989077512599129068293972283920778,2416744296976998214624686018956,2060145021258005580073207730573,291385511383846930658562449,461828554846805749273661843,295010370147117758516138389,85080409585223917500413821525277938070,278084965896596592349352344,3268312835528038054057002471834,291386101679666085457367452,3060342529211794655077981491613,102823137695,2416750342639168027681126224289,102286266786,113023685027,102284235172,110874038693,2436495720376259463441191375270,297423793991242605182685607,28042366043830084112809,30550979072081988686255,33208120860016988361136,102284431793,3773395991840173693419877044658,696981374102783336584288512231770890441139,30551231273664879989174,2466273990020326973536880857528,110337495481,3119763651097492908273139454394,696979375635865440794415236090395668844987,478750269027835068952154556,304682514663746579754258877,484784271504135513069195711,3819501137640591809,232141651671581512439763395,696981373615926277934134157719443315626437,272040926715923665818489286,295004909280271238586569161,301050571450086497807700426,232141651671449569433620940,308304126367774272855937485,2525627403204806843238224007630,2198811231504886504404969624015,113022505424,27747218134252147839442,255110504842989654262878675,3783299521305122794240196153812,470287788290532664729211352,105505984985,470277161668759962972721626,67797605706495997883648211980384342494,102283776479,3773371812585659403319760785888,2416744297419774144189433156068,1881890119114936044387171766757,27009186215327559356902,3723877189608053071708579172840,70456386216624327301416111297609929193,461828407236833154376339948,3763492480381354750471275680239,308312980858972846821282289,10304702164991478401066422056653298,111948763635,302259497323744320362975732,10304702166201142054406405964435960,3050424501049752422387882791417,111950074362,4129922732009881355041239863803,3793203041324257920268678074876,102284038653,3773381483992414502928971338238,696981374102783336583550588416830081208831]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 392473938576629859969260446015407316653712398978660028255816502203248164059937869669843567269339586274447300906318654444988277832240785731450057169436338186471665394542138905779605401686200019304146593708848474456008442795819766226462365210961979061068702208837718154917213765958032012132190305494973849029812664394380625927427192601570784734690383660112367243677580674832013585621963724697678600333899621419074578984768658043553871159385008534559747639073026826529826209407562829873397556155215730806498626753707949745672385777707761076954417605940459047663931092010082464500987414520830455762109806811930002027819890024814833286898816203369305424407184334712261095717227660912364855034658818664561750113702547987008458528504859666058121783279374540118503443738453759502076471512969615911312384375228708482676095000976653428980192938982653418445806834906391891477091425737670601445747906389074264137860148265445847905793990583160410677814579018485795598666367557698291063906599417785390755550252950038223972994270929791378808757968076365288587479109618013811866899353462134750397040864014497287427025622112425100805485765561313767070345288985249437897486664154240763959022041576076499321337592464980370670832500912551998675770151921074728079962826517348972924404816969916130954367732384929874333126959384211346100748200644439565728700411069297701115286684164136341860503664082045096975089505464545770067328054419058307223898634934599600270890042601912366023379001545879688061879897147692641521844553103342596769988859692044741536392707403889993129602459337753547093361655693464758843838202952589066070808020018213858910215461070056283515000475466241936460101480932380714643515556798483148748662650940395872267239025080826809643165286746989434061619245318357903176610803403546142246099811049519583289365970190218626888999061237863032608611430563979103529283144141981429946534544904074908266484000254444209225241087712360750884086567963199900989772666601804264225900177558378230773599309054756068514851097246090185539750332709687676836826983773990208329364159080053277381560840716722650947562111238493057741304901771755682656042239933432666285831531181108251443315154830551465752761898153826565133532523634317955583056050277040322123769922173684720784167247337688023771073323562053053635076403401569388339229103699002677515872053156935343623192024028271707893730722951713772044467112492715146250062381033942402931139057111332696198725469340686506801746102778946957493239630897599595266147382571111976827841808371270767112132205301296321537661443058139811989923436326081160300129463639162799638312804406399793635315073934250862100182662897517902014417236182223070297429967851735752772035866887537638602906896984595790631172396746088092478717582495142930042319334682481560866556397272154648370693395132992428075772436415842721459647443943156926035238185379868004412674659714911389673460344193467005556065458968114516688607999425469405704537890854795939912654352960808876514875532507592646373555221690311854200755684897425349028370190144783121553231266537684602680679589216502716871543352173284289007123622298069213265888570255749963924925159698648184944506689395981399589489407236317885079809817496695348560230298277321325598468769733627301835730755104753602959043984260309600671479758252741430819580855303882054214973405276462774992247056082026659239670183412811660164565907790503877730179143353420077356973727920596626244473798566584647705065080953500449278585649173047006966114963108029689410953686187905924319658111826896624191394766587554408592581526754877030225686292376524164676816185357988606286277416511225347255384824759062168213389105444507895907035307837429047036273436691091733062459932243738370531213054332921555648336752643992536602074563640373687222446143884353379252277019698498932487181091471739515490567492049020988997621146096863829370980457541343970546762947298203373498892611032945710977645492356472022858538749553339045039900368970251223366117691568919017719411563481103798425031274773766499924756548899573081155461203967898291181836275591159525596453936015346184973079885044373520082174311525632123383063133447928531086109620702831797445890939243568977749739193138454667625724786779142977751847123911929828216595206426657272671201253391861606168210824272071822843861289011277839972083725980631468117826643406612299671135002106475831532658524317717906807848962)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2139382855178826834700954407424,25475964356764217491936660864537090,3525797111177821447951515521539,37634727005355653272068,114095002117,284125610047548079492993543,295012731672674566863458824,3723878399419406515654096589321,10385831768338971542009828030419467,2357267556681259363553881133580,1881880445346907620353327534605,33208120860027728302606,3179184781248341435960600039952,3179184781543543384335481311761,46773449806549502104435078530350984275945695023635,2515715418195150098764623778326,2377066133794935306396789117465,696982703330274003277621201394617241899546,2466266734841771506305476989468,302259054529800367040696861,1733320387077744279796490441247,297430878405763610013012512,3050428136091370625695795515937,3773381483992360453135567819298,2357267556533577324569389634083,2357267557714277038278685790757,3169281252668854067275066937894,2436495720376259463441191572007,36749283289814641971755,302259202175839138057359917,295011697718145550341771822,696981374102783336584288512231770889916976,2495908377567178661045159596594,696981371668389068341547113952125842887220,3763492480381408740881655829045,302266581756288516842918454,3050406367162458202950262493752,3525793483219698919142050632249,2476152119350389026202514788922,24339961175909654795021939850646076,16877015031739133515244394089550398,308312391481982579375968831,4120019211105230444888229417536,291381673758449879160754766,250274653576205597506572881,4594126867935236693,250271259014801328384217687,24989077542822864908519858592584280,3773395991840173693417729036889,70456386216624323759461067773664432821,3729382946277003961,4090301387899555467252321817276,250275686881884169804550849,372358007887384040822149827,30551231273631593894596,11463786408084849059457162404023456327494537925,37931063953205539377862,2050233037134693367833318298315,2436495720376259463445487063756,297423351269384840449135310,461828554846790351815906000,3050356800613450082208637424338,59818018515166774244110451217749119702,3783298311641415349487571768023,3783299521305122794244491121368,30506011840789780536677421982454489,4129908215306549972306515071706,479948568225676996370371292,16771559790578929816687175732872785409322259170,301058541254246842370396901,4288379048182891887777912722202,3733781910583041524623105069851,16771287521476720231313729480168034751313515310,3773469745612383246542722569018,2050241501534018357028809347917,6302295199636291318248715343701306639269048916423805932466,297423793991242607867564980,250275687080264684822008760,101210690489,696978715322273208258412699375977610351546,673540346305512984500651099843932619867912105620378564,6302295199636291318248715343701298175460146040712495272929,30551104963943676744683,37930991895611501450220,114741616916614465504853168477511819004349599355893,479958604479581744309408759,400169500385016218778801144,70457359891139638563532955323616924667,46407628344212481539406876553481597106331958055935]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1298905195668086995496359870292928762971495116589500070994516061630597498078366240041016424082698653367681907673222358094555013922219238525687130941373806184509772777402710274949261014166892195374491061532640061385040532968903230447943569575402177363222646125000441591153362024379673199600077096195726076335746352517990681498634393249075086912323216346315720429512781128011399370186555097203347432144508409434571241619943219139475290464295650070674917312265838132985312030510771238528464839097375787327511160331709691984718109663059406549656649644645210209382093335392341347105801449127098688231750298450116331237491989908795679003069365894796501916213996102661173475949590184997981141685090262368413200800937441483123668521798386097964354016484761401172405348785035829037478156160885680212889732277566269424448030845622900376980979895905436799612837162524966480058932913440401416553687716077701167937381740541501864052292957257511864858143812383431966290397950148021940066901713210099999587761237654951152437194467359841563293061859262128761195014957986201104730403949004955031494736586849891665119794484959739768128964151431777846118480853057082914739233505813362770910213692062268168548621674608606943766914520489428132271617572477144230767126492301106089241721736136436950688458236270798746826839435707433155675586610435066628149215292005417937921202240555718922606575047486152128124493191115598872832647613509970191116615470596414093903340152098804709872340197897035005152349504808272525612139650776709204239637552335229188501046086292569376956416164082918559802902520493562844295838599417938197207054807603118110034243164569198821379246523521270752205717822435400941690873404921850434243739439291720700480344228049385439427663683249376137031283471020905312721325666243107098710557777330007805413243373000523227262172362854929063339944597224582332550407222276450065673995259867472517085437525899777830212460359402502310656982059132397944074132354469228851529762247013313760457035252025594323056024282076790137492013667203878899486977513744831452925330784350887167962537330891140143540726563669360089868284939421840233633058262085234835198395466637495286603239273654469455613358216476709828849789922679998149647529814966790922712549579516502550661986887986446467497600973284067817180051802440160172255636638112227185304015599256311076271635916320464212220045309243823836042329036651449984080520481689726399225947559872555073437777831432791917246056958105292403968745108415830570268650203290055963243555966374377813268029406848084522542989449911426484055532605745955269837022581579365548399708935294496253060217901410737810129141260774017568677149211174310349376581561510623854838961602143240455114406008648047334925735412612217577099957209966732173247179989474112911272194366976333275335984446116444614993750233135522050915709518818095967687979526028137222362971632593124206729460410016984794919844946929003499337973853785870818716093645827760431635020653819009819752086514857162705210692525883102821823963018717446810849420435408760058586699488868678779728320636871567147619319700884271333094127698266033682)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [110873777161,696975387951878086046353748768250269406269,115168023731,1127100279975727031215082469417508452439230,3733781910583005487027845076159,24339961175909507221069350174233792,116242683073,3773381483992360453135567295682,25475914766627096899847914417198275,1938453072505124126963317885607733932201157,696982703574227489305465605738508566009030,302259497341767518455141575,24502240263406274219370601326875848,4594210436187886796,253228318989209752806616308309103350995,696981374102783355927101626065835537732820,691534197451419366315262964140858274223319,195868859424670205243167960,227305210955793596409877721,3723877189608053071699988223194,101209380059,276871759909884336914339037,276870283918123871910335710,30830530399284500837703066202313951,3723878398533908688737902826721,116242879714,250275096586322322739139818,3109858930269051490465220039916,3763492480676610742045980366061,2416716485631858351272060949743,2436495720376259463445486867696,696982703574088768684406086027454928884986,115169989883,379621450313938518376617212,696981374102783336583550534367036677166333,295011403236850093464884478,25962752021863695313052498836362495,9367738247823555503598480029703544266689314613725429208323,250275982030031238493869322,301050571432061101766022489,769333010425812447398828093338330801383004781220894177,253892933046530587658666959617190630882,11062296761291816395238834035201696975789135358,2545505777245888693791977117183]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 137224937885898583153266831427157568765559122904669240359038148529734083561277652343546938713572384546589551783631511760180631514005409512609868126494016173642045552912738513770306371574485693969837285124147915781019050143916321401692764505675449104996082981309113405893271647267588004399213495329478525166337389628292684444026093116320351259428458008697136686816629099898205020808387127860823399478009693162739652020583027575971559210588305923341968846035259437172733101908877902711583253847279603374083103083957705215765339101744452943658956738079985540405965226462713784884238370829284722379996115904603361325623479872711406418277659604292183288863420967541293865203912908683190515156950146479073090954231817265223437748028963883020424006186544901261152600571011912948826954545408744445429516520874707953307032959741242662329452492698223252346419209200484995766487445796130325808807830457385443516241538608336237572151015217307868879115437523608862145637938937803605614001921135353955648921371776529683564304081876046496553536435313858827909406947747230129176739876742933247873818996533023164586720860447783662323574232585065970937941122230431501065414787034170370435279176551225600456983991407500571301503473038190024960370514251951485256014257409852758230467393327833910637008606067600777636262220709884546060604311695298620392855768301888791244321185246303149049935401119859771649775817521030353869874988921443751500678784839231072360787416024110447420135833335669783998571508355590923377846027758922318214442254041718945417890730554532080370664715577011955841071211068745754867247693671399285084868406925972832706833234512048053241130621097419147714092872480570584534498101215102571712083376319123909879084175924576869831986096508668040229711821256050917573405309898954728688928692327268492217837409310901845165681441632311451183238732827130604608871749842768297117982188098658981852459165258876488004920631822691852002477703724456146888275043018536383958610666856155176973994276155126624849927765150442294139268565313797038241966557354084977012705188582867449122855686514008489461749552004577065737462087519373658619625669295236938374287046961968088883356959446619267124569544090783418541904057532374139620249717344259609435394291145203916068005894299901993810769203257730514510718453144102697837753769100147593233929410191188872003984641999372048927177647484754989612389748926066228812117424766952408796641035316912892964638792061818126995555445868417636422565483418937778863529660766788068384551612977502241858474219440866063192530042919394152492790568335395583179730755915010045265285112895247912259938174378136733722118488726079647336095996804648480526214026396314533758001590390505174783683468453494917397617705220583360663853076468121965980942416427363421232334554135584398300570045184026205654276411028677636963772937227540131363917101600459306264278847172747744917799772977263638891436671616920424352354565226105781)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3783299521305122734857977959956,102821303842,696982703330828645146361929322973008729638,696979375635865440794415236090395400508976,93912720999244683520295415918656055050840877471309,3783299521305122770042350048850,3763492480381408725488492254807,2466271570988042082564615312984,25962752021863695313052498299492060,213351479155282403686396023352931915492,3109780340941191465814249510654,3763492480381300654491941312313,25962752096817538850997489246410558,111947454309,86177650534,3723985993964926174641589589863,162184964378319173067663356096038967294,769333010425812447398260166062387926333403382058227711]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1936121696906244495397630285785923514037281008864302783620488951305175944542743037378993769964311564885635132279694475002426685181948060669921286866052334396524694367981903993073213385533166866802390536988822757037089640201869875744879429809080811378610854413271077592872962471687083402689572351559008114978752104542349892319308521666204907176515850094960030690204427559147608281849101253132842735983020228932063160134480518661314821804920705389622926901647129654772521771260727128152678025657006239618680231888544741934444185199533816575763112076043526245696177782733958938758496184286787779611830062611111089807102576313191744850393906358645499650089391277606467565948649230532321908180731749183901582700957564641375606313588004505944890445293747479719840651431980835322885451520082565042567721799780451621112215007792359542923779305883435199354412707729409182267980012852499077594151699563935568354160154093156885815326429850253040196008590872929196639972741860903733858640779874795687296216826494487219268606798682015932743679072838409197236162170690218692310991468386532263203578422483631783031471966510577885996743028128793573662683787378553168600500039050827459488294453642707506141106417821828333549324153616426527242132360212193539510501907353387420848276831758372051750734170573000660163978828829427207155857516566946394848784056056078514805539999618191198148239618019969019478424132763065815778606089937368983041066904567454951894351170293968755859286294263481073523103589529084198891497635382105857945052658324238552124343017317145098280244738896349737855050977672081954676474514500735579561572875036133690117777959230045639959163921103266331198675142693948036503119010252702262132877654763824624466716745157634786404360895583962476235780224498541233371229706610903845724730250841017125456377452537450720670363853816777505655580568825263302350309862722059813548382940770736868771370423399990817560745241182173010695796850506401730936126637390663186370737122461865216631330361686171875106948124793232145197685273565515160533934623146065153804742359245515173857976539417448936905249008648193414127990075573936598209855859379032434925706579200384978836910045393577050062221285972112373294177822916294417462251690976826188909669385160837537002765184029920728601460860912623180850307564763293723914797741076166381178112128902583554040065017633851067226621781272499985615989330829430061605838024507577824159187997922122513778414901530674559004986689984118868048539475028725470714426380190930717556260403152515560787081469487952002512953540777115506413273056389457547786223299858033050967710633179997554979070973402127386249653262151850481620163408896052915746967918405956482047310115598957177732046166068626849552456364565065110182373950565415917239419320379978418295692743946996384037824796117063015754416122992781040280360341257792755304308949224)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [257527470516024240295745540,2079965361398698948907810527237,3050424501787622185336264857606,2476177510334501825987165657095,114094020616,4080405121582948001594859853833,113020540938,86176995339,3179136414621700494063458064396,110873253901,86177191950,3793203032468739777818263033871,305885979634683029876971538,302259202175810550217938964,241814238730091270764697621,109799774230,2268127411667032521142139197463,461828554846790343225612312,2416716485041508486718147041305,1822468994867658184605565196314,372366714822651027402135585,372367305118461386107787298,2773151323824055724554484062243,2466199027616526871086307973157,116241766438,295005647150034184015812647,36749283289818937464874,239270126800780247130634770854611949611,25962752021863695313052503131985964,67797605706496000835523644320311875634,2505862675569808703868814104627,305895129976429694563031093,422944090486426177749676333424701661390285858622132941709219633208,34831632655246777522236,3464754698054845873103065190384652554451818149688253826524545811912768,3050424501049698372594478258243,111949289540,2466271563903663596975080740933,3624823851101936661010415196230,2297893588806078745407587096647,696981374102783355927101626065837685217355,83086648750900355681845256572353124429,301057360662648111433390161,489630011036498777707059289,84415795448678549124482310457865508955,3723878399124258614864468777054,32470161148251430590560,2228553225847625515833628432482,30992789678531565876407676504610915,84415795448678549124518348053125011557,454574999821002989960435815,379620269776376397172643944,114096773228,2436495720376259463439580764270,23909826915584906827888,28337117550869238257778,37487134778853996599414,295011108088938300936132727,3464764571885658801513071317298056027416019579304974440504309480593535,2545476756236518946122540259457,33649779844097590302851,35420667275173707651205,36601258895891119216775,23909718829193849739404,2476109802223759500190170060941,696981373615926245292694270235690526578831,383168100815253521239532163320635263188547134939371668,34684040540910610684054,422945697399953499047547967504854290871002207147050633671245994137,3773371812585659403318149388447,4540129834176256161,23909772878986988361890,32321614270791040506020,3783299521305050712447506159781,37191986873674107361447,696982703574217576106217593362919472273576,1399390646182648963881408310904562674505897,680645826567375713745676341840716476749994,696982703574187872805471228394173193689259,15416493386690639906371913330038959,2436488466673677744489534003376,37191554706249824999602,34240472037204135483572,3763492480676610709047746140341,4129922732305083270417886910647,32026394321216353147065,37486702611429177891003,436437274973455094019987644,470287197922664710911760574,459410703171527897864083648,2505892906980809658449489991875,276872350151616307126081733,295012731564574974148909255,25962752021863695313052498836494536,680637185043761743939122031412482794526921,304684728561435151883966666,28337549854633500842190,6302382007719675841889321788226439194808385433928090425552,6302382013201020692849483144524528725520132888345726851281,6302340108660476702634904142393934322371941809142466255058,769324972166845244374947360596151465157488764079478995,6302343099623354465645840832351628958291075682632648267988,6302310171990930117169492281297722420066003730435180763349,6302367047423986766449921033365508924871349853565874510038,769328991653219726535636446657993591555724015157287129,6302367043769875817642679668008016490340274619000963897563,32174472690159508330717,34535439789602838223070,27451890065298370402528,34535655962384952006881,31583672463447323908322,29517529023204852635875,30108185121534821669092,36750039967126250625253,31436639013189729229030,302259202175839138057459943,285340291935891636538874089,340930363327552033328273642,442483380261475680100227307,336094070185619924984600812,336094070185633119124134125,319167042423477278177630446,442485446314837330271344879,355439244338615427194231024,423138205676134613663029489,272040779628476411782600947,308303831273901288814713076,305885389230775280165755125,406215605402765844656953590,372364058473490014717516023,379621450313938522672109816,257528946796054668970465529,253902021276796855387789562,297422908529495076428683515,308303240906033340366493948,279289906697023172663089405,297423793973223807016081663,2971186666981249111185874327808,1257898213499540007081870235905,1257898213499503969488221247746,1267801729533547841065361479939,30506011840789780194313689543514372,3783298311641415378067088447749,3109856503562975099229216086278,8600633083084024328786146398640391,35049271596843900279592537636477192,493256788495342665231177993,493257378863210619048630538,4090301396164705704361229621516,113023031565,105504217358,105504413967,105506576656,475112864947218479671548178,475123491568991181428037908,106580187413,106580711702,484794307758040261008234776,484794898125908214825687322,108727867675,109799381276,109798791453,769326433668504356007804495912477583601300542437366046,769326433668504356007804495912477583457185354361510175,769326433668504356007804495912477583204983775228762400,769326433668504356007804495912478469081044877514807585,769326433668504356007804495912477582826558258273425698,769326433668504356007804495912477583349098963304618275,769326433668504356007804495912477583385127760323582244,769326433668504356007804495914897206163989673922697509,769326433668504356007804495912477582826558258273294630,769326433668504356007804495912477583241012572247726375,769326433668504356007804495912477582826608838762207528,6302322144612387684415934430515017574082821563455378495785,6302382011008143728858001336698371631780461387355090491692,6302322144612387684415934674042595400486845006933017401646,769328626322411886866397778399273436341976255826401584,6302364052076024206722942449819147214094607768864945510705,6302376024697437221479648374405296825885176847858375498034,769326433668504356007804495912477582826575853413374259,6302322144612387684415934430515016364419132185877821528372,30255578934535570725173,34682797512225863113014,4863953572553267513,93911516579318920935968691245229003324210760030524,93911516579318920530211559237894200382779643304255,32470161148247404026177,37339633152164432025923,51629015375420936121376433315677308584734665644919411623500103,9817716331555491812103613364083018,2505892906980683546669371758923,4169536812676645655879899421004,3179184781248341367782288169294,295011403236843491831716175,19797969280834683930489893802907985,2416677798529620899475105159507,276876482852898319552911700,6302310171990171777491884292780581352591276389081242048853,290167876593017188353743190,4169536812676645587701587548503,2080038451905889861829583647234448985889113,6302295194155258677718675933552621121096681311146756970845,1733320387077744306186111588704,305893801810869576514279777,291385954105665107338074466,769324972166845244374947360596152941311345826561694054,302264662988611679085828458,2416750342639167902335458449772,35569448322215824234862,6302295201463168326787424912402731666332947611683485292912,2060145022143449308805405612401,2436534410725430145565474789746,3819512132756707700,25962752096817538851023880478267765,2416735833167861145145346496886,2416739461273719756116578146683,4576066273292425597,3733781919733761615448401385854,6302343101084856102979402206546883623639024363112918063488,6302322144611763198212838054257408508247597621696351607169,26043881732822558899625518589286786,34240327906621554661764,30831778316589461103425851427264903,3464738239995405510810762525472310500914026515803266371285502910798216,25680461966938727684490,6302343101084856102979402206546883622753400503589764766092,286545674791597047582169486,4169644408107663073605274311055,167502525477800362327216208234809530770,28337549850234917919125,422941679686993035565947875444600396521918388545574273309281261975,2416735833167915194939288754586,2416739461273719753907621894557,27156778182317086841247,478748793378407555699513760,2545499734240176183113789086114,2476164203885642158507327035811,2476109802223759500195002423716,308312391481982578569746853,2476167837747515523384649095590,2436525944407211570107343935911,264782796933714012697237929,34978161647371867462058,2060145019929785945975989377451,2416739461273719729718365952428,3464764572488383200681459741427420717399653187612572778154912489314734,2436488466673677744489534298543,2179001772729533281170834889136,34978377824552296487345,769331914522689919144131108855818523841583748407007667,166173297343346817027320409715485776308,696981374102783355927101626065837685742005,16950613574683404086865992612748328347095570870,696981374021505136901748923785648957856199,3763492480381300689674970962376,277154422952952319775224271699651992011,2387033735443474937917381450190,91546622420,85080409565402373451361176314947869149,443691420259010822885677534,6302382011008143745197536474884449999450509675851226192352,2387020430027524740010880539105,84416120135595684984069883924128602594,2416730997464582686614689028579,593522904539841064509327857251793105983972,3842681951956134581177951197669,10385851615280202687426567234558440,2476148492572930182322506865129,3763492480381300674281539541484,24989077562165678022353925388540397,10385831797359241744817104956594671,2387020430027524740010880670192,279289906678997778231400946,279289906678997778227239411,51628402230519879355480335630030549924873436699803931645483510,3921925832277013384419533462008,2079965362136568718453262359033,36306615475246240864763,82955770364,3109858921414632362678089488893,2292346735076584550212145894468149568477695]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 3284919829336333376734352372139217404637121571192383012823756110489675482383672565969703403781377873511857066925437392697434958757772648523687412708439646561462456987759819165152431704813226986419873811956475097428090158041411625681586197795043186537470432819381073819746245326875937875070287164844177432665078889306996685727726606452759261305962944291559747048986361476365320575006341323131305186067390746964581492801335764103140026082713508174844760250781655961642440952225204479223382393437211141304929568839079845601122655407172471634006169290047050084935387791947808760389213724614441386818305348367437857259914198491695783506931750353105741762884980647642731897729681789355452948684874678188165970142261541930488244460057136377749038053859281696352642303766011208268001402563878696297997537547311595555376407463338582993185690471518289063668503562600658131167085007091787838143724713803899860123874940104743653256810679572023212788047451720050007637892495391346092807972616308595840717282672835247425041104034790574678691795891569773581004106279365319345323394307519626011470981376348178384679140408104035841239486928824270908956625768598283614575097922788188581090127475678162016605072785748702992737530553227516100170086909803341764290764140764853009327403716126311933741956342179620744122984885765451715401287633651161216972879803358810021533125648298545037566961154635750537790046534527824421744780264636440847442016667772664665037050257887863959748341559546883089158861229017239193806269111748106045379685567870606187286684725681391239182982559422535176894326290878993373157655064284276545672141681577198695516271044995025668784063353988439061131693271874368038960250033655151270542935103700875714403548214847267060948594615164171100027184212407076748017019569779281935312280430221786971497136220797046638564316102555543076437945900891556928529800353651393770583296635839322266733624112780648196430122794700815638275296873403488087427362637854025307530703215349274876381365994183061026827059815634516275027198213422292310608799591700961508043594131447779228472183435970406388188647807113466805724311546625429338304143605026743838386180681453308929365897271716375374230474585503449962426610268620332406438946193202901649024360909018419929421869734044957543330097262885396896939090081399719876234496668008213317767024984139376421657487366686661622901567389356131445703913915154703663465130330640993628750147361717082229521024191885576949524000060332755903170582509991578075936651006185941000902386054080343992393950858235639880284244944096946454943789138967523251617886450537477303958284075196441944623346867608114027752014607548180148586819956318461580686050645454874481313143968449270754645981822657798573240760612469096676427878833507046448933529808625487616006737704873603638460107526726339553158706496835463534617579158909063603913431636783129839090528675742578890587192514703850026956445444668501561859329303812367476581239694073762859719638086789034522848000272496510224461263840991419072636667771305658424235041042911116214509920347201296482070574447380310455168108921366314268229866133247368337698183158850934593760383663550969281744003580688977793585747168036336334025268170608835770184329997998624584523053225935811227803543679638066360448265387292765400951058271732803460087202763106893344160719823469351527597516197031740081131444848355732520151525967050698446434123027554424888629191386627313939655887756103367565766866460817569897738662220729560025606833555403477825619174153177443945714262948086613805331832400227702988100641913522424416241451838753821988885979671463737548504031025734947374743167762463240521955322972154682487271588212447118427955253506205433657489256184161055734513256104568693227031257928252397420154985241209678182535507949814117306331047578430210957195133043899417053974747835981606534351472548487130495800697262528404351001587369200965694070379370106859375675239786495835561939521534161805214732968301497172098771055097639657110722867375188417711805)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [26043881727984345999176293940337155,19148892559436573398894741836929540,317309547632615659758158690172641915485339541842369033,3050424501049698372588841572875,26043881727981984815934859117730324,9612937585880030404177053209725538007038655396531092527649,117291216067217618419757989511375169434893341104693,380168002392596665094567311982422365111180523290696252,2069121502376488532258625379062502541662783,769326068471539103141555054156042412808497811244358209,2436553755900015493231129434690,6302310171990930117174809923586271607117847997474852477508,295011108088942715088804421,159526183382859106899611762777817356872,2228552016921805903403476982346,6302343099623175879994557952937127360029497112401649506923,769323144799105957810793318123411768541075135733865068,2228535091960079097015898348142,2238416850724183394544560216687,37045314008291889781361,2436495720228595432264582240882,28337495925805704813172,5397357526731373475494443725714463767805500022,2297896001934901052658784934521,295012731672674566862412410,32911838036754411625087,2179005401573027461312218012289,2228552016921805888008971623043,85080409585200949090504828480282991244,51628794684085679381617935746384117703878716451703643064933006,259945322155253498645158543,29694556988227655855195027222862480,51628402230521340990922137724294860699860870815793034334476954,27452052210267646139036,36455018197933184129694,93912497991788045916078753355918561682428152683168,27451889966313866500770,34831632655242214120100,2436495720228595419067758451365,277154422952952319775224271699652516522,6302361059651600215764454669713719593913973128007043685040,51628917271757789053559616044002639473193829267974552483699377,5149876400598238099986407676095531736466184503417579566623250226420407,28189921929233952086713,297428959638095568348846781,2357267556533577324573147830974,25962752021863400093072131648690879,302259054529800367040797377,20447154954256206821151155791469252,295010370201167567220513477,2476109802076023400422259464904,276876482834883922386098891,14280529874316782128285604215364301,2228552017806835285577062619854,28042438110221288938192,27156489905753658497747,227305653569578170133060308,51628794684087141195607262876275598216632662507991356488981207,168822178809387606603971444087015480025,31879811277092125317851,2476152119645536931389383809756,33208084954392925543136,2357323175976059072650696006372,696981374102783355926363648201103472466661,85080734113695610434880810926968806119,85080734133492979066594167933251492589,264782796933714014039349999,422940876217881098986511819933395144270031552837376800384244685554,85080734113695610434880810926969330421,2268172147088005049414071229177,259947093583189105867266811,2436561009897618968197820127997,276876482852898333780482814,461828554846816746537982720,7552473297155632507414784505151695155190014097629020101379,123626479682905264308842688850356738821,51629113407239584318345930611431535101184118384337670567795462,290175845820747581702445831,3109856503120091105275994413832,2270449032992933821782380903406934020234001,2297896001934901068053290818322,297427631472515661773642515,461842574372319363671726868,422941277952458016074900238971888700359263509462540260358565042967,301058541308287839143500569,691536856231969060364920366684918390987547,307090477604956506113710877,229723062631075845329591070,301050571432054504695733023,2515686400138556622119386913570,305895130084535885419649829,268414002169590742817282856,6302295194155258710385783157962713613580643624598115883817,51628794690074182652933314656551745673837793663349306252761899,2436487257009826217531498339117,3892234614885201898028365323055,273244834714925284021345072,3050356800613450082206221507377,3050424501049698372593137064755,4050661917871631396599383661365,3050424501049698372587767831350,18243686561005654557808087485114705637470837563,1065681701128784267321395332142932783121537472054205250,2832676409492885720764097698627,3423140386208717637,257529537037775644066323271,769324972166861572610917277093210655294378449281915720,455773889440793453876878153,74445774203715787254945616538280205130,23909772878988867476299,27599482034482358164300,162184639830034395465161396604795722575,32617663014660034665296,257528946742000473762339666,769326433668520681585318420840914543271258810796153684,3763492480676610709049088318293,769332645050386781119242948455632560808546478230772567,3723877189608053051911195859801,3464741531004225908094517558230332070387285711827065331450858104593244,2227012519653604516969650643044061765901149,3464772798604976385403555417055616902621840895748114640651083400518498,2357317124706043034587751717731,85080895838114635599865756829499792229,422944291353642784852220218471489971621340861471392090903436237672,374183153098463745821511475211967241250153042697919340,3464754698255639559868549672297949557338694108510857291645662264728429,85080896432393560500852723380489984878,3109856504005751019983640271727,2386996251510862224852137548657,2387036148129485328603557600114,3050435381382074904257051630453,36749337333015270103945,769323143817780598313613515097602839362331780744223715,305895129976429699126926308,2228504864829659626215131323365,6302295194155258650491433876224297725105083144848436272103,308303093296051953671117800,44214974365898902536844484252674918008472383724522,2387032521352242679496432884716,2416735833167915194939288624109,305895130138592277502958574,308303093242002159461768175,297423351251352848142474224,2476167837747515529981718928369,4120019202840080170391631830002,3050406367162404153156858977267,1904770848644506102716788606869800143663872432926144185274119924424632828870171641,3050387024349290319090063023098,37635789863667294772222,2416724952687964710671736806399]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 150668811093950029961147382111847574623657575285725731882300026660654877688027137421463686856613850614054205087883020157559746451137007570711508004551274718073305121655301979468790737673416324681581543458751643745685417171613955047095180628338124524591491287119147515382728329628507416959927595252473866917749694824077312557728161892647206117943024722450066754952751385480022780974099443086656659174162507688813452648650036206075371757218441341905100183878126381754655779302930788259453016891306566316960524178181775125514374796165861957744630308251657639326343708303795364262432518811128721752559839730888267108856060163577091566039094034335450929001633069072083538704697081257826345844501825135961293802905422914705443101992758188853557641598692157374552869521335370741709054008124766030600433453837563441706898179361674154780558890769745695763335847833235612113667216102851482605430775946392270582556703174011347620637959927254503814996747416523125156875920730732387511304890589015978798835480816750738496238028101016245576397545523570727073778134279525653574182143762225154551903232109707187596007523830466732234888510324556963005730768204320663246623659259795388059507429197381721118667058870412371018795947856034862840596410657095820249337886671625047157427365903531418947628015409999826662234771501216734723925607180666287146468335002661809171930428039458711275648949468998227803234754992345346985724549448122310287996934120658784136321844195403181351571592865369722637697478603631355269930787164607807954369980376480881989212207299325026823403783869333619362290613814226299608931441071541484009405572927792657362972795663906304944626080570523200515109178565348734055269802235135449431582652373034137545144370633337322186655492792211891176802351250913094420338485815345417110277220280606748327384314701346857363524264631831933385593136491625709382192514176995994345769750917516056635029908629308451079191321666895484732229983047875241886109952311656636849139187513368662821246911843837706955599081511069455323102629439254666189600944715605372370183346178838991561161160555738064921294585571501529486562503643369074967842544645620541742824198384762406016310155527194471178294790493027585423943857091881717137046938624755364540527775141924441676341557385617871122151908168519260464713295027753054509397508423672006071037636458926758438080303245638294792118295023143296999701616763183621238517623300811375155874051536759686315545615496352092079973621071679572852314632484266099592877704645779689330969464444582719960350253078888203510913762800183677922760267552043026661556134502269872688114116971550662295671515392628686824058337250981771626892769507208483215027310272669894315041708868830579839478041756012453581843596173809223994321744151252353220980802246264779260472935696179444375319663293758920170528836288463169389334513556632439373762673899057289269313224285949420899421442745475566744225196391714117063578013269783851956073479792895669246204721023795120619173399169290343922113254661111560561410890625519006697947556348339505357458541695816690526046815170231507169910689510966126581221432624500947684249927297075110106127087349365543324706618587616967057029936252973362717194726848318195854509592270181842540831199457548880502009122889184000712621326970800328326875193277042412684083714526152696164415569313869897709590347158346020750969621602528622648180583183463341838527469416859957483448116021433091114336)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2436557382677474330519436205056,2436557382677474330521583983617,25962128096456822802563099775245314,422941679686981059290780767355984310533840586867070429574574021636,297423794045288006176939013,2476149696628070683185024572423,302264220284781517201021960,51629113491053050134267580535782850723643081989059774262975499,2476164203737996141722784832524,165508358440621088918065079992240741389,2228552017807249618943145876494,2476144861367676229619079420943,272040631477986096472169491,25680714304861597834261,3464741532812840455337081604124996073591938061209876132742985619512342,769331914656494388341472854027659024121763327022373912,2436525943521749829172438277145,302267762492004611255802906,2228552016921805903403476589596,85080490189924980418096507144166087709,34535601934582855080991,36158356792969037356065,295005647204103770776640546,295010370201167567222086691,51628402308345207052564719941290057045900772448746122719435813,696981373615926269470767868599715203161128,74445774203715786664649797383481400362,36749301299813494135852,257528356446190115056557101,291385954159734693022899246,227304768017763046341254192,3723878398533872664338930375730,3050512758685062296699623054388,459410703171492704633396280,264782501767774641478081594,51629113443159641300489801412213757530495892582539738121411651,310731423910997518628428868,297422908529501671079779397,696978712887878944851374525505055321365574,2436545286334863663240038784075,680645160330557272028082580131252838112488,25714074001565327254074184526431719219175589975587455636807072,2505862675569754654074601512433,6302382007719140482426487514066013930431515109079102430715,24501794604991983818438259325312509,696956778759937097224132591000269059530239]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 193086830865639336676093005733025196350301929662228716980205941508177450028740103901977204221659703883059291985571052433020773473437772724353198758882865078025270898666329513809557761409149358256397634911851184736347445668468696949977762125646464959650894853460622852942608039736058831573139365551626115534188302886928166474774970850442371727698545434294792242619930300598930134564054729008175283963539512961265160701949865199891412299053000472377330996613578079558012940250107439071129100390823445974879829616423772245664264029159367227948366485725933073472176562391011167726096292482760554572820205511576630265263911294452599913715113681099376024680897335675124791376331408205867531503229622842638859635101429329045892998262322926583479485614246034293197237896149980854599552835201134540663879609950396393842259672917073992419051227366791114555492106112312247994103797233377942232048187475412340641794684340185320306543682110082425983246395666110758154167757625449013924754972257654181864706967020939301823246014043284218071909067540458636755086812208753003894684733225598743885852235256158011207870834531173779726421257799190162340938523149989154984802955408658939710524574527408341918727819891534980337181162200339032502089176891025491149461174090645517879767233436331409105644422408673568176506311757091627470734054850297926584796273191614310716155847988965810517565393051221423113968306077024767893384200394058884944741647818608962405011289116215331245471872068869564664606218612773322927216797180559430805494023363249804373337014823539381270308371220992042006154960821955439042219476255180940111857054113960653154425692417696318919664795829487877620573343285245734789844455940368300426887663462889217101006515779399494238893343760082355359604835073018666038644210853713193877005579481777593249781007380623582495372033522415121563406856334984356169248842626934113800347425533792764719529345727666411625058187230949575362738813343774531403872748507988416709232945848670089279747789295796441077308181837782286228549739521996399842515427881347939987342167809335521783085418359013589350066206692227993736402218640549084295748953438038677000491245011287903522759935553115924706010985704423147407238035969717085126262885697119816012674427703932855466130667428959850352558025699511032440953258489753242661091609142908616102027625656774631831626254044334328648794375654157328656133356453338305992142023696965488598520510495404979808251038872805881296406019758095624847734632713548619319568354266619521853697623943376682224945656885665972384957313202535139385441420591295229638797763690019523243449680266732818333130648615190370831851926603915498816103484257980600097372556871281192505181400114474078054156043942255885624928723112262156508603682088153811203571684952819878108036493578482146608279187552247828803187221681876332367590929733936647118730532175384444931069652989913323849459317020921521503116557067389397323890318773429737434666835439000074514294825988784486)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3179184781248305345582339825156,5709649634588562268607797672107935592111283718,281709381649664939238498041,307104349142302925967630158,769333741176652890921202089109713583442352208994541561,2525695103493445145635467239418,27894846077250054004732,19797771192293477651489381744877567]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 478561810612977423756628303892852645700080064900303652282336601798731309414421543003177057262487080367491861468017099994754641120495137605907995388356105661289545544633132569734698556687881766142907627426872035741316439004211160266518625197186021988396864433111537564237359232443554834971904792598188512643823926302977388099051065489048585669491127464859358224255029762688690960018017578523078128721145062003951874312177924900915874470318507222827961536374511576963872382413629441078790352735684241747471016434828362072134363794557689315673154594684542893365778404314742346988672426782227187803648124782500789389200377956125546071569055975664261336835888200117287956807428142472543157683066118837095417108440461900596802761475030640229601315610958517647277289112893616353584008405309166484604100529267069064007536351298145959998117313914101473738097504176400239597599996193026135283247813611937487959951141075517173109026418228878560505463077672373446020357248370661578495591246399634504068276730857411716947096175891675744249001860891399597483108690622258580641953820835309722545794252702867976302306970339057315431900111659799225477952576921461231215831933711394120999015417219580618472813047012178142749523194510636454060905749240646776977246046882340681069343291575878482392066517778151538778890076757758942854462185162734425417567017121012491247757012233867705631647171506904666383360964302516172639110886518473124683170438352476840404214396421900625776830337622250322217823347511729380239877028465769317630824949791623110170316604131809789808226405535298538140660802331374546811458119689884960235009884244488268151460045330794832135120228373180678759674158463540332166689721546684457558727412938867676341495561245802011006719820164009419398181646102569071015803712869607578053204999664445420901868420179813456569281191655324647176311166866310858908918176921216518315634359568455518963961777849208329456161513213881174214553522284771038310154919107810999178167505929709497938656131193745926529743458566379366607900065891149678446912319249774596192106635552017703683877343693818182817769471870282442828150053869927988824635038509147557713359868960930564160833229127309906298388163139403336009330084398428736004324166701790573008679719965822162671012559980640896650501558429277761195401651497575962861381897425014604348471460344373086802903030543591423333771558005754179723642345591154663716499984046039460875470775372202193374705167213030442351520442627888942361025938668170696527298710917835817687997226250801063768388951833149670491209416076689809879443316755815178696376037103498841254566750944138687832213114233702250729012855999873663545517574089768032042184720652855799572572459280560474328513926599953533141738434039014485358084597958851844906900313367718785593966726857808612943841223341057389557861799435806057298922205)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2545513031981398008878019092485,93911918172426841013832817463531903790662125264906,243021246520722781740605452,308312391481989175639515149,33797822254624552362009,276871759909884328860098586,37634727000954654072863,297423351251366043893145636,4169536812676051048777758056513,37634654943364911505474,299849023337181873363263556,924931777783629687219590047155542843048823326352023639,1350399953906351003008143738521060515815534,85080734133492976262689068728862941299,213351479155282402505389974711704526972,189996903946144450894823590656993676502179217965979086383286006058370043168792675451478144,6302385006355749296974768387889310926030758148422692675714,362693684952237913229598852,30506001937269170547213320898519173,227305210955804592599900306,247857539806734889492553879,19148456740462739556785849406529693,3050406367162404153155515981982,2297888753102746234897924628639,769328626545419321570036134213165674436960347282120866,2436495720228595432264582242467,37488324008449295556775,37488324131611509563563,307095495119485308169363631,3297028587833335984,4594082886394814641,29518339688731844583604,37340443892473248227509,6302343100354105284296670377851652482340086285869388308664,33208084958790971990203,6302295194155258650491433876135159997647437691909825798332,27156868263103848161469,37634745028553745965246,51628917295706320526083536793222585831451799322956301621174463,442483380261466868974723264,459410703171512495842435265,276876482798848542256013506,295004614078322860752019651,297430878387744801109090500,272041074776381591135363269,372357417537512892522471622,284131661318247369256575182,291385954105702490733387985,459410555597559907776635090,459410703171527889005486293,259946208121428378947199193,279289021235282238562312410,291384329711228145885454557,302264662988605082016063710,264782796915679820830974175,454574999820965605759787232,411053227052551430178742499,1881896165367509754192568361188,1267801730861713414372449493221,2337507670653596717376547758310,2486073775323033812326495166695,769331184039501979463434407913156965993957426252390632,3525804362518949643505245528299,24989127030200700483504968248893676,6302295197078663452915647147100349665954150017154074190063,2268167311384726566704895467760,2990941722028486155076035453169,1267792054142494204109090365684,6302295204386171623236608369302645245555762244076537553141,6302340103543347453458483036541635265496510991466696712438,84416120135602933226397342658175213815,10304702164989707639656968252465400,33832327020622881016240913838645497,20608176124192823071773857920721146,51628573968805910165393095577623132368074158869890603081441531,10385831800987052239343518724792572,15091123008167146522075523541246205,19797929666752245540180834546458878,9087618921352024811390322480587007,51628794648155756371375927228157560683780619036529633806164226,19960248367116178744670220459286790,85080896432395979681468193672747458823,84416120006802767036113277992681087240,277154422972770233947747054236986679561,59819560017913150879960194246011724044,696978712887878944851374525505055320842509,232515972654035347735299776337807003233680013430878548546093313804127748661518,14317775398827192630992840816747663542198673679,299849172784728667197677840,3179183572322485750752964518162,276871612173775768615231764,2416744297419774144188359549205,305886274782577213576651031,2139417916241367092773257388313,2387032521352242677289356566810,2416735833167915199338140573979,372373504827760416759914781,2505892904176598281485359751455,422939871072430825397901810187113005204131257716852206271141781793,85075865770822369042751486915555172764,1881890118967272017599482241448,307104351141907755173978542,51628623008655179525622808460709360117154808318498244067238323,307103760846097396468326836,461847149182795861154800054,696982703574088819461061451322748981092791,6302307179566684499518779262246856607434721344645357806008,2228535090779487476296339366329,307094609207254655270560186,37340497948865331536315,253902993706008952314042989545632244157,280504588657422124186739134,769323143817780600972069526476894541114785454803919295,139587679539010991618061380283449617961382667723200,25962752021863695295038106232693185,2476177510334213606610425717187,379621450422038109479051719,290170534041230249865814473,2505892903733876423708277285322,51628623008664679375495672018561148315414408058955320482243020,1851340786573205404646491160354512563904974,28383270488110199274440163933323797961170564520585062111505242278239576529,51628402305352051743988753717630151445482426826696372793024980,475121129304775871720661461,2525695110135119790055116448214,37340209683300512244184,769333376202733214293750289245188355054395917132538330,28337441763843861029340,2387025266911683102404143882717,276871169560024181851693534,2505885649293406934004113482207,150218342226820857967099706199779582432,295005647258153567937765857,302259054493771569484636642,37634727007558166061539,25962752096817538851017276697387492,3050424501787622185336264335846,6302379018948916703159025945964107423530183287849308561896,51628623008659564119765016517939340975847721413242127050514922,51628402230519878954066922056479422523420446174888765492044268,32322569069099636367853,28383391799640468218551239995649880122685495505466625193728956918891028982,28383391781533289345973785652531188787498627894968555440615930641675198972,6302379018948916561598238236864244333084087078583031734781,422945496777891266901599261949805781848222832980232965046861734399]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3117388578075142155333165996472130167843754640583402511553670918241016348144341426867577062812922410755907767163355786501380659718098753610294840161352086663245902842040996424055480248175336783514751303470158913214355886752895981469011960138623734366571271158051684497136916624988936900318829392827627963889672751047102236708829990579776165126562316379549426609740410760268812307460271070096561657115096770640888905235983936537807752716588472975130883282852229804374900791830585555560969454764086338285159337343834007010777959862692961397316519627281611373199457659821610255035898754746684046450493668975428550232842196672517825971505767017636290722647788987802583412460416493802415210274532666714390441671328996741070954628618905111390486733827576013888634848462638818935955981404866611815979569791780994230841767057323913602429692839698546007180173586687198019942257762832047274508274520411079454501340429433451728603327532260483575159227393136682511597758478209069487456041570903525923561693193410204188488119512364263949981588957347434982830171623136635930539464735162714047762346851040199044763033599921793824815464820592742199156866297072098722953621623225927928021211715105471660839604765517310963387158414483423127134596004437992577182139409286049555032151288462836966244245705627184820841449638988873304749316625280429268934081583188096165535441997257301407074304745018324012574722124914983526524241780797228159795393627969189680107199866454862227225680816858672630744352901670927856440296144918472886072937960053080212074080514798073315136610164481111007741146356951820174099657146722572879447662469390990104498044103612700325862597191575469108894793803860966796717734119614947875966507096315179150905247272458275255891928239548864377861907275141037775659569024313311652764149568077758016824636093849527961623244603852797485999679248184766177188798453493265821685421322337621240189715922687760605637814353267347214869846294282372809564997704793205995287168439488808246364226009863167565442678033205249119151379831666308233883483670124103604899539838515089854958905371296707122608964008494854343693101030597836377850897016379193583786248123786499947566925969899214320904659292628858058584339504314331627313626664369713887767249234103369812840782595543215148530981603113727049857161657649216631935585074922301589338899183672225978623205641895175999771630395590968094539669235187121778018915934473507714650558808299441173600701350400739347850423474957648266166426570602433858096971664079713111403806811399341570211891530999294650794088538483852576784599509154913641175385544759998397669133950768741436253645249731832351950582424835891917100520395849995392367943494061609170113362584560838489020753045320503523893943528501248809894996861623758477323632005540766525745435942761358467890840331894617020439576019593577209743596520759731651549295093918176092983527589258755966915901353733392036224004771055852874379669048516424232610304184962023561460999245838563974286512393895545378394469938165779908297689241571692904716857770670792078192474351125654048267334785195227402943448177622914976518398409389915332383462550245549114953025700741466541596630159523971763297219395228511793669673304477902939492228475671415488521359435790568028388990564202009075409659392859889586737309753990579860850279321885806403074484624452261304343746050819815862765447535631297471306861577289553232487015076111428435807687626843181288016262021962684013345482205065957358781747661113432)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [51628402230519879087871393247744310818089991058574518034801173,51628402230521340990933031412577704893140778503326631116153430,2047303560868891409645643513775436011086436,22433835009961551176419,37487243104964090766058,769333375801140109032858623061912698686165903018828612,2416750342639168027689717211973,291385954105731089848116039,2416716485041508486718147175240,2832519253416520878227651765066,2971186667866800910915966477133,46773628005604124896119467856474943560161574462287,25962128096456822802563097896198992,51628623008655179436419828996626189445143698502588573658030929,6302367044866001909507969802129238459942335698115518440280,297422760703314519340655450,227305653569578170133160795,422944693210774458842627367550944584272082249774857290778674635613,494463942418609938515960670,225993748123297664182642430146966758239,304684285785520993186751328,305885241656822690489344865,156867727846904409282862984399556027234,483584496656866072398340963,74445774203719413442108641271005520740,609859782276869445799709787445802563740517,769323143817780596983817611832903944588264765825328087,6302295194155437132683584039051889764866817270548240114648,51628402230521340990943920447913080964670627820605539109675995,85080895838114635156693484116782719969,37930991895585996776418,279811905220486822755186775288039220196,696982703574088823093889658419789171925991,6302343096698700728927060228663645416487747646299440522224,51628402230521340990943920447913080964669889752657814817711094,272041074794286012172903416,3842681952546502449131768652793,51628402230521706544813665923419587033384937269460435885990911]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 5996617569948927446972281459192529026678845924078451777275110226366664513810613760390559342076225285970694080177515406356912746569542020821239811431855849706365400136577283584759312946431332682064190821954147611764955179794457372020792504662563262771787282853677993033084324230531884727647149192812665640214062247696050924833210161539745537727953548036906418280692968204763468091577251711037600624662016744831034313531883468085062665086096023035554193477323330159296280773287187392242955212126504418333321845524256335147039996388324253269959008784483245351341325433418320464734988601168805458600966140371531734357275380895753706393276179739290262206889289901819915826709055331868922079995998465180614523721152349524416466021410921421462755774518321495705399084959293348770420008363978907858918233171695465839172487179025433396272155614911070807798574205877156704532286870071613543209140636825838135543454103964574388715247987982826357608774502651361516894294890696340623024648268936532708188413814955355662283381728875629285163887093276297058078191993878306362864463882963178225704267546075674008816816213208636429801464341661101390993476333956220989928345810246254619146145420220759960923307670615013638959993999278797517714781062097814450179836995066932436603685604820272648071478856964757433812576420621851089934072594134145042453721926746780686410238155600286649828654428924126256581586044255988331116727980541253533247027094787039169898626568918106527238047487649842792834621295918283510941600781483096786739813494724255316568627176775700555324427492595363232742572343873159411318250958084998055438986543408856235748813278647384500025003538426215225445421100052729119740784552729404992467437484133245715382123110053986263932960584251557522798714185390283230262117423444083176728479279942328340471485357191127837465818083059965923836808282114086113519942409703132453605443010848921104533609477654433523720673619941218480334721022917983890591109251958033649537599309731973414323660620702489392141401662784561751791138201484175713700833131228456599147075231612579025141876242867620242823060306989872612236005499991471349149832413957672680118068298480545818334972144606254923683348333623348124000653397498042714191556471052821505089905048711564523198754243196162449028318149532649760171478408896415059851588246632833615236729414974199591222324266317048634916330793968068557374573639026245709280725030373816926176240368045495785349930388847654938652575724961621395426681186222685275998738815287198885718981521133937376068802022230148594513815101674429111496070006661833982742760246686020573827722751427697285305857204374444435428327270880771483618323205151748784483270484354720963399512905204847158271475622818413959649029554210033555955674112007657936601190584423583401910154475704827320465908756566324680279027702074876802863658004836615926713275410640039102521611975737146022448165570243413852651218193442702576124272084666791851462555613431556376560)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [6302295194155258715830301028697732655772096187392051225678,2079960525695456534581293458584,93911516579318920854839051615054106747247962465434,85080895838114635599865763428180501660,10385851615280202705440965206058238,460616676341022876380800357,769323143817807828878335164832179677105211342275847527,37931063953180034704744,7847146492377168735391720190676077126916082657515048117741,10515320518568005304532133278399361708546964303017876053639218451397972748721898420116073766983654674818629875869042891948051516724925033922632558079]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 6411802081487394443724143813909594074174797147148087792813848056318599703869280640244896589232812595780734264059839773923101952256127188816134118734245302083331129972632116183559333115828615065729868026039767165761214350387057117937249607441179623574112340239801665575659913842122604548606433828243942411636979856896025708836555326699891088980384747783229016338009935884163797416418608674461419398821396983600373526234510067260277481208302654419250769908548675075094911221986200201963173906038844667225708181702143121685609502879102417271003062294830996749292932010001731099256205869051420802363899870975081387032122965577941531486638602349522601760205303590985351093815900379945661390024951944522605488064769490888842223536719574926152528929685127736609323765747534678825246995402737741348070422534435453870958128136502333525923729491905344412978483041489939119252309626717667629517062775661163848999464182419311337350088451669702813712599040236821765332179488560885050246517904666072866244157094388977933993573651450227509644812968746451700807150183958945434483233167910800526514489585565483901608686140476608125193646484416837761191464456188179649002686866881237198096827018542917356024297203295844642488362204809586262762645833112400011637903348546384569753700725348290968440444296164007927479419027700371262765982373550922833788175111728775312335310419149059021597205559140375312180609455350482091123863899196791015890902514070200817505933924790729134330387744621033982946285508073159402605854358655239913418489627321637423681053653187823134269009680864146345749468518144585766427163657347231742672767554796087634029922152554370214260787029950733014826159762844328456024909321637348110870380975976161816864550516988431290555345740441032558262319132498686829242879583729978127674700887574017345175973827986904777114590622270412046940725720585523227482971580832195830651561202136718775781870574543520892806540115926938624101073066003861316486702677340741205294300692113448546257439396186675286952666871059213961329733812671576243765889111879290282828528605615319317541197130777769666705446488904126419301572040532944323511567762284509103848042709659964278839464398323940737354471824397483341367194923126787855549727668933679232356063452314416598809167228787872972808796654564095126418631620663876833358791468528087457652435848737851717956383406476200425621106247240089425634333772241440571596907587008280518619631860268064148191176640299274299724088091937620027385496718203850511415761019986320003718578407707211478242556364301711166117427251543345012719667963653204397692948057155652952317782511753990293201714125681131679024051394959404138374976802658462744045727460779994820584183634044259339640343862204852621658806294944691486481299654147703824257181287069)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [51628794648155756371370481381058829883449332139003665234437667,2387020430027470696815352227481,2693850619857224027070871643803,51628623008664679910735339508212933090619980068356408761656995,222465965398034580274718372,3723878398533872686337485448870,2991152077334816495581725664939,3119687488328099291270843737772,295010370147117773816506030,28883300214535330769677722660808367,2198841456864400490145201465008,461844935573579579212277425,379627944792857958579611314,28383014320888389893719357127304530465766481963444525346062653510289335989,28383014287976490598680509459607491570645820503941886283080083797826479798,78947133719417052544649375893414033385054848697479918665213623,81960142552402659311290554816554208495206963912477646198679224,79549735486014173897977611678042464591423659421803456945727161,80554071763676042820191337985755691218000036292917702467790522,78143664697287557406878394847243947314216731802243513214838459,78947133719417052544649375893414528615477833299134909632489148,82161009807935033095733300078096358590099254685045504335816381,79750602741546547682420356939584614686315950194371315082864318,79549735486014173897977611678042494315284557210150848582395583,127825732570982386906624686956110718903032840285182849524334275447688329274207032439940800,290413231804744997826272791357406783930009487392517574624953565680941138126529,15603727120481248401687586870103079758285593689585897552260963428663840144489044977347,45169180348124061695920268743494194042689640565813655201375088978088371908,646734919429464494445767687327492287326901310411448900139185252037,28383014287976490598680509459785919310305872947689492111962929479060432582,127825732570982386906624708348875412811187784954432160502570481226007081292854203875731147,422939871072418847660429916679993478812709195938587132726563055308,28383014287976490598680509459785984652496501256883046721525197536560883405,187009140617200258698825412890275925029013028555071781148458227170319195470210118105376465,28383014287976490598680514209933953039914140614158823596726016484049102546,232513653047103410984390778394089738947998913442106054678952150289546664421076,56377825827973983315669,422941679686903228115649722602536898198492154886644151241641830103,308312980876996044913452761,232513653047103410984390760435157218007005098519079281367487378339093494834908,297423351251339651318589150,2436557382677474330519436306143,3179183572322215534766731339489,2139382853850607218198875580130,2228553225847157128277437032163,297429254335577019732666085,2466273990020326920764349261542,2466271563903627561578576094951,31732093114755835897576,2386991416988733892787251750634,2416724952245188803124070229739,4040782583748739252703300101869,653316937658749318614387564049077163589534472021384220394469402353,6302295194155258683163193560898728543293059748157859571453,28383014287976490598680509459785951987383443418445126801278670645467424511,769324972166861586568541538244350881013391380775872256,422939871072421845931886639717621892680944998916935958155287242500,422944693210753500542300658657375752950439995443118299456187311885,1881890118967272017603240437521,696981374021653717518250292483452143019842,163510622254010374931683968393425200968,51628623008655179436419828996626179541623384219546374465038153,30992789678531565876407684022773578,473913090099949039000692555,30830530399284500387288126004832080,696981372966463282975253967034955984938834,422944693210810377437840303272713572183973843655140975319373490003,3464749758527012496163968845814820575399508429972604523464259022530389,3464757989264484372303345874760156978454452702374090850594550982289239,30992789678531565876379096182630232,27451998048306876819296,37487135018548069377890,307094609675629017053276004,31436548886215157983082,422943086027521932020382184125990872593804479016898084140291106667,3783299521305122723869572933485,139218781199998666204364634943507388860629688002420,22716853391916786698027702912460669,696982703574217560394166525173456816285572,257528799204034895367743371,18700092839518404178742604982285866260638960030691832018222317110671405595400262068108,1904751845761871142784129207564525103671854442217198614309329349187088074999539600,257528356446190115055904657,20122586814078138540954730405570451,6302310171990216378982281354026864424322969590983606839193,297422760919513692418058139,3464749760737459667113163238734934272509049491300538465201614705043359,28383135662045174380405309759901602694968439633297815950007359269202470817,2436495720818981314615835305890,127825732570982386906624713288402559573253159409023578302906584500497304389926424161494947,1904751845761871142784129281169214242298203101886135155181350188135524384405137327,2456294297195670428757219092400,22828642209829015607251277820823619799621667232705131765422256397765557713071545460657,2228552017807249618943146272690,19797810808792586675075819711539136,18256308061206286343356868947584961,51629113434178713560685455349231350623719855701225366516836290,1904751845761871142784129281163226835420817226988386996973876189237958201145763779,1259016059107283383700806060150284106089377724001091884316538473441830649689325143093316364236,35126762546024131373005,31731696813386354173902,37339507038180726319055,31436620998791220078544,27747164064665387050961,33208012896797813876690,36750166096499361032147,287751354254497071139170260,308310325320560923475388373,305891440447448977056442326,305890112173789270858409943,3723877189607710707967549286360,259946060457416992473524185,295004613916182279050864602,6302316158301502705735796680528131727354284637932033058779,422940876217943958171978099787535862272220108305565431795079882716,10385802025136883935279261779666909,10385851615280202633383372511422430,10304702149267915897954249730959327,5513815960464362999990267180602315949378345171989130400931304970594272,7302192384999163925776390898788321,10385851542738455350496850518910946,10385851542738455350496855082739683,8276074915343750101992632363329508,28383014287976490598680514209933936700378596700633620026188406321247234021,422945697497991305103915853218824923719148277604229499641522464748,85080896432375420562882314982115387373,232513653047103410984390781391995017059155748584223701003004199702473228888047,257528356446190115056691184,422940876217881101178808953654031570762763101701078120642119116785,279557723438746604505313011512842292617788685665438189232924737087961829681139,1556482495060164570167791331357654990027535546723232456985476888008790379531256305513241978868,23193396601323524474161993642081383899087523108117083298782277061401425154802931673087]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1432122067622643173705724832043326387768353794935820405680226927341134019828919536469868268554017301174770940573830051023265370441904960126607800145949818510690062513883989582335028231876553694236051358473686833443947332679497245157930945021535239774385451922725802936995174914301067377044773091682567693291473988941815274422956433395663932890222312806338260538440962611293535272274562958998417497272288030727389912446063301346987159538584451701069534419002605069366769021175412266120969843909408667840619887178805353627318977904018456153191000766324554750152098065623331876306893979893379461600305219144617180887326967298634518171197476811288724799636762785519869939721094359779530871317692504103769837146471091977639946615613442147429363088779143219162037580378508362779192646799046810806277297299262647139259881130254089563042798874163790579683306766938720559945934619101525197614119573043743020668374751080536540498339822293210546465287682043317376662091856205692447104292243505897916035886780532722388314806087461704936018220559953842413776107335033630056960746542229724860506619539544719267199769050389607825382922420489953608822353733619689210789298229964709373659564441607372155022038707575455256830483225055029360507582226876074043639863239033134106902090020348355985251589397850718397592177966994654580744181516393787298982694909987602457116895167920247326959977735739274118605393038842728111580798809442006913093570477112191838510339695123481554403741374531143539740582316433057929200922752495584862043565039009241738824964472363684877557604920006496499710544203700462272892929159522248597007465179314477536514502458381802943213590372299084806115104010157524377374442916363846878067717449949124225326044187980281149201593283773158251122856273893585507173607910088723782311217745893243465544841789115955430987662179059051039466359736012655267930720699008861125866169790574653433032540921853287311265705719087856024887208965467019985454696415277208591484275408378445211653928926959206038005307119049083984672827429833158420726062652833836876727404608900980460106939003533670550867145685824268960941008375102255986310803422292261339617760843331396859173129811173370822508337619153303958712486231254394093931819979153680776822560255090867975546514693270633388865475417692224418975894358080998284408784785742930714912485255498237598212764102529783534341616487154373321357723554254290925602099935338651897646095021594820658719511964499518733227321025283486488160725929900790182370277927178112710375256111735397197415335912580045566783080159479802224346913581882912873679881715374896279696094423029253372744024146230861949954295510445979078792741777620608810899994956944643854917797703096649565506177058612415484168984795105764506186676102939788419894731970294970303888934466250983391813940180109633323183461577235062901614964002355325456019950790125555057390957117959318313109320497415146862733665881169940258309868125484975259856647102757236007884744731400126387696822738203456262732940369583972554382598500160564486484830145233314891086702296613146194097161667108266920420350968587968947709119705648450458472184430040952789386472958719533458601878501991703436670974063980646520377307694152300566087350024856262643644956718028851596716391282790157089420738418475761115979134932673446459325881091107340685782428593024625949704905828700866967952869706736082915349600447667718866451635759165991103652595288440841566740775880463525857724985257346015221013908)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [10304662540022361990200774129494036,93911516628325564028731609045769148946871959857174,2545476756679745222442729482265,51629064436231061607198011422125495869353298310139333397227593,6302367041942463416966052664754838341582152293102455793739,422941679686981057828743901251280347908126272083207618473514936397,2282726176699023947600415647251691196955534748897872474171521812627461893097990222,297428516934256595875506255,221259253493999756571617360,422943085757691957290437823851908539861341569730194571982267656274,28337441763843861489748,307095495623888467509520470,3464749758527012496163968935055914988621448578246706787348023889799256,4468072241212074074,1267801731894731082500184090717,299849024472097779044853854,307102579389785554093090912,232141209364057107346565217,422941679686939149269204223742930585267734250416457220358011267173,137394891865125884497274740730019851660523482163303,276871759891869938404862056,307103760846235939498371178,168830454864515250178122639433836963949,295011107998866309462501486,276868955662447781113243760,769327529794732354184993148678521743376254415872108657,308310325320560923475486834,276871759909884330202278003,295005647204103772118820981,295005056854223827994552439,3525804362518949643507661449336,2971186666981141018193452116089,259947093583189105867466874,166173459780896683451999504693614684283,222469359995307095705200764,30911660040108546434440618560202877,295005499630151179220854911,226095842198148417166551168,295005499630151179220658307,2416680216823981986503558211717,33797804220431612356742,2416681425749801598933709662343,2109692848188682590625582426249,422943085757757807438960223679242584186998385060717156374391728266,232135009168210984311367819,2297888753102674166295080216716,2139382855178826843498389612686,15254075620891415865506705872922768,257528946796050267701946514,24339961226687048228242968230930579,257528356446190116398082197,422944693210810376706866417265580228765546500560342073885142198422,1881894954818214500703236728984,2416730996874286876269943761049,2416739461273719729719708133530,305885389230755488955803803,305894243776030252389771421,28337441623105835804832,328834907061401578908133538,6302310171989814922012564836930193458082364370789300873382,6302295194155258650491433876135163624129388219499551402151,2387028896198043255503705385129,67698567409604120615855641247026390397822412342655359785380010,28041933645486076700844,2297888753102746234881818405045,2525678185025909017308501944502,307093872112330767941445817,252573441607618231214372233678394140858,51628868255845724171287220782613960010513303853221537344039099,1263279692931679371526087973231215791351996,291384920277302867188099263,5709671416650001182430174320750046927195121857,261154690966963866065610946,15603727120481248401690883905627781839891625545759786664408669420370842576033248716995,3724005336778148101696511551684,290168910637725959495100614,25475964284228668315058909844973767,2387025266911773189790659455176,304684726615631593969068233,304677643984518454491654347,276876482852898320895092940,296214868225642584234436814,187009140617200258698825412890275925029012297804269449915793305060150872219116103834740944,13828062789775710001088009932119039520344320211,302259497341767516307957972,303467980349412797192120533,297423793973223811311675607,28383418772751172514396510636010706153895944046375863039379257023889058014,276877220794718876200478943,297423793991242609478183136,3733733552221550857218802591969,31731822944967077964003,379619974628471217819822308,37192095226146978179307,6302385000873646280575530477828385338957819052256463857902,19554303001731214255016497054394607,2357267558304716979222925650161,2379065194944471022192826706799874912453131071539304868609502300887519733930469623,6302343101084856102979402206546886042376107307909325957368,2476177509301538271429877999866,33832327020621847998572786104051965,6302358068323213233519705433901137735618018856621368060158,12489680591534613516787882594708682994537507077,305885831952613257985698054,1822468994867730253194719406343,279289906697023172663290121,211586961295182409473632522,3723878399419406447471489755403,2505885652245102110209297262860,17039076246625870066642097822869773,227305653713693358209018127,166173459780907564964967657078699665685,253901431413351854534928663,2495990595001978371718526413081,83086648750900355681845256570205645083,232513653047103410984390781391995017059155748584223701003004199704673862756637,422945697497991308758428286223690207755406157142838758286923573534,3060294170850177880286506002719,10304662507381364878620179015969058,46408252830416905764208795625849718115499338049844,2052667653062163205718950594942847404714305,18256298122621367925345027650791747,37339579100173347760453,15603727120481248401687587071338203072541102802791312143188727184440636406099978955094,855686398471319385935918866817225394654700122550516708651202020694277738477040511910842975651963778050391,137757279540889691803220888449577798779914090850655,12549970984436568221784291593397377267058888623832783347207609187942425080949515890569099148994939,422943086003002003366527962392257320159399532078998258185353472380,422943085855870454802815469526627028780280553942828929013178083709,51628794648155756505196731972953504581660793378395245786868097,257527913670269359289575810,11330118039871142568258698216624791912475994499,16772011610451488073078474793501454906436495749,226096285172231957805476230,769327529794732346208894888378631651606752852209740167,305892915628477941418535304,232513653047103410984439908051539300731798114953420690961318577656794818292114,2179031993956508213439394654611,308310915688428879440488852,33832327020622881016240913838123413,167502525477800362327216089487285266839,28383378301559955672532263680558076944603561160776963472102284451870026137,14318407026049481629844376046253218470037203355,379621450331966111025310111,2525623776427347999349089085884,93912185781349949169723454628218858035972853377476,18256159463666447011697726579059141,2228535090779595582482363754950,34156647478486546852604745595627975,33502710378242754947528,2416744297419774144179230386633,1904766323417377075813880523370022003630957404357879147321659036370152170158729677,2505811899652349206891457653206,51628868207951949739103563264444864537719417026085183924971998,85080895838114635156693484116245719524,769323143817780596983817611832903944588264765825198565,276871021986040802896423400,30830530401702795198710924717500906,37634745028553745443307,37931099981977053538796,46773449806549502104435078530350984275945426692589,2773131982339269646157919529455,422942684023180892542824293310192318073498537880805313545976064497,526613086745016453368454947911110387999352980323190937447966157311]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 36639274524263144754591141231389467169310817764156464958179557267855246788155773023418555157818294004557174341976025443080928881880755854376542646854026530469921565524164691233393450054068735072909788726521354007841391767387188430176398792591080367054225801005348052311440564876838666986751671561137731432607763321243275652298263577936973908419481975808217433918236126570861628814405665598652997330761800561678550411966137560834802391963603763545349023048140882088848388758598531740750580741190457785724854934292473691103079288739668552374569085448819786565945015905973560415290240682169391774279192885051847964083495040915224911718245398417305882497673953159088547546935529975549591219057001046091359916070029588279468639036051657269171851183771205341287509107368052669053598168726689869785589424948961197524967560879448848396809708544173816231471483912276191390796821435440736722493101127801739483728250883967146254910559564936737068349628684112102791851202967027750926333915287224940227168237301506486273288897185024370930082523377638674019085757466025915389052463557676272792516748204429844871604797946566420868285382362893735862810930050642030220074184835508248764659385520418265569040228798230496116736028961611771033534593277935777200117973400350229697652105362629464603114642623977801507890055762861550656750646571841541905719616832562481673669429583815568584277215466736738063808632027090764032034671399942615661320877458172361529377182519656342974530145466796884259203259965846969583603436743727854470949932914183354351419839619046228007322653862449970706569218547177559010632078914355420570234344816118469090425214769004286697588354455350144254942012806501881471100758610940871142036309739769474626310171593498924419254235847052846784655920539487984715357748319422458166025903223117736236930795659386555280424981908865772136407545780623965035521429355460863511875471113014606004892974340251751620955238170350803240549689144459714388128703658241845368241725302791590132917984105512852872289317787575171068827174468944886201096812765250303839548097257131318718357824935507531024429736824944078471014940452612780117826078114060015194824199271490023015786578374542946816831421733402500868735150342334983936165934184980598643158847960601405532097188233463157555248893849133807713449341049323263060062076818803770652557074124143221558241974964371331338232494873376030944056514892363669507231863553622814846374324726802382923634542334201994775860657022929559399779487095899646090910315428561924019509744686371029346764854554357914938658986362103342487747955143831508500377840526150679293941010945195146123600151919932643838256226483742942294781481102259915261974916144013345673578702967847813173715983939382671202973537554143094328284835910784546747637502487709142194055086414090600062370550513781591749969798188439785445764078191983724001224964915452782353830801201282055988646738728588655876923483069523458341616557463742211531383192087297373319468215695137408493925301581392112965024944824336030890772273512402754565599617584764966490194815614844566530193734845776799695544725941209717406947086820187416322451880548011270131955006205314441950106661378445070424478027443891857233994438196643571261898493082609467472139796582947178329702065112974387340404369580905806647795674640670419996956213816465034025421615274978330021071779590062027118706557620889727876194519590803630707824035431489120479536532263064324782044545721054429821762572705515133055135043847965)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [232513653047103410984390781392726347931341867625871091807482328749278957087246,422943085757757807438960223679243070994539433643656457706001574499,6302343096698700707139682770390760625795723792416689793642,11330118039870736900258375333520554983353330302,3464764570479244712822981767792943855203136923329170607072486404565666,257528208872237526721670008,16771162297569020027418616557773287077579598713,126291913823769722112944677404126489470,212686865177167964631703080961911335808,11463808176186391666284375159049043125607836548,56375537992777484184457,19554580369215869790295793657686922,2990958649646598173267846409101,37931099981977055898510,3783455489561139172874708822928,24989077562166415892116873770609553,85080896363024182732937443270385380247,35340406045326213604171093449451670412402309159293569875765536248301005730,6302343096698700707139682688973881431577674854192704301998,47375814720003722128303,20608195903425058517593001971985330,1904766323417269226152778285391575876866369176187490842232018857710292023492651977,51628794648155756192888281255041031778453385581788004244040653,232515420339022122333102818040963852156537875875854751501845346211022893394914,1047161831923997568512658036239872592035181315233201606658193548069232890083699078272429894645,232516745690054582314272889435960689293625840565074354789875404806696039885823]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 969432119654015324700088962733190623749449160547914387374229923503469062571664433767886114388326806719245747963786803161611417928409224255428093231181743353271049330632441190631426297635562772103808287584358321926779389156318055940361236278343020216865013648665529168269611213260609341300495943399688016291855691660835086445545386633156644431536088148824614535111975462844704396636124797058142337201600323587167815887016868138056071559626838424523789432159308926746808892790607794283266356997132651351356363021133473248745306266940712898256787790974821686999794267600142517034188168511793530223969651165775342007774047306985765202849435519328064058993095675833927730125894860076039451387751676466042741366839918497937338277596367967323071893636052964959572016999781716922872587071171215305424270835254257194065879226518611841912803624720240458657255194478539486591140761710154922200656663606492312936154470263638058967373105965748480166241428814158824517647618183645068098066898845176141071442577252740048517422862882089398336538055482840045758562015525793536388545171427489082940403657875103782249875066720672619074148678807852280037549135633866702036372375675399735428204954545301060560769196477626253923955602900204153791507680430484347472107846634704766821619699008152234661041576006469963218713884165150400093569561973665255981400371405796497233838784427724149876879703906278258086613325948066524366369467159106967016965719621435742510561553844625299312267544439192941790346167173919785924502583142999544840884815368523317698190498153854717108968257798551705752447796188849287410176673200695697820775059461375430517851016520216707835789036035616851614910290111791339629634311860742562251508732570576002144838234967371020848628738560444637283588644782412263639057170821326014674314075256054402619114888860889899078768687703807583396102653449380552014938850629853930235569198644037069989930178363275743895843279497164559818593391187840159927248262691031579042020455661140475847306556549887010630177337391435809298389964462712217100861921541932221117836596052453956193446223415372797587884863371006328357096654244402060724583416360933754287583095503378466403003137360703067499034328872615785975209228015166448538745666562588818073169732117017677001827710151211865350953012407330335275291082482275583249751817530949963392704608536395005572053085265306943191424782745109162270524642091684721834325681583932334590374889928361574984150562406349613374725416518955584233173894659804342018154754578615291083797840507503510075108386859130653095584626956800891382385268558296853819949223732366466283308961452966849720852101918099369804596003689782863529791080237123526138163974881567627500185802581872525132167112822460364289011004259497524758268834995621515890172874340662570724277736883778450887896251900231918971574681612)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2297888752660024377121647537192,3109852876785516261938224770140,304684285785520988619189444,304684728561435147316407493,34535439787401395219654,275661653156333624854228167,30107680711777067642056,167502525477800362327216208232658152650,9637101284108526921954269518239017747199078210141591579856,10029420142570194469694006357189496898205475425420593736913,9735180998723943808889203727976637534950677513961342119122,2486073775323033812324343786707,1904751845761871142784129256604379853306346885935778509797480887288066423887834324,5513815960464362999990267180602318608726762764381549707199107541282005,673073237361372436522249411694618646164348775877579394644934700247,34535601934582582521049,3464723423825255200034241877328138468472585802253942766676212636626138,304684728561435151879810267,79750602741546547682420356939584614695988094729172878466133212,34978377824552023928030,34978161645170424458463,2495990595001978371716375031009,1263279692931679371525645197321452721188066,15253956775020424180203468629650659,167502525477800362327216087286110661860,304684285785520993182592229,11463808176186391666284375159463398481924992232,51629113407228256476258465763852311237877828655980315575495918,51628524928948237081540295384220686312526425769575273524014319,2466273990020272877568820817145,3109777922941762106782305299732,769333741176549439099969883507870961574885140244901221,25962752094399687247816815367073126,6302382011008143745197536474884449999450509675851226197351,51628402230519878864798573812988949009642201290406319935991146,422939871072418847660429916674010329941762064895447134755820285291,3464723423825255200034241877415273353146384841114881996909244582538604,10004900213916340247960272804755147567906386437722489498989,9612581355454672700220535965804668416899989222443487341934,9735180998723943808889203727976693151589488352218175516015,9539021569493110035019335308501453576086289744578674437488,9833260713339360695824137937714312939341087656037926055282,10004900213916340247960272804755152404200032764191931903347,9710661070070089587155470175542293040945234852732680285556,9833260713339360695824137937714317775634733982507368459637,9539021569493110035019335308501458412379936071048116841846,9637101284108526921954269518239078200131535374867867381111,9710661070070089587155470175542296669346259376685777694072,1904751845761871142784128888787488921031845214901432042990714345331348502594792826,23800480665438713523931463969203651679860775975947411171069810541597427678571054116220,78947133719417052544649375894469273355334632222244113010830717,422939871072418847660429916676669110491499636325113700829173525886,3464723423825255200034242278861362010344938885185085475639298515185024,1904751845761871142784129207564524007010266979210433275844924775270478192153079170,422939871072418847660429916676670084185846168355214119379211136387,2786653349059824030083796574030457809999779292271610813564929770944988610651499909,4165734699945846267123714260948334524300525868910853686303680682044807,3464723423825255200034242591142580166285828178186156010301352842145161,422939871072418847660429916674010329941762066223702793255233072522,3464723423825255200034242457267326257370434140959823509508765073878411,3464723423825255200034242546470310374319537181851374274854963113110925,28383014287976490598680514209933953041908956203120925940535227298157440399,34015270720407723599678511131580042793684225512987555579280103401604296081,81960142552402659311290554817284434680197591421265927675850130,340173277405336731780339446974152621621216345320718441978829312706440902520212,422939871072418847660429916679993478812704359645012863851158580629,2786653349059824030083796574030457809999768403236112742361326590968593298197065111,1904751845761871142784531726761203837877395696503880079308307745495489775729388952,3464723423825255200034242591142580166285828178186156010301353110777242,28383014287976490598680514941264656421385956218312239418846095453356338588,232513653047103410984390781392726347931341867625851279929969928625440743730590,35450833960540160867464940351245923525886700623301334612076433976654441888,187009140617200258698825412890275974080844053981196632194632299953025052982778747895459234,6302379020045578208953599549313416910700418056834661133732,28383014287976490598680515306729268734905808261803218724349939783259958724,34535439787402737397189,422943085757691955098140739141903133616748628659577853814429363655,1904751845761871142784531726761203837877395696503880079305889303416332771575213512,30830530399284500837718460707810761,302259054529776177244974538,8578341571017457406416982462956384493542013168043366668485859472314943876816908814869680281267700,5068874812745580952997167889391557385021979471435473608389651914862079]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 181921452784248094167141874917180340981914195242148782660783470851069214757121235768860519109873596554889955901202701948637033480102100890716510940645252258815105282655341490985633301964651301191654588076215061004018690744212661670893606010178101070245271582289611313289537568984362768134478533249667011777857284376327994142411046583305311839665822193143639429927397123706727774487455466940489357949526110676787556568960005306674673306159556575758230670137648382093532296700290441701902354129289748253265711068494515921844272579161047080278984503706833891754838729904403531043205524489635177328798611813754699343905899768234680063787373742184733870271110084819364440905642513512184416624248661529483888884527234076789603194307339110378650188111939543932842960263829060637101880299333419388587983749505186340741256436479383320684851028546576646893163467848068834074199301281808856190072745470676303973269267202973592742387625338886289513501190870468381852780156872465782701400077198278161191804135136722752444832739760956999442665431304341676653911504864462925143623402773560758443003151030654545727162836876280125588928019007780142684637677678382117948390610434069612784317969494432108285995607540837372296713859707644261325997875434061722962677663408026795042105128984166623864565658683721962462916496521426904588160496221995522992746278113009253160972170886760029326249538765018310329965781561513266030178256335894187264562816493550167673484843608897881391335385164917246764308115749039624563565033677614310700082094362358445516255054673831152952798258719600687229640165745313084159272575061665736800397338898017193350571113405826124730353344562058357560836924361719743052038814955569353772554987524615309104866169703147043619141997282719774077955519135014419672867168879240505333454392296617761832340368795901172186942096639143175524828868696593814687511252119469218346808740574039679073392538598338722430817360005762422522375448375353810060840887126058242943447500607495849174926290080349732885471948600886866908891361400306822403757915409735287502706929223427408309573808430001444561791785331165819521536951079927481635635186910498715830431837759074933720943190194328007554360219694854076289394270535706766490906525825669824782152675407296342680152710045516781709435922275807906955735169767493050018123503472165204630111772744251243313224517078910650269419543385146890036903997878638955096331057965673615446006841778525244448680503123597278011952273610782417863878239413630476435666969803816233394313701571795235082438086936120055357395468139484816991386526154721119392705563123263787353118871182461850621834347060781338749400728479201473294947092087574581369509447171826546969641812967605519117478172131216374220996561712564514261665273331464341716231819663115318039734590734706388891357861974223507117294810062797602280902774539530662533651957713459324209702536518181560758239858543166144395994454042652311680619479228455313936491477415708178655576166429466690209333179150762691851208849119154602376580793334614012720932999159407071908091575547466191475259098388226389144721289457532389632289202559794731422383347020730128660480780126173038943242142664873076517035657228107073465479911309344)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [51629064436225579504181614844781104192845327555453434174287409,252573928623278292400632431446867750452,422943085855870456264361751904069974110371781407588982259944173111,93911516579321580122245862350685758574502090288717,287758586387105632583102030,3464723423825255200034242457267328250968949771406984272760989418663506,89893234766345910418460086647940982112835218091605,307104351142046298204024407,769333741176549439099969883507866976825840491593215576,3464723423825255200034241877393499270402394766013439254878927920574042,3464723423825255200034241877415277342209892995415369384516872584441435,25962752021863400093072137554734684,3464723427842821031948163801277183648791770264819066462806841687813812,232513653047103410984390781392726169476368984720274826058052680477308141612747,310727143599617568053800653,3109834742898240070094595469010,10385792149422749001145461331373784,51628402290386274933107923749231221795745444912784035959549711,93911516579321580122127008017360945959046636547858,81960142552402659311290554817608953238690097932885128859889427,3050356800613450082207563689749,295012731564574978445979414,6302382007718293026886353996632325497849643080690175487769,168831915257431469141022581931340967707,3367340786148932443003937238812,305894244658825940918251293,310731423983055112666361630,279812878904908067903166835543838961441,25962752021863400093065534578929442,51629113455130799739827478675320233563853401268767599885725480,166172485670591416561270988852358983465,310731423478434250561695530,3464723423825255200034241877415264047171190673315907521743347855273772,4576211425201860399,8999583139108317156877197154944549579746139900039488876336,2436557382677474330521583988529,2139382857244862179753859854130,3783299521305050683868794793779,297431321127621364546645813,24339961177118580614623372737949494,85080734083975371739830841334800854839,769324972166845244374947360596151465391675944702750520,769324972166845244374947360596151465139474365570002745,769324972166845244374947360596152351015535467856047930,769324972166845244374947360596151465211531959607930683,769324972166845244374947360596151465319618350664822588,769324972166845244374947360596151465463733538740678461,769324972166845244374947360596151464761066443754614590,6302364050614522547611309592683830887976542259455286751039,34683500108955326230336,34683752310534458978113,34093276356190658506562,30256281531265033842499,34093528557769791254340,32322316867520503623493,28337549971198377373510,307102579389785553019350855,37339579102378276826952,769328991564038531123750870977805001630395050724077385,33797732176031713472330,31436548934596890373963,276876482852898336198143820,301058836402119036642307917,308303683645916501410688846,280504588657459513487667023,379611415068972046080716624,18337199978859968013561975852248913,28383014287976490598686512213322668546361749912129837184472159574948065106,28383014287976490598680514941264656421385956238124117226430164265474142035,232513653047103410984439908051539300731795455199037990219031346717987498635092,85080734004695224972493117330371522389,1687995946017542724742188712394883097898838,1904751845761871142784129256643298181566595489930709947236835672109753800737107800,6302367048885131531953329213300859594830108959265307144025,3120134566063294672903681010819556369917919301979172784405333545420104431112597342,422943085904910304070926705059898420976441982059601016644127076197,51628549448878717812803238923386262347203191924156019722596207,51628402308353611088469014109514977392076393943148099211276147,232514647343474066113824170350117766792965976331143443672934415356573896847266,51628402230521340990922137724294860688980242930945073964396541,1901700784454403135268959203327]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 120182241553804200411142355443453159990024776040537530959847293695482063768724859275658231400816709482509743910099145049566329206853055178179925759303656885604224159743626803938042351438121296145816082244789314378305716845293749555879709503128968573101766676534204541069268819052219703101748766962454579931297532795706413631108426848316849062664267466049146153857520703608303483925677845535862168894661102482222107626513157795296280559097444767444447457851304819985227776061081994515539024789651204794976287423939383104068669573759146674591010230199886895902366772044077056409293839163533272796126999227581176172618342700907196391620953523283634899303421139728449883677161255730270608893035223419525498607166487344708481402057463943906207271944541682805531223437080223171938630859139561026720988764323183892097599879173734966795985846414493048088111585316853553726312896811286685298310494531491493074006690746227776731038905111284158070403492215113017719801203834533452110300623782431904910757029664704577555889761858056033214273398985383842500962066824655294592149340088981856603993400857864402497565244275540981500607367086760876015725610840741399116842401008816094079732243330687547754799606134767263566205929425317592687910158643311812755802930973106616603202733236694847930192644807134886355308575639674437041227047517283903415605968251501407550291679569813348990712778151402362181140906357194724926255140249408406669532317912003266001388051918317402825490813333431830314167131279498990110203869566821761327514899379276932202708817518067781411322277459541605185328467947143730589822130514482287950578954630724841254232963232534646677918792789346310488207039647212391002106502359006698408387145266178078923331283231032615072633438282399989382319641940934946046265901580395285647022200875547009107922326371880385880960013355387947620819314177258425087638890592763623754202025825457977838022967262648525771168272153511410070669108109646285336627069488046980491922440092216370135791229509822857920296415758408726234096241221137256350034215787292524833605620386563430946771438929189857537486218702892578022247215752110353367698286943524823215170136165612444657061025233517441251684770656397355206527073702802129298507663506094864380357413991619015574594497966255110979665907823829477492206270672678420017750523687734424217215649383105808970327541485764742331572117720008969470179086978086754669928432122049929415751028898600100641610268593634328453589664160366743170120092123999577876685295773986503762068000688385307154985694419450940846151149022633427219227918952495624363916256715332210417378483543457517654135977255034586600813347156392742598799831229039760919396311623119114149347169384189276499013037452670165201812161879648191472049951340035596401144726441780584947204020901037238360476691124425002172939252106939130219963808161817587767372733585978253589447006778994497385562406146435227362618019481173050938225396683683124395715421072369679484253974397275921719839011801503939067082347895471520856972110735215000160081164253790514323889391447339398569116275874838288729925482566880852616395123338360191079682699237763488962551542468306)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2387036148129485328607315800068,232513653047103410984390778398840065404014356780036353387166876225717461266439,10142403234178928956058094315941910,13381971624003563297959823989270695592199368828,28383014287977294435579414919508914128654295359864701200613470250173116567,51628794648163794853383250008858364755008741555057499299033241,301058541290275639657803932,2545505776506883874185662705821,10304662511008142319449672326230179,51628402230519878864798573813475756550690784229707651545837791,46773628239752292383868226116718351374027879919900,41524370745715857000407525510005126217700435658397409909054832606346228117,5136292779963269299731726804075596710680728024901606450768031341588907,51628524928943487201251637722710955252847229148841240102875566,3464723423825255200034241877442505912521463338491465523618608618549679,769323143817780596983817611832903944588264765826281906,769323143817780596983817611832903944588264765826281909,422939871072418847660429916674010329941762064895447112763171811767,3783299521305122719464814522809,51628402293379430286296274058884393693201411392701758900023738,30505942512520507678364206554198460,422944893857329671743018421807827558022710191569989105221608321471,6302295201828543736120150641953656503355512485164858225088,280503998127444381971788232,769323143817780604959753543542203692971143591930114506,769324972166845244374947360596151464761048848615616973,36454819997761696739792,298638475717465376837382613,137392617864320265004410682241026827583574990696919,304684728399037254392525272,696970071039894946382862043457019873472986,6302307178834461662877541257112276844699874533043707589084,6302295194155258650491434038503387639280602377672908354013,2297839181978405099142073561566,6302364048786173482963918219546120961612544451785203823074,51629088953161079164815634973416721345193623724663997291999721,278653097741580071728566363188076833524634753060101263496613459113557201400298,769323143817780604959753573252764193098412420479857131,6302295200732417508129949389262311529698268895679358448108,1383075036498725912359867713892856611615214,93912497991788045916078753355918165242512688820720,769323144754460908612310318991846896877708759031624177,769331183548684110018889372363235284816504554983272946,2297839182273552999923379876339,232516745770941010962671593953362806377743241855376734289399309384028444176892,28383108702096899997458164455817215086485863945691754782779796401396396543]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 258191610904095494760155614456185906690054470519861970681398263985385550477012985546042404473037149790407579880093513261475135366363268626981078700165403988605728055911717399012912665370751201353985055352346234255600322676189783677997437118349159987966458901090539959799284711987848638526469005542362228080976513339391072887332405940328324783310286886376448737466004605596474429996209032099320036812099986741116817855212768583753211599043152028737225202921591196773048938804673429107873799990313805448280686877523537677964794623862320744761395445442413602427762253588763857714306589067660136725762657443252551887001597334008218529332146183197060861165948433158149249129008821884879424239860710895912456228068068802482862084396393741881177836268903133616502300678481041491853352379212222777620692120950934002378461177867704590149887971692991408737065755750660731010811556186449652274066357990842206143882618314934546795387379012750813595472725658755812709465423807512173074091349549797964094348293445426352493683276764317924164663310987465126828933035697758133160438425468687152764741442020246344772406756897466222812453956454905800869210943507436425056216716722181078452116374650261013277900349516387963981014018164036220732485591954956314276984523749952574114679335989086044813035149787433081753663747665556828097372104446469384138652612504155285002480204565210538169788817012128288686176934711124060643925890041831340164853592764863263086814494655759462167362434861650542236524889356037994706891524901004164431098930008570636205737730998604379414900394282518905312507239346828084086214788724090629957848682607475721837760209033352556009806752803358805140877051831727205516868292862865752944081739410004523066046596398242372263839478566188633468968353356987909202062313765353021632132384104751139342322412904733147925858488098776602922949517934329542433304677831788076662776681140490317852935424053720398183619372860124319512728120089609679594650909146647700467580585168958646553658163981511994895922584055043594237972618660327049807860644658619870541122900872998743438801551785262525248605479797893190813419232754763930005859147552303939633827238581892315929705721756286347883291871953794517322500852795415080098668856549795692767311780721380155413129326488468688639215435874535521170837027050078454726605137766001222788667360514803965741757716930395368360058522886834977773352996018178373030087699549378741428443553088357941625932443113123720035892676146977855437081070931172668194927077378369295229319138002430803377443845568140854184007384496236022741902462071750108143655317524932450295099049547174171368624308935752153082174400295046372711574917550133620431724984073487714822413975450776414387889061560634278859252983525615066196079745371225476289271719066429129269940804814461224394847299015720367132306644171997127260773722926218898213026095964832443547680842387757150384944901326059042527634419174575964636364736925875751210345101061210032533856700322098585085922130724214454664615828462478057137291252)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [6302295194155258650489440034200868676691039448752685068827,15603845721434269460180599234214570362120409857438746157973398775328392658914212852255,84415795527906711638728633654242095696,3464723423825255200034241877420725848008053800841054893374224341086804,2379065194944471022192826755926535918059888065284667312958645512317600744711434855,15879764013819010938245989086442652048254218856,6302343096698700707147659517688172668443540648517476561619,1812561849104189969186604659451,1709663027206322703629417752478875716596479,2990990087325772395229620810498,310731571052444011618644922,2545355851404225858068345697244,6302322144612387684415934430515016363533688470339763581924,51628941767727679318218684320969398416103340496211836851729387,442483380261466877296325618,1307904923936011956687082102187497032383280780206767222337790913094864969287347436789621896191]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 29829096758249050854925409061303011900060919982649374597869297144938861888088161897463324384202858253594483629247855833185896070262554127172283198934455361819980639201122921190225439348000416533430341217604096046837347343433977908239501981349174661454756824075260399254054812765543914205290824704256953426849790603436202833513760105640322972283802808028149621995053401722790333635432292145842444384044738685061918485908765309589583749880018548989954022947173456306152815493571687816651770140359457146484491304864047386339334190043087752007461766539762142432868304103867000151867767536532174112040404096143014799670917352190377594173386967575491749930161610503287804549924448510302750045718240912797933052569685477816069952737218740517552289799672790920109713689200365195852830629169810317886334310227842597240183066576638700047307678342119239633912378413929211087148568070861776697954397414621947424840683022553197671490840437133718290569679610264574890496202891875098185281012795621238627167838903136516373329412359755759137938691986619833094197676103995419178686190609690830894270347352936297958225164520046352594779048843812475022403347744684919202280596576876763315546458211626606543800428208535619910032353328594421839573183851148233166767328894558187684620691673499849157993048159668116727729874534752078546907703968234966293383200682709742704421059185968555518619467836039450194360457875127504641815555884093848034540632255226812802813733009628413360149626994223315216657789972565458524339734939420169948424130277555690894881026431027565787715255254528150962855005930114922587072792980961080639245708564854628491445699393083305653658137338717501017263070253217323565728515473791055941032955202821634906526884293232126388951645963161542726062113018774378828213881194132075858002770277128201157672573387348720910126012995488140581851575361570221373385643330863286182373473512480568294174076651428761749119431140919683017749299388608650498825110582355625152800060292407723363358842321930795873888889962038493758686083095984322262242537333794630469563667653647737205323818978607251483790552403046848744373465178449392118761327903942423903667314562886063408084873686251066816205813921847252687606039594908156113197138073578066240002334947953528857432550876929466955337937815520441338742984748354871739813073447714799978348364946283482626383472304845981446809799121253251680910885885096419065408087549523202793490160961130211896101317223784009331473147734664220221013168932759402784967402679948600258840877569454097576067137772132876223991030069225434195438836653646384691713494137792962459568746804845619247356132506218481883590879343221584329862698178295554728918314499994859563943675526723448275840363747013906463906909141626562663707350917908939015553524743197102718196777396777287633009088842893208063779504709655960527464)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [33207904783999414318102,272040779574428810957796402,51628966353517808734019203356226338545061994997024062681920653,232513653047103410984439908051904765365893029358383798743394690356239498753208,3464754697251131633726271264806129296084817692728327348007122372932851,28383014287976490598680509460009013886541704701302786049106361037072839932,28383014287976490598680515306640065758103183097186526766906139210318394720,769331183548684110018889372363229233437771648304690675,1312281021790064062523253783803557381322233,769331183548684110018889372363229233275617871120840187,23131806249908348621777627457398685208681068030892261812618143407878475516287203980799]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 19351916078399841387742064095621416687788862048434581968238082798679939065748646235993658632269791927603018037405008979203838597975678120824887853684955068496534936851081574310679558445631206457642374830020675065609670981170627344081701397628681023696195664553898724527405374644555082900934964330286665048702742474309286669629086574997161096784696083821338696077126093889442922655143878178619570066482303336986589884431828794157378510535820699489672495988225393101079184257431709852579955564833261917754391941645348353066426890405571814509335453755864029026382958867169521315392061936961523810720713711428771491657307303543588625201542617254020402194310641907297613948593729684717818700444575294117485704010363061416410210213581433008129814014922278496513060869481252190320807453297295848070446774162079473259293956606481074870090405393697895122919701986332149657308200767138743944484170687222690693877760257552489294716537018868132470876843426763950460421006846226648696289754656968243728000016761806815455032811480248068571910826439901425269447985197505800602512355457005824179672985792512379899141654892170531273066078519039670397097624170156991991016618803646524416078283498929545487213205785111474481544588208651277010625544925085153230693922109228504133764787065031477555142387644170744770663512259028280951841546965571518961502982252445091476934673726275753798410110806113884392999417476394989463747106670230802721643939674008914402949579851472316366230110092295214435778746481537370681494131292940670528448290044551352198331848039528256254989451671379773951037349144930107877119485397504775048837093097262483768154398664937082878231562400271778809674108214806337575247335710842653449402838182972204091594547989323937879450535103678670889749916119966995650820532220879414434359649060153609781623178910632233079915593583090613648587393672939590318422130769261162654318519364224815892233208021529740048216140405480969860161711624976811064892234942121419183330173752220616750472898727014340328038697223823113413552979628025350492611534316489543042009361803099264138543663269565319998608716345646209465356009153373458197105651777756918959528365648173695844697391070756961688704350900672807488059928937261723125912540080848017228331722502222458177753843046849148809590212545346030878546414334542726721409486188971025988199702816514125223468020075704198350268085220002286325838973253350199472268431810552297056551157607675837151192339016609357662421594345137908406595202232308258874278592445286912667138289246061178313927350013781438997677945744940038428553010893470093849556767314325446532174558047587033655867493731594640680714883489989231689685867804129800716680578548739148359132020682637229140340152822075078451347885131257893533613478828459491535989680443511570378852949472292296483645569257170676036838683737271098154493)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [232513653047103410984390781392726347931345859123337689333872262644496906106370,6302382015758023908612012421574822385350128336413471815227,272037974930653506043426364,298638475933664552598550079,769326433668504356007804495912477582826558258274383424,6302295194155481734179298012281362079036318616480581432897,51628868207941717978637172978290482703794614796151286226236997,43204940484966876809023267388385048137,310731275958742556494411341,51628623008666141680046948337500087661238734813036902614316622,20852545548397884915496326674527825,6302310171990751700324185937131108490543282932850758006354,6302310171990930122627967776293888975705320022359502239315,769324972166769015807114781833567059642441400044664443,6302379018949095147249519980305332458124260940691853817469,3464749759933990644981474777908831866083094767942795024503679575406336,84416119937478124540857959035077736195,10385831735697826784412456428418853,28383014287976490598686512213367280928453738935312107369193403324044687143,2436553755900015493228981958451,2786653349059824030083796574027464654646492929340142397998965378631430560572127029,769323143817780596983574222924910726972982873201325884,5709682305021128614982271691762444252172269373,25962128094038380723412692691302210,6302352076164760495439772805952500978048783938693002180420,51628623020639859576150630381415549632147996496163598400501573,310731275904538832265819974,769330087422456115165906741891659537765612800854734664,6302379021506544426925324501806243579041716247699874133833,149212574650056473895016362027903248197191619512391123770371483553010716637469170133972814,1383071049788908313019821081604357647972183,2379065194944471022192826706799877105285509906842115461463996696884480184008292197,28383405299363071166986739169835933835919309655400281246115512182821894040,28383014287976490598680512748432326600706636975135004942878635714279651294,207399393310001511027196085064295579458163761540632630415419227488815563292012697220954090,769323143817780596983411914082115973434023417446414315,6302310171990171777491884292760767057817100366633638311916,6302343096698700707144335960871359871108543390209849866221,51628794648155756192953627433515488580476845992997287451965423,3464749758527012496163968935055914988621379246349918474256811291850737,3464723423825279761874746415623083352767789689288264534471058824378357,6302343099623399067136237893597912029727224539440196368374,3464757986050338588518339068784441482062244488083657673838602375935991,272037975092747905303885818,18580588895314337353836856132777979,276875449727126210991503356,2357750733995242871654406181418381948041215]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 35633549907726207679479717704956542549804264018695404988018307720761109249913810057853206597704443665542254096776525232395563243360619362333408327879061942838946722957660988928262020853136097458809592505066558537441726080291249838051637708843813883270523311357456378941496922004159904136551813276433947940024374103057977065447703771523284993363644915177475774067946389885157235855528021189432625755952595297566058020278092748941754112844009704437385357299857996392754529610213629802931266477247145877755891229162990116128602643344275287340868455369413641215687421941593390418540286743931893772551295641945839183626457426211171187670319494316394719067279307702085355174442648522400302427226597766319678929986808820884278005963199702416897890024529273715419373049020795387890192334100846044759909775140335397514113466023680203835486059479488369715505919120714376859847955813505953490564913845822048469450457095965072353252137157754863639304684443479259049432118337968079331497714101803044118203666814529777151875004263479561357696651047113913164831253897171084404072970332099605781095753933907761147622256997378414958791676842767205150602564753713797844241939101398910907566001482405464610555954081860558872173252858360227932879978904411108858446887108993082690971260298556118062340806605574896850537823843387195230520170653186386596242716788330724611565924619488759051808210098286166446585428057644985366645697638846745243788406665354049912574198371168890793757812346464557640109767457854651246899617725146628486939028448425815543841546875125764522146989883618060517476994417849909053349714592302491469726844343466384218262049277896787051397135629215331226624748226959780005150255017268134201139113002947707525159273319584306281511193625157806037628739629737516593634564787349468828969400737941464579849688573920771582273504656606733551592554415885007767245633781636200223182198264104015406632224741096198160348666912284224456354069257772937930389747646770223309531876154983016675310348011829343835460642790158514915544684293493252582732669240807777575002317737065931707332685865114863125996631451095718954514682658816288034914972950318863045277144820456957176731091538771100055246001121314689076095868289438587503173291074032366885690383150134973525935147720386070937657352066593215809280961304602148368821817629846205851668934046199368975854028355037685841261863308324701070841070198650819114266663399139083173234767783987626399385707243468270427838799699458688639050487662985681326516507918410126628792166893116714876347226179457659117398191336424677117326137832626954877525390158114508431891966136676833156970971186847928667994448287422503828056165343566490588124282184787831428547199998182079354790999946859115693393097552191383044367779220460256812556705746433636944197110757445732822248446514096580339898886117089694899464058627728061967697202214226149885117971659976108512335087905030170663444717991850602551768439925051155184065601545756409187743180655408)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [253228319048638126180440218127293560833,2505862675569754654075947464706,2525689059306906763283541833738,19959792747151953893161249061419020,422945496483628177813682297497523897586421268160410802386447382541,307104349664727064778848271,3909590726132742166,307104350277328781467858967,37192095212952838649881,307103760846235939498375195,24503517949301797123170526361597981,6302352076164760495439108029576474939427440951285733668894,6302310171990930122614010152032737835479601009428008286239,299841940706200692461287457,769328991653219726535636446657993591159284099693426722,304685909207006681148962853,6302343101084856102979402206546883622752769876493677639719,302259497341767511475599400,93911918172426841013832815043908566359246476949546,297423793991242603572082731,253323578220958297620174963497342162164655493621035432186385726206867627718704,422939871611908170091334763427071355426239881716079395285293611057,422942081593164555536221489426337194614690400634212413051602483252,769331183727269760637154769160498982950723161404225589,769324972166861586568541538244350880616951465312008246,2525681805752205270285135591481,2337507670653596717378963683386,3464754695041371104592120568952080662159360274274213110146231344314430,85080896432375420562972393574148487231,2693845784153945568554172954689,28383014287976490598680515306729290518962630672046928113988099684259084365,14318407026049968437385424629192519801647052878,290170532924155007509903439,3050424504739119251528302049361,9546239215172788418416292318880730469934714264704066842467739262319797607637972191457572479776853,7009572407734861036877140930099804178978202950708612639860271113834604102671995030601905507810856453863323738,23204334446100956482164211436697692,2832481768008691151386056276062,1904778989833893529835829619346513647737833127126396541955086937307304792559695997,93911516579318921341616882105646684804282651523199,187009140617200258698825412890275925029013028733510414497117776146735720485990886726744243,35450833960540160867464940351245923525886619246070076002174240737830156530,6302295194155437132680924771763985361277172454726892271866,769328625920818780938782496053328066018129869079329111,6302295194155258650491433876204494310958467588039776680280,284125167235591924536392025,3464769507595690115475574178065699695525549119014736738806808542722394,6302340103543347453454494865677412402600808466553437960622,15603727120481248401690883905627775848830503243254966912976096597837383700140436273599,6302382013200396043282932314718373926177162855436195740136,28383351381116245857484509777781976518992161631119271375824075558462339571,1328616569487374381064449718236716048234999,167502525477797944032098395521333770747,3464754696447662608591562582348642679240646386318341605179627108841980,3464772799810204438526451844107570283820580093101477043154043218082303]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1030686422608147606853920134974546736410888637540176852066774498747988563541343254625539751925327706277747001195181512061163910396126383241432643346331817003935823676771893568905518222853035842542223192356591512213504329758386943453975515725734609577668414566539735706909279239709465420491479056470467315571844343195539158733873567828984884194330582799715622797655399846198534757350292968180695266130781486973591826358842811566046583807623954275524373911962033402968306147941848574653290387298509693295586392361773456248329851772817989882907972275993007788122026995252367622060890714143371349466120915349845069391951502204966221134444298328002290851208084128680303004824362824394390015101883089041750633994911128135394592551476099253136960117507196009562927633874863555464332826959520622935053895703197088781903618853505820304347896552822699101897743599045327513761833522984903497767542966588856357542107125938180013706935086594331242720092324570234094787999672409628728998738185452613460740422951621325462261954449441426744542750407931725651766432793580525928740098007686595682882645375801333953720089081943897861217157299166762815077680453281664961516252039494376362626426779272565766405747494900608286977556583219410303659517898028171489995941050392624551099939510784897126209703877300367041038284924024521558856600769032261670567871578676466006834580229530583905911947634014912835883314246908547991013725869110765708335735092465225123746331536894746000167505334492836004075256384622380596328216782419323357755452810486745699482644884901008426244159149786722703560733382193224526627306274532225347628628821128178340827144294304495293412449320889802128838039404692601916192354334402718273549476306214702293364436130032554419886590484531033428866515534846925141656571802697668945427232082550943333753745073123470005496808338093089752694517040518320020654708696703319743070553266678638424054973314581191885219724665632450888510772281704513511715572455730084203488664390417110833760407842791500943268096743748407716628762613133696574955622626826570570162576093840909195223913809625119773860798987593100061439682696612502503959025865098314936388625618575697805471150286498171110391876173869118292124429544795660815189688449577094245784326726614699694273259215874830777323157788693511980732480048908907154581385078138077252279270012939784064925406824693486215224130847558795491625354224233441296410182367048350614763353685796652583721420409079416579454923817043442838112316767524375937681477223878066819566801952110237822863309729696207088012185069806320950391571741375010152591226531078392759231540008911579155251305454108147918542189829858119099051571534860998673786293708360281423407668136269677167721138090030951328895102437841211128604217298279001998194882394597447529546417400995832935757452369041223198332464220972888719422307925681193858731455258764643762821690360921229114066698099163363295347111705469263278245955381230902365491971607959818602861)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [769328625920818780938782515914771979780351066767637025,769323143817780596983817611841368934082761194548247286,37635519740046482914049,769333376470342137401581522650387582113634576606968637,51628770128227102338666546853953605649307907801916018625887150,25318220344079881429125914410385768214936779950935932300651255419781772477430821567487]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 24866133949720092383940248387471687198710406031990454354763174347973010242756266248002017709198814934176197778487903733156373942174672556583864198506141356643694342807016249160167215752424676761367160840073044617715556836284973012017599295146014253305398242858310147219801593006274845459496137671765860133813483501835082145813895427226428565121523830356118295338716537133495535528729146201592303760320698686106708476973885962787696292775070828114093847907415549028688193295586495876770215593047632838108437772759785383656552769397421950989442623961541194500759288816408235109924318424505857740018247373863579586099835405365802849179788674587155923668788013173696602759076243932047706067225507259476391276180869239406535120974338752901636269228892338064972405475228644556712355096319741705265232227126398544915689336446113734536199233579471640092226927377652373202857613024093062048966523162584480256159917149929723843176369677783726822220895714297814240634132552686832251898454935482682709607005525658929825571610753285166138957397799439990051101153681154194724586394357710849694245775667974996030826704046580944956063341942731467166517705637626220567975305001243262501135406208649697453009548492333216207337122893207713595152705709666069995486967955972846174486789936746193485029646518298268662719397442402444820531783973654752097563316158997763069546192645837948651721527579940594210517098739483713858590444508761255712251534214179344104133764404864641788422030608855492218527391195612276183726968057009012707387351058178255526026313283617579986458569614926848618363589280544229624401054273099818221496767412127394178749340881601444669746687026710755989869915557446966908041366304876363530661122908478300114995726937329976515154315932391022515116020219368038477791431338306633611301238554959729718728210257088566198482382932267983592582359225110270405725754794805891756394064240096153536761340793972030447028447128604375499031003300258285192904837718637549755934701669239000745851689584916926000407561714005633269765567825788612144289459798300910873322631808057042524923562339139755644445237882295043122940652725197148452755741542130953477717651028246205878128571853022595056248768964508688615863642950387224515392606871330721722141360679983974178594304343121687350966587402803736297456674778463029810809257213054269208214830545937161114682634948216066191941926714214557837523491519121311471044047869274774899249146605598220629208820277784761693652104468902623547548534252501601499098754614398174470048595171047394416034572731232118976888947504253675920075658148536423743933278900356388965373465306295853023474169082252014435136142639206196899298742650117489487615315869534952058847070533708580018057047551293036619754154067949223376637046304773649813559139238313261928654368934868352779444)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [290413231804744997826272791357406873203797596050062909243364938558384666295399,1904751845761871142784129281169214242253552608834395300082166216291046896081615976,301058541308287835116977545,93912185781349948845066222662758963029321599696268,422940876217955930793391114544242030286902672097840037122977054104,3464731657976881962897504828894373021860118302393447611591346684706201,2377066135566849734131819429278,22828738548847261054325870231932273688966340246930583390726548941477957443482125385131,93912185781349948845066222664530859273311317409202,51628402293379430286361618908130775437405603138761922171911603,93912185781349948845066222668810503898411933384170,7847146497859271773577670539433148173553454512681704734195,12550203222454217362315316014263153050174154588911011669360140034999254944959148069231868764798462,3763648431812139080830341234175]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1633447834598278055594418671907980040995644325764598947030043308807727796338400688885093833968572772830696153507918524548849958386611879413115975306289697972859361840872770713998462184937969069009481929569613199573299246844972786808200024939300514003942635906778134551075936687957396408729331852006262392681643670255444338852183355942920941720972269306179325518219667327682137446724280303400126601108552973797470627226437547339162151596743170671387382345193354102431627426893055129671773513530374453581540009097847633109412035679557835485159475720098082154593191571745129542783752974581661553166878323107514135383599839930632697316862898480864976407761209696347445739016559093429713903798690068921808716728359931617086564683181184393687437302109644947666405973894003464450345818299078287865528395369302950237883234444872509044654998490518979384586172246140796319262042791387059489061440632840530078782223387090755827961606210293378177221504660382351297317561565653957494311714884648756137936640728315616233046280677671128405964914438779429800773561101350403103550029957369943821533811088212998108430533660928528837741779163117284471687329938032308137385519181501099186177269309111187750243424838244163597414875682648259382329202676481113194633185769068205791798762291467663169347378153631143955939276559476354166772229205440082315334480331190253604099409748633407015372018862975601484054841739125339080158302993101805922183148385410521009585658415241367722857907343747285497185873700952111567946870176229535386313823390575603215999101328223396171722955900084813014517806785290952120970432347824696547228356898857242959693258630361107737733522082226352021346035697999565508503753689263263305710714499726956917177829433856895968954091096493334552313614018154848261561336309211290377499123932245395356210797468675772572013622389654158312475930920100982830791490264352835846910959433189626102157392814903603191818056421516232139001517212056411413014022740095814371908890356891876717161214253662730185947162703281437031420936990242547225634657580300928371812990418958121637948713926771910206044083827908838970170838849781059166483549950843033857022669358992510267212170456899568460085209623713062801684681012892688519137497422306325747706127277859223340762388250501420205485026897808307738180851031190400326234252541380037604366353982816518267373651800306707411535957137251952960867368640682089707389560789694208480580054477742762627005630537100889359186129915512089355488120348556717480479946638772899831998505496131754051298054883333538679065493990320514813952280552882550521755180059235192282010416971282721146704279733749024183030592762045353651983074340498366671344603426319954001276947532043698967350038241074088750195741027019813470759460494128770915942645830847599166379625016595590467653789534574002320060161476584)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [11463889865887444927376247883637568727017602708,93911516579318920530201649668226885384555752865429,2228553225847373309856448691867,422944090094044448773942198468427199389938202520604298956237979294,422940876217905047152653416224448145431313620264635096901375770271,2387027685648748032800162627233,6302352076164760489995254935217485562634790219784710799010,422943688482168957218877790901756553401040708025594261669275778738,6302310173452788566423571689590528575745780376258863185589,11463960644619764482576648265555914534805585607,20852832838740650837609818829012731,83767947852194023371275262171736278831157241555627209533603606,93911873592717173891518163465873803552277191212825,696981374021653712682104292167166415257395,6302382010642768177953852207842080953514163629714906038080,51628402230522437117182807661087058251058156993772750749581128,2297877872327701888645745262427,2297888752659952308526050983772,2297896008576269410524477964126,2476164203737996115334505774946,6302328132384908088558630576350903496105211714192587112295,422939871072418847660430003801585223587055628335237973172898545516,422945697596071012045646192098177392971642606996422314687539920870,153191160622888587963656964811203249388502416795962053641338011235987871799115702617292780,28383405276323797922857498171909327863742606280505590027900422753378123766,1742414546169283596416676143470514222940152,6302382017584900955275642042984124604816066835033055576057,217629966953473944232968187,6302382017585882367739448812898172258149718369800524414973,20852545596760821504861810664947710,25962742190879372964783418978615295]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 145522203684414616712846532614925157733421266210915253251967256519625808540659927288516932264782368055452177275799253714410476175614192280552465327064576364460458933583807316315769584889712855857708749379464956769886375371686259772214908588298717067155128054436411443319071942476178887754512254783060636113955260773420032717823400724646515900212101793402603881524743873288831177512775753075103110791362698475791025998444779806368627361662749689874272749564797222817231396510685772385140399738953584266260218642107477650341211141760888030793553078256541941387603104375330612899410104845494284783702943451642781618062044412298421933957756885694287793267968973927308303489542846573704587454575381359393271435220723053184925786677894074226061485882999330325863479894740318364046645540404571093199003333098670295519404209661326457957936355935199178582475877717940422657712265345077985272570000828929413899006990692672565406295567277785784231724644556936096002179935214425870890232256947743906251897306740487241660102208446774590551044838002460019599861759111254564299371293208499754059159306516369391394710856189175922724353724712576363849796627885140659115265015699514689510001173017082535859466620344135982431287006643882661402882496088212412189604022627160800436162662898604810630090896819455469267422386905602733040475983848644758150478747028011015880595324904409521821750752506383137556987581554357084100086063523451144165014297394337547803451761559974312349823861947710102649398881422849436585669531259026691769773172375910470107821740360533359173356239181076261823282235224623711801477023354935258304701041383358374819928002824314121546239175389454566036325334383265394077149267458701944252186225277909491924547059827719824080797593822047966158431115554385594783460065169810942080039873202691816831731751508190724006470575312133233187539696042831690878174370024468395988629032093331044405989786077014493038331568625784622493349760925341349499012549088157313404208518275492688106784271948561736235455746502995615543564491654917287509786236570040804410466141655033893292662957769830637828610804929807188161816558178404137259686668274702960609786181488093495955390073358392725225086150203426741603941029322932974092832864387132799398573179274658816274390669193666479829002482696438925083169870590232001727055849697785244073139204800959587127260281170196574186827049171410634590892300153340083815112219966734043934326821878499020599277929153661266092524511805306790863826872217822208181460994388584236688914200566911971635865912731682867772333988295075684891804672562286252002535873441360174957417407049929433916861446719500450847353083178592135209453959575433733377522655718328049449769460652033202623490686491920565979732457085802047977320042367606811843555095109456274554262747286594414434867480001779974848799049553103838649447037010744929177771125337000091544723699159743599234675017504648422327197736143307476)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [65773996991490511712650031056627366643918682505218,84416120086082913803378940003683942404,25962128094038380723412692422672389,25680714168521618997255,422943085929442217405143703152644907841316977011083527297124548616,3763492480381408793662777606154,2823706817615765212619339289197315325813548141235132940464322130359846819234365451,310727142518753657482919948,769323143817780596983411914082114645070280728953765901,10385851615280202795499763614629905,93912854934396266653636699345757674458349282017298,168831915257435096656350982035706888215,28383297429954910125642322808815930130660771158563268895128868468756332577,422944090486399237157594110385395304645612497480495105483191107628,51629064367370948589360026742258575275984451948834767592767632,295011403236850093466468497,302259497323739918826586258,3464762923568714703557026100573950877142165564891245335967374454833303,422939871268605222963531196579731775006337142305627580427014520986,51628524928949333207768293561409388598589122686756353712865442,769323144754460905288104326410358459269652010084090019,51628402230519879400081826027091865550723026555951740219572388,2287990063768978781201242538149,3464723423825255200034242591153477846553055456019229608276090535821478,23193426197068545361077188743451949630689071082220301172629476479698678599397353472169,5709682305021128614982271691726413256130052266,6302295194155258650488775420202991941726218298319172485536,11463971533655505952607479093543352351388352929,276871021986051799087104418,10142403206372749607156292641014179,2387028893541549979299991536036,6302343096698700707139683176038952698828735831446251651498,28383014287976490721316089960512409205451186914405838063795359846675464666,422939871072418850218593250372235052455276683839359779837012034031,422939871072418850218593283040008594585668341000089608386008531452,15603942079455066177499116408117254637021063817786821103407095850289078229429057241599]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 51534199901471445350387647832147940024194735258594786459916993642204673555614038183562507057798528046539033270203554500676713233443180661338306557431454847504720043443824442221755455829095177802628798019631104371444100886826370122820880541206080029009845199673657488314242091039514183854206753080618098090160537060497503018811127312971541998327157827746952725788880067522745294963946742583056565813498278137360163796483109420798203558177726403287266609734247803676887174413226008504166491363628286439524457188103052567158155518512745914182584525945955209485302825011115187097321147912435887164724707102558201195338757876335878788199037304196192100997201794648455119734365763688190267573384272480988274783785882398890709498773085877385257434843547622719405697867489202482707583418298129818910119099262250769273874471984090559351762394578202058658952085839280462752043209318860963331837768604715534762995864657122114748312145710013102541405618156873884055466496630646182516916885837219325800823749345206947752937619503804543476481179853462350828741789110397861933444185148512779419494262502786775007322698781313075431914046902550636423532600613169836999380211467346342700985800923304831933423164797073437602380329370974080054833381798889345216689409764933491580719399940929734449087564743890049291064109536899082372097671351864846424554581604244141616715205719406027248860103657942443024709246892719908397909361163947901962466796480811340943948102936225913024981148836775603972515827773833671026167149052355532018691164938662534241137945348392694927389014607568884746570775809433168444303052814543760037984404753238188795666578146937251911585628841925893836303923709263794804490914209635977028749306441280979588994164297964229871105538641371974917434370246231105400018130318876062234826744875700952874423296165884976934601159090306600739886159038095690028299180793046401449062500531895950502735181225421838077213137396706935950291024023520419521093112434294224473006342375201941537376094401396939454909314168354164019945196952582620014637466805546917886118203294821492139559928500792738671116268733497782636455462626055366753831656466141833883524550095629138401996275892279574606662921815223049807103904086034824015752007885655205816734153080146621547507460325708395752876414839954628372995111895014670089043966333754837500142826622211994003706179386581040647145951182228167591048784366318911763373234546370855402426109889360772205484018101006202545156338464691913631406633033576754077240129730130345400984959895106853179725872535454145484416711812781463198912039154319336777416613685939580563911294298002891987165239067249120008611841417272236495810722656013810392619643939007157787424732832892938445624374981892037884981802231937095710397424822932834950038179932236050765350293514913083486740155690349356479559093063768035038466081197899379823047647981782269863462841270931027375222348904501547809930)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [422939871072421845931574391170558669391735880039628819608540299988,28383014287976691809271933768137683018554010801527355794314522169131156182,769323143817780596983493093253855123161692096479314665,93911516671890347706889741427372528729724464415466,93912052020456833619443357413275959614802404590315,51628721121309120405861925497374992833973278432946638497792748,11463971533655505952607479093543352351388353262,93911873603606209632988194296701790990093773980399,93911516579318921179417040909118203856191805997808,93911516671887689250898171595626721115603903726322,11463938866548281542514986609581038901640053491,93911516671881706994611729949457833324316680536820,93911516579318921179357605278351782796370434605813,51628696568450640938133641324294774816372110513784693760115446,11463960644619764482576648265555914534805586679,6302325139229554720531255739839008455222075785088125387512,769323143817780596983411924025542203967528291618013945,6302364051710648655818793320962849280354822853392862561018,11463960644619764482576648265555914534805586684,6302328132384907996001826773855642642993138107380808303357,6302307178834461668323388842660529000062225568804570940158,769325337720720423067857752705657477929070710140191487,11463971533655505952607479093543352351388353280,51628402230522437295632329380712077607146293971394191015822081,51628917268765364451124587666033483284748151744594179259646722,11463960644619764482576648265555914534805586691,769323143817780604960240390699752565273463696072655620,3464771154707013730677934096350017061261564725907663566973353797108485,6302295194155258715834953894590453602081214940346620068614,11463960644619764482576648265555914534805586695,51628402257461566091929726893931826654076188120131640480776968,51628500409011909986905205387327007824168477254420649177531145,769327529973176436702929249410706874502691672273732362,93911873570931791654601284766916857737812483785483,51628868219926398118253623535192318005807091325183944861958924,51628917268765364495905753135004062644341972219253929396159245,51628917259783704667009334700956135652582731280661717435302670,51628573980782551867707159590510385958903949241068002202632975,6302316158300521423941083016485301306230753555905403699984,769323143817780596983898741479782950468646624847741713,6302295194155258650492763591017728632022168007506264343314,6302295194155258699500735668387514895689172591246459552532,769326068471539103141555054156042412412057895780500246,15603882784857794470229028177409380012804496116260776344069293951651427702740339671836,232515972478729866381674831955580098716482026120585789027880091024252302017312,285340734711847585269072673,422944090216668040209399461356419801902017655058978140497385014050,6302376021407586497720624144132275409106193819915538318116,769324606791316120956731110483711703947571067857683237,1328616569487384284585354351132468401586986,422943688457637054116555101792082439927189468381828386371176514351,305894244352561382026789680,51628573968797871817179348969783851547093797932339710169203513,85080896392741996492780444898810446651,23071979794669037289649557303006470534888593432019876617515309610467686200214774105044,2379065195386627688399938413242503268990707278668559189083205863503652681531278298,769323144799105957810793318111315868958492806499025894,6302307178834461679212424097233825430684149563639154885607,769323143817780596983493093287709917060167679822021608,422939871072427832242280871321667383469926958355652454826132849654,769323143817796939842593694811028519906131764116210679,422939871072427832242280871321667058951373299928925671670112306175]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 5891679337272665171563835306256678768557494488941872174323943652534844312119920696898498003986343455884690259142772603952192476200788061397303966121389838035454540582351912017405359126637086480852899277928094313837006440854566254424249084418221497356762002827941560386426911858336410488890823371566632240834255359163508773829873180828160295605020053690696732882759329588344326657736061412394354229838038734145924048156601680635409312531402051001966941788874414313820392138124768881552579496516380378163675168221980023897014189337854315972673105278703761377249504782348369005893665031098539295284638618597867849714926660366288517725716358695395641438964930053995446978631200298208384505080005679548077306460268981331758944809987045661529327256478303322640819494263502817621301962976300545861804355935855947911468943528946008344793382236643735319857682853367224909268422525372170552429532364239864000164753162937917234501441593555163337842649936553209940287200159614627830199674485242514264330970398832496773002521764544280971058774797911255102426044983494586520976739043265106770769356071707643830713873951033101482107112988180130066450455115260232584799095819693366834265395891500876009485773403827305866227368296129587407773950447859221179671619173343203311427784288015113339463014701269370105657726637345922415472484660279946899918064993965764649413422052466237009522529404354358276371594233356604716605306246556971463049727220672347034003585017766392024103994287448129168618224611639771669681507435944630801897021659140744710261404965071993770845924949959494338419059475237004545251241338163415352006443815020807308771390037870966284943276943883696657668373591502183332695097648938995473118120596989232982201874022197276754684822964628566982389817675887409874508749697694617957061027058350005255346847179878430069535716590167726835565646251010683783484436477122670223610011031631784990289529728497505256869179019548227451561629400003918723233945943908791514643198286744920634027265488151311826497641220429385952601693205572972097050652006976130442713288064856444246543134526451125874122179981259954417501388415054613949091623682199524682594470455723543943897185362941130920632579860077871363229466699945411302288438821769979132619145654880054804926391805105986548982651161192762138729761885842295369774592569233788464084092010075295093252742490362069038749265238882729649090441302996818355773094530953291972521410940310135979922613747429504203692878178884060245405245160201590047987013153042186211470903322315653027295707634115486357130181049605480398967361975948009509811020977062688454610744840132563054391015309651011455978291313989080741758725903376578950574858424061920580943300928936712127668104817706575537977016921188200628789644629694648312424419926944986477518903554830511240048214461646977595091031809267990371846964276605895189948181458388661206717208908792461245708794711797290316826366321497059911637105854481572767341779728517946957514483212529629638290506675644149052468040029789576690001534879181167945543413428191490231097783726362811433696)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [769323143817796939842593694801350177373443015927153707,51628402290386274933042582223946849463041699582176348809217070,310727586555662517706834991,10385851542738455350479259406713906,93911516579320915508129113134930315468716052333619,3109858921414632362676747093044,769333010425730773647537117065749814346350241843725365,6302295194155258715830301028697737493984131839933250028598,124962604430918696984994641409408943159,422944491828480681348631904702642773340405465866085941959681918008,769323143817802384360951326543911652217106772463469747,51628672060497167061472301681466542005676777136533858069791943,422944090093993565133204500148632097470925850636759431095780656470,93912810202215507702514185664937641332612837688663,3723878399419406489252932535641,15173064852527202651081277008627036,28337333719231024776542,1361292982525194778237791808919421026125151,769323143817780600307455508732660849821792480728991072,51628524940925244248466672917528009706689137629133827040626017,6302310173452788566423571689471671823536382921011363071332,11463808176186391666284377226093209888207684965,769323143817780596983411517884483593442542699162879334,422939871587364292905339087980081633160755885328556773740349703540,1257898205234768078944905643398,51629113407228256297770819124012205848045391509888518365398407,51628500409011909942227481104953311973357648554969150969365898,422945697596071012045646192098176743795813462372409810176993150348,769331548924093442744618903437503413333456848493495693,51628966287656333172440417389907825025072027607024676329538962,3464761277058913762566657864001666318747585925890741032450115886400915,15603942081262992342119477764111744650508388361914104150312380086556246674829126944207,84416120086082913803342902408156464595,698966490760758050444121210976306408321510197442479419272764957622610175578256127968249383252703227908505534758898741258954132850782770006479734357686633983]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 13273834485923135830658312920202403661862736732003383062097160990914728561703468535509766082848737101786079621239404748321600007295968187548326205292891273046760785734928360860169659443942013376036062728390643205514568351911566739725795982912487071705754818961066448024094385857307314309301660623780155053644926590447785444142990192967713383061986489129494495686157632693146939480644172588533337841327077961011479243729475906610170911942649829098629308771533184279396200262774107792821666819119550623049794792455984114690699737037758181026843641882529252230354707815743618428769556697289816857377142296087612917242048833620867796260944649146296515694490331703698714162896970733524060875772137749741256956582983537664640199333780348954841120190997449334211150091864066320938351274675126132683362018985135121810755440321717731840696274283865382698746678902857727110097883701759248249725241491299364857289121640669779636243114652624009761869447707512090317183272929161261763237061579382475488616799121500060532329122203618739866697791451389533031856420633630222739632192812753397338312457662862552163631843483048213046087470294882481272386029040095244695989760494822973440049285875402040792100711274485752195344698026061467583158469759137510412305267386701529441424607057606694758395019706745353530479148357528767082614136940290341767837830548094830244195365952252772821012339756165509163430110016086874489598325831967138353851939907149571679131618652634959165584271565943209489615793123429157705624089028078550997517837318989428737955058207594149723781962286002577272659111074959522253207747021585630575083678059815947302772800982625626829170937935141099709788196413305359220188727702717338707848464758934567992243354941902703317801779925648576229034563297604004758575740665951272640933090286327487520014123436256887866676112042391315217042077097106509584442046110849197204007707384798838434107428745755186010761047052354012666452734261568808546707424462097699472880088175346607342041295107790180744146345280998730259051043052962136543667223841596975628666035109181823048025323249855092100128647038193107221181100018009852345305789626170805443910015121709661051375205460864094159423284028089011791702629569911973349869068422878107241653692082449342813167495470051690903789604473549608869264462413543332595567502863162465779011811917774891712564102016987046335267854791181715211458130308554906580456595467801149080690450842176246964424727931790409599072179639969455029997134308179141962012182894966755879000431759492670905568966968037519897171699230241777558845182008751816415517656677059170819290806575381510618173937081455321383646081639538849657397559017678392557518912956536845560395875907378173191993917680940715640090332840261340483645146154594742855124933967074977758403127218456486523055208642033739704117559388178427306092074754872710754758357332420210312110961178452238556925917)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [51629113476082887212603294933859465795387385489457262160529014,6302364048786173482963918056920404202428013662907139376759,769323144888265376479288065259573359201352537825625723,422939871072418847660429998357067352852016034995201819634736318079,232513653047103410984390778398840065425803064602011006457552528114320711894660,28383405299359856481725609835329296927727989295139033906106048091425359493,6302364048786173482963918056969921803999428873903104345946,422944491828480682810758017344282606839628636284883733625829312460,526613087309073589822762578835073804043122951036817468737197164515,290413232114838687957045363516446805669662472089679878706662247700682519627775]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 4830480674176029984067639289617760123749700564104523506796329843661055061328395690816184696634572018180884846602161074369207172990639401686609963274135660518497524696141564740619696260336130255659393107729950362710511219318714234216544677337802978973550414387212653828454463358084375591479112580947078131868860735571575458612900361815570529471444352038136047703575900605872589670842919586304629258771667950812231231719499582785849725008872615154425439851543217349067884044032582642561115100238112969539944212528820407384024799444135934093931224525081416671286343806814608302737082068268764815503368612134200808700166451142373833221444487818849274831686282956607834041360041690216098821031707308685424000189301939011499601320582223494042418310893266888175703538594069636061674896544898436165366885469201642565427855046376129873029610662893513446696063268522901639693628217443461105612879742190012038499410516122853720204462404188012153901745655197886773353067501154695055349794232959295381837762144988979444995922056616083991743722297677860960361428557483424953986560206939513111120486574623251347643400280541445855424323712892787803726061347336170454968233310733934030501489857597377068864888381716955782784826231062542468361878721326455455661093231001021120935943587129343983006067747969720646043558148038861407967191298053483164791707249601348734187533782838241942908483466153089821262537878399615549563287184706606500929510379727943799389511764249409029661277231645062015672345718361257588287901440389459152438275945761944467853936993822103992757388994984400912254214944549812703032467572386412626957592129448307525433954619774365149170207284433990473824090055878151090990106193283926091850402807865715231869707698110055630948936977128108252025642598431704905411774559568296359075758513789699351518856991280702400353588039061191865135656660402342029273743752766284196457962817476568753899901910416396531702762620689491365712255020426985554800746056504730641342997455777022855991241039563300682925825558675283776823443587925714881603825305267012161667603155485672738953908422250753828392917479396283118653864817198214769570240250020327615970007500074738602644407383226140555339279766211800419100638403481222742564941527669708127385216342202449320162484244601483734710495518181416625967999690991163229302115218081924197744216435560184485808702120550483185431154719416559905635053062645419023814281027600780830236460027135800954717832859380590480436969324611770663136381264113880713761350223594102681635960241615396259224841853396806733163446188135930217122157536376602357261766382417313397971183874092105106495381623341912371461981702302614068999130228751963187751941448186241605537420152294176933341070377350708449378473336563411062477)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [51629064367370948589327351656826207399736466126521471832377444,163514841351775775617445062872111368312,93911516579318920530201601304258125045267501959289,6302295194155258650488110400160732741326111246544603760763,51628573980782550707921401302719946397525980315703472590964863,6302358062475466975593541436543991573956806288923700775051,769333375801140107039016708612701403594792906142271628,769324606791316122950735482288620978800482030827358352,6302295194155258715830300622722679672223611987964871330057,422939871072418847660430003802914451582816366134525393013631633703,769323143817780596983411636783547173562909226169551146,3464757986854077329863026290751388393014290568976938411349535830067500,769323143817780604295139496087408468533226855709559085,769323143817780604295139496092244171973823755086743855,769323143817780596983411636783547173508850637478316348,6302295194155258715830301353216291146949613555561549547841,51628500409021411085755911015576655013708345368097448067877186,1904776274299938059658827153906057036020076285492822310162435128637187476400261501,310727586555655921979640191,6302382016123399317944739043650801356607658404050059413889,41524370783569090658961076997627351244887546686362045843854612337505094076,41634798725117739679560033091423783652126764429892592184107273845960395209,51628402230521340990982032073414339841340345835351897296620006,422939871562844365713610951666063823734055650855274993626111035885,15603727144002510622173688467222855555675212381372766017382615896647305690008152984063]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 45344008713500743675655955892072111869929065750098171916698489915716716972368984866136480897257206314926608606490192936424930899340328808286225500590339204210700202105613169542885374786308936642023438368160390423516943883061189951886058105467042902571827700517221811425779161038466065339121525220744411675031640297560325344099385486517646026881189489459888153046228637656860835330320599697011766429457072759820619047895115466044636407221825010035201137083811200759395770740891236686010175830078079277620937445804434893371156354949341233471661515306778657455271602706095646083559981508483512365705454106140569628269725066733248661866363011606974033679787916006704932781586517817109472878919924854167479981759041539160925619499721151130192892305560233476966105208158730068301138636123380505794039533740308056062221229203650233447913772890478409696830394729014212781991180989820141470128985909924791079855856227220360034501781030546524318850402746346294443916517844989571548687289798056499546988324427322136379338459006659612654110051141739247272776346035986027516557585108455710626407281409681366998172787241609488411510463917363460978670628237051729027044727482448000573966424570887776848009498348918892240915542619857573267848851765125483822665490398148612461355438071291433473062550182187463613017215678992890036212921920512798215493679224037553595451644627166439352371593097421136736577604935691074359264583042702292417096275041406512262521200423843915847985623339432123581176610976019097336125428319892398290759157330299179499941977720607489398770231276235778539441466378923034287399870386461020325401395033418099018697839516964498555382842209200262057133420666672478243665248721052535520294721601833798523084380691517130185342278925769563548013428933132264443119428546222673244693181556054113118557867524883991177306257662332214601662831087023657094491820847138970518081473018808169004935614344441404210773081501105359418102227770498759512299567196430820721567471019813163968570955358563471879482046041211188572895886532743565417434263656575948361322798387425719508992432406984466702397217660149235981471038505221035797809769959817452575950817304834870645498141156281682163454376733674759225310928028605001744496676899481698291242425069457416293457689527479564734031585331090600606248011750225861741492605095817286464707482537343618843696856096702832883062731867227465784629614696289343841879796309228296948168559441064268120794798184086635013160146889660109827242684093982734242996244283135631349485560857906154148059230867611623313569279231564774449183309180030225449217454238498583058989237140559964444867562681655024427309889397136234934040082041210716442411705261076623359288247497913590811026561143695540814652427029841681070608572392373126433944797642453417887727039812528147158773731336323606247423818676958820913082430041754990351709)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [769333010425730773647537107122336129616476504426039919,295011698492808666714131291,83679756276238248361313564101417557175783098469214,51628868207951949605184751216287351006119929129966690767227747,11463808176186391666286799652524969426525899697,93911516579318920530201610982600801855800836639666,422939871072433820015113567575547683004408217538988941750704556981,6302382007718293048666420457549381527439930160582285872054,93911516579318920935968690034236589803824066350007,6302295202193919145452875965806870454781398779396200090552,6302295205482297829447407531765161328393035573622048312249,6302295203290045373451053154459634079318611044138149497786,422939871072439806691373906591074045072500474467289222862771342267,51628402230519879355480332306554575467392937153678231848668092,6302295201463168326787424506308806215867522426569395293119,6302295194155258677718675527458672700745589656465951706048,11463808176186391666284375159049043125608598465,769323143817780604295139496077730126000522713015307208,28383014287976490598680514941264661871889166076890119967513052623770799081,6302295194155258683163193398282876618796800547917544049658,6302385000873646258792142082855611997588801832167717227518,51628500409011909986905205387327067248917140411517731859614719]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 2652682183447814574900287330573915952014544165295655599901483682007025086219481647491823545213018586666609843350380780054006423335095470279566656974776872426331079722799373973554927434706725884252360152991809042090748942348485657372262713975462538335045959942127619739536999879674418682767043572268520846175567562991782929483084536496200860772013405060713177906096450246157603037705864094439675958777248900603881436392124740765700913872819820488638572942347694179397640338442643571918822176749907202239470222391880430381952462048518178738543107650522052963025343324658636183826164568819903598603083924769846943546284840979785862087559764085110293992386135552718090968525994676917462808988374486251291729547035903521170939683131473080427543483901371253758012878866058350149677090170480258122443270089374800677545703352972005693937068618462202770244170072706172915943124796518749370468321377770130071643451972360513902169015903255079715199966088046241458544798749088133800503968982312287703464050333345274127737838250788896422902026626915975307217385351058983157129205021214730905253861473056956215291631633942753260969774504895542843082976849437302162343846644360674298751926293416488571205820936502165116131749829015983346399180533399340446607653697604626647430017496440303948443115613238354301358251461488179143160314724387478163711379923508083885996032854228149483617578541991918689531551127619659671773635475408935674075926750733551747747976754899066175136472784183004116662478504438994681176352808406926494538104745337205057728425919864614490335216115412000107001511984099509760942449964675565297752586766936189910616952094471949439719339910088395028626418025950858933564230893788155704204147609266722412284902778338499629079414529217603742419325871156075654235965297256614615886529958119447047522538816857476245711998280910843099874478163598703391440800061990899555493895343253511313152389386239057005691268142816035205506367674374810764776117128575900553191635372832172359584444390474757019422660558781299365536016366549792658008381411850796305346101378586314579839950066655158292766857363842175361098629273095856967121989241428773511009246108308019440725166482600673259483966790811254723679926597905680203484386149439630901497783202159391137596414397496910371532868582414190220928751978359815987669254054045162821227269107449371471495392483236801825994364916477080878757622218516176929745624486717213605235567750155578682574435893492331157708728486926204871885389092046919001212279463117775637173088347959191164106132022243333795720218968779461664457169578218647238932571806144162135318940659734077194932398960238446639304022644440446201162128049971823166078236075509885649287596903785839603914841644773991047905442281842782539312998215582839703121994334960583156610776373845071996832232279307600014118441934126761892493708225707332902491842358020600)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [33797822252425529314341,51628402254468411006290429269986788941201198045857555336678440,33797732151842458160180,6302307178834863125293770622792192486947774962286437092413,6302310171989814922012564836959904019024564855892283247682,769323143817786050806852323860137141579690915172469828,259946060457370807347825840,769323143817780596983411666494112544207074266344344809,626988864741610021939908057138134364096768557727246881197269470444,628634369298931227982063026321356490868824104746435706097998515437,51628402230521706544813667917423839985169370479570397586279683,6302295194155437132688901356802118161140874431737344838931,166171268726015197461045552015402782119,51628868219926397895349623372091897369661341685828771462270381,93911516579318920530201601303962977126894009601454,51628917259783705603689641676582811425581595164918402275102132,2287990063768978781193726250421,6302310173452788566423571689471677869493646567464324320694,696981374102783318449663096014815036493241,93912542593273125335036487235432925836736707448250,93911516579318921422746520517300878633165504400827,93912720999234713580021619521769402833987460943292,93911516579318920935968690029660788445237334003133,93911650563465184110110825805521212108776943144382,93911516688215260606816776190829369642423967567295,93911516579318920530201649668226885384555752869312,93911516579318920530201639996820328467522354957761,769323143817813273396205899847595386300894019954429378,769323143817813273396205899862110465165747005689187779,93911516737215921443431914929555313112598590016964,6302298199368401901802701059685951333419978952224917441989,422939871072418847660429916676669597437731078541915208070907317702,769323143817780596983411924025542203967528291618016718,769324972166769015807114781831148617004717092864544208,11463808176186635193863417130728793873990307292,422942483229583920988055351228258930094898009915950139890430397922,93911516579318921017098328450319011025509835623920,70273840993093433931976901898730820957668036494250023029356258013124423410578377962724867034129387007]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 72293892979564941617815392792448757497342561308525874700172757094737633799037139307240726720566539547250313077315362970038457877739332362409543543784520434539216886451736482507907564555854324178806024548834273136032097003645159354512944115109036148773666452677472906442396589946282471884285962523236110913152863610628159081995539408386212822425805246172596449966385119387378045536625681960709200938948047971840224528786549992585502575610588400588726000393574395246378267720030036799038464062054811125972648307591846231391950094346236555506720068426170043969268543809127932584842675872122309391981776850623249384489304634685458921806465429883128032510688997995902368904421684709327310371137866788795977368895436921926040981684718460517253677783328087540939406642554133281749593384829327675372564181059816076542175456275534263672943896096716094584676102560679162748825393529167235156230067206554300107263761242539029743648404308970435303363434721890504799398396709332504371803207484410955822660075897972291618001524414230788799996024113114647601548750529305068261229335790504980960299051049527350856732019492762870721607074916727795978324773457449773812007464663151249420078532153884973315704965318156292229870760063998701726113727102433386959100451856346198340890223376405636281190886832256220500818245930169664756584883921426601757244891972331931897571946593558518287804872522938280626322916374936588202503766894019832498711156645775365064907331261922849795742048003089709113781956915839554389901501639928628253264471898897370782055779961126597677273251939657110284421828715143083981628405201838055604103595415470195882395340231473160179461125413045236710727625621783978038925583619056221909821389803628112292591440046646997123998430223398334564290806837160685124334923732743009728077218119929586656748066146283030331591093380114261923032625384378946336706971474808007881931262613299655805375030907234024830765973688524500567727179851033066774364711557637525154222832492236649425004408756042512935442227848410880585676149860019299846926617273508332710065346498714258950401503700393658802903130010668945065530188028533091798508282288412225999267780544805565979137249243904845696478563889666569498905525991948030892959845268526527250474131777088687567541129121312121058090877764660477203070646964171322876932980039808983590158293989322546810830564015634144612439456320084403363956427655579877799553443134083245166505644098177428393028594968203226703128158546795173489437248005878075589933060403428296572190347158262401835170077793303092003689712166740986657576557085493135486318684600118019843349780203495900976896227024733496078226139425115600905737154868194333400257597189222969228145153423404791245735017266150265939411302611489962409970532483359914810860618955615871708627329507062615843602380701790338917244959916258573775021917291066733465761734231751269690481234446990880637642971404888239695110784932625658712999943692108238438018992316118430778971738141831101557381636914039436892029302286818709415776728893386810517383220986658293553834791454020745267375936357715283020456)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [1399390646507127888950729389532353897189177]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 314 s31 19968 (Replay.Compact.unpack 314 19968 79163149714256242844934716732041411451905739722847560008808144883228825976358422011645082245343185343522067441804017866960776371582689192999997521297601588459986105005875566272737382444047245765736167806453279964491307214561293865589548716194922286460379572812440788265714335165504224169631383874713124714330560698689963405119517587522396353029689575983134142644204507538017988304819708610219767893757700961862535253885565487898040907929657075126691295182270288394449277437120152195332188185820999645586794527041990346152423944309828386889224911443523897614922097744113205612829759353267077567906150543640758600995481864859588627451381370994965223577488033858945050797326060436094854912713682563094293886299936868959905256457448846506355565367116265800303391407735018066279621261341491269277901878483355394453573026211249456413381394679233707065141026754169652107351467584953451783962976530514316060470956616919562664166947098614248113649903783515169556451574859228404958363092578631042711059192761379805532214454948108297263275679471802459968858486273477134457919178773065756884881967199288778959336418817483382387042713061836178351630211591996442864282717194434203802571975969304952027486247269466123802421466232130666617530437341336277686272234104164276089911140341555326822701964853532417652374938617750680496779181348716652919818843919744111117978285920267730891153190885100060909599232635222307029517408577013069070492325965424253538315233980829194054915202600526322743571384527346195005069894895798662754390662751850560043970877028794520795550251808644978036732202640672589548056580271037512733075499351598275381076021265713699759582557880277461384781800010353596)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284187732612054894979773370549055339239303221760401143687544832 := by
  have h := step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))) 20281
  rw [show get s32 20281 = 231584178528552284187732612054894979773370549055339239303221760401143687544832 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have bit8 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 28 = false := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178528552284187732612054894979773370549055339239303221760401143687544832 : Nat).testBit i → i=40 ∨ i=45 ∨ i=56 ∨ i=112 ∨ i=157 ∨ i=169 ∨ i=183 ∨ i=192 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284187732612054894979773370549055339239303221760401143687544832 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284187732612054894979773370549055339239303221760401143687544832 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284187732612054894979773370549055339239303221760401143687544832 : Nat).testBit i.val → i.val=40 ∨ i.val=45 ∨ i.val=56 ∨ i.val=112 ∨ i.val=157 ∨ i.val=169 ∨ i.val=183 ∨ i.val=192 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
