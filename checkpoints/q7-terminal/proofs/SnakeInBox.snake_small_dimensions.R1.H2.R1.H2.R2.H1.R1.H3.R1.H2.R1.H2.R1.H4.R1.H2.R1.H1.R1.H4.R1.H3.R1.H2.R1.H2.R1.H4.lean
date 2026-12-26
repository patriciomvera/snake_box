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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275109379) (leaf 1275125763)) (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))))) (.fork (.fork (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))) (.fork (.fork (leaf 1089541) (leaf 20341837570051)) (.fork (leaf 37934023614467) (leaf 81922811273347)))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 90719172731011) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 1105927)) (.fork (leaf 39033266823171) (leaf 39033669476355))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 109410601984131))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313)))) (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 92918464454789)) (.fork (leaf 92919001325701) (leaf 110512261111941))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (leaf 110512261243017))))) (.fork (.fork (.fork (leaf 7379382255801213173892) (.fork (leaf 1138699) (leaf 41232558546947))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907)))) (.fork (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085))) (.fork (.fork (leaf 42334217707533) (leaf 24740957888517)) (.fork (leaf 42334217805837) (leaf 81000833945388945089052676))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 86321394720901) (.fork (leaf 112710479126669) (leaf 7527046280383705464964))) (.fork (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)) (.fork (leaf 96217938927759) (leaf 7600770206283894702214)))) (.fork (.fork (leaf 7600842263877932630150) (.fork (leaf 7600842271574514024582) (leaf 18143082831885))) (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)) (.fork (leaf 79724190736521) (leaf 88520417992841))))) (.fork (.fork (.fork (leaf 97316511015049) (.fork (leaf 114908697059465) (leaf 6493974569610265067656))) (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)))) (.fork (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179))) (.fork (.fork (leaf 85222151577731) (leaf 98416291111043)) (.fork (leaf 116008477155459) (leaf 85222285795459))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 116008611373187) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 46730922074131) (leaf 46732801122323)))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 86321931657363))) (.fork (.fork (leaf 99516071190675) (leaf 99516339626131)) (.fork (leaf 117110136283283) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 117110136316053))) (.fork (.fork (leaf 99516339626117) (leaf 117110136348821)) (.fork (leaf 117110136283269) (leaf 1237015)))) (.fork (.fork (.fork (leaf 17044108140563) (leaf 84023517546404981246148614)) (.fork (leaf 100615582834835) (leaf 118207768879251))) (.fork (.fork (leaf 100615985504407) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118208171532435))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 118209782145171) (.fork (leaf 118209782210711) (leaf 7895918115861830975622))) (.fork (.fork (leaf 1253401) (leaf 31338296188949)) (.fork (leaf 48932092911641) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84122774184073) (.fork (leaf 119307280507017) (leaf 6789122479188201341064))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))))) (.fork (.fork (.fork (leaf 1269787) (.fork (leaf 32437673631771) (leaf 32437673615379))) (.fork (.fork (leaf 50031738740763) (leaf 85232590831888008332066826)) (.fork (leaf 85232590957988797898440714) (leaf 87421711769747)))) (.fork (.fork (.fork (leaf 102815008792731) (leaf 120407194837147)) (.fork (leaf 102814874558611) (leaf 120409073885339))) (.fork (.fork (leaf 102815008776339) (leaf 120407194820755)) (.fork (leaf 120409073901723) (leaf 8043618172539877081226))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1286173) (.fork (leaf 103914386186389) (leaf 88521223348365))) (.fork (.fork (leaf 103914654638229) (leaf 103914654638221)) (.fork (leaf 121506572181645) (leaf 121508719730837)))) (.fork (.fork (.fork (leaf 121508719730829) (leaf 6936696433977169445004)) (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732))) (.fork (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)) (.fork (leaf 1302559) (leaf 52229017165851))))) (.fork (.fork (.fork (leaf 52229017165839) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798350))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)))) (.fork (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (leaf 35736342749209))) (.fork (.fork (leaf 35736342749201) (leaf 88521357631641)) (.fork (leaf 88521357631633) (leaf 123705863954589))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123705863954585) (.fork (leaf 88521223381137) (leaf 123705863938201))) (.fork (.fork (leaf 123705863938193) (leaf 123705863905425)) (.fork (leaf 1335331) (leaf 94019318472835)))) (.fork (.fork (leaf 94019452690563) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))) (.fork (.fork (leaf 1351717) (leaf 55528894341157)) (.fork (leaf 55528357404677) (leaf 99517145063587))))) (.fork (.fork (.fork (leaf 125905424130211) (.fork (leaf 125906229436579) (leaf 99517413531813))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (leaf 8412526040113556504708)))) (.fork (.fork (.fork (leaf 1368103) (leaf 88859811120682653817520134)) (.fork (leaf 96218610196643) (leaf 100616656707747))) (.fork (.fork (leaf 127004935774371) (leaf 100617059377319)) (.fork (leaf 127005338443943) (leaf 127005875314855))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 100617059360931) (.fork (leaf 127005338427555) (leaf 127005875298467))) (.fork (.fork (leaf 127005875364007) (leaf 97318121824421)) (.fork (leaf 101716168335525) (leaf 92919941079177)))) (.fork (.fork (.fork (leaf 128104447402149) (leaf 97318121824393)) (.fork (leaf 128104984289447) (leaf 97318121808009))) (.fork (.fork (leaf 128104984289445) (leaf 101716168319113)) (.fork (leaf 128104447385737) (leaf 6789194545579406164104))))) (.fork (.fork (.fork (leaf 8560118009301034123428) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 32438747504683) (leaf 58827026571307)))) (.fork (.fork (.fork (leaf 32438613270563) (leaf 58827831877675)) (.fork (leaf 102816082649251) (leaf 129204361715875))) (.fork (.fork (leaf 129205167022243) (leaf 6862972516324592599178)) (.fork (leaf 8633859947400709554314) (leaf 8633913991695816810634))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8633913990596238000266) (.fork (leaf 1417261) (leaf 26941055131685))) (.fork (.fork (leaf 59926403964965) (leaf 59926403915789)) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 91276186993368266130636814))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 97318524510375) (leaf 105015240155307))))) (.fork (.fork (.fork (leaf 131403519221903) (.fork (leaf 131404458746027) (leaf 105015105872015))) (.fork (.fork (leaf 131404458746023) (leaf 131403384938639)) (.fork (leaf 7010555477762724118670) (leaf 8781442908838841073806)))) (.fork (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 1450033) (leaf 35737416622125))) (.fork (.fork (leaf 26941189365777) (leaf 35737416622097)) (.fork (leaf 35737416605713) (leaf 97318524493969))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132503030849705) (.fork (leaf 132503030800529) (leaf 1466419))) (.fork (.fork (leaf 63225878454323) (leaf 63225475784723)) (.fork (leaf 63225878437923) (leaf 63225878437907)))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 133602810945699) (leaf 133602810945683))) (.fork (.fork (leaf 133603213631667) (leaf 133602945163427)) (.fork (leaf 133602945163411) (leaf 133603213598883))))) (.fork (.fork (.fork (leaf 133603213598867) (.fork (leaf 1482805) (leaf 93091568025196665124454420))) (.fork (.fork (leaf 103916265447589) (leaf 103916265447573)) (.fork (leaf 101716973625493) (leaf 103915996881045)))) (.fork (.fork (.fork (leaf 134702859460773) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))) (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (leaf 1499191))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 100617327796375) (.fork (leaf 105015642742935) (leaf 7010591510958326464662))) (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)))) (.fork (.fork (leaf 9076653868811560468630) (.fork (leaf 1515577) (leaf 35737953542169))) (.fork (.fork (leaf 66524816023605) (leaf 66524279119897)) (.fork (leaf 66524816023577) (leaf 94298575369917379513745432))))) (.fork (.fork (.fork (leaf 101717107974313) (.fork (leaf 101717107974297) (leaf 136901614297269))) (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (leaf 101716973658265)))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 136901614182553) (leaf 1531963))) (.fork (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105016045559979) (.fork (leaf 105016045559963) (leaf 138001528627387))) (.fork (.fork (leaf 105015911211163) (leaf 138001528610971)) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)))) (.fork (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882))) (.fork (.fork (leaf 1548349) (leaf 35738222026805)) (.fork (leaf 35738222026797) (leaf 68723839311931))))) (.fork (.fork (.fork (leaf 33539064504365) (.fork (leaf 68723570860085) (leaf 68723570860077))) (.fork (.fork (leaf 35738221977645) (leaf 68723839311925)) (.fork (leaf 68723839311917) (leaf 68723570810925)))) (.fork (.fork (.fork (leaf 103916399665309) (leaf 139100906021045)) (.fork (leaf 139100906021021) (leaf 103915996946589))) (.fork (.fork (leaf 139100905971869) (leaf 9298023808194401697964)) (.fork (leaf 1564735) (leaf 35738356244527))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35738356244511) (.fork (leaf 69823350956091) (leaf 35738356146207))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 34638576082975) (leaf 69823216705583)))) (.fork (.fork (leaf 69823216705567) (.fork (leaf 69823216607263) (leaf 105015911309487))) (.fork (.fork (leaf 105015911309471) (leaf 140200551866551)) (.fork (leaf 105015642808479) (leaf 140200551833775))))) (.fork (.fork (.fork (leaf 140200551833759) (.fork (leaf 9371810785588751483038) (leaf 35737953509409))) (.fork (.fork (leaf 96718788228421268288176160) (leaf 1613893)) (.fork (leaf 55531042086981) (leaf 55530505150469)))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 125907840344261)) (.fork (leaf 125908377215173) (leaf 125907571875973))) (.fork (.fork (leaf 125908377247941) (leaf 125907840311429)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8412670170696942895236) (.fork (leaf 70) (leaf 198))) (.fork (.fork (leaf 4899528711) (leaf 5839052807)) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)))) (.fork (.fork (.fork (leaf 13893181639) (leaf 14430052551)) (.fork (leaf 15503794375) (leaf 13490512007))) (.fork (.fork (leaf 14430101703) (leaf 15503843527)) (.fork (leaf 15503909063) (leaf 15503777927))))) (.fork (.fork (.fork (leaf 69521130762156212991049862) (.fork (leaf 1646665) (leaf 48933166964805))) (.fork (.fork (leaf 57729259987013) (leaf 44535120453641)) (.fork (leaf 119310502125765) (leaf 128106595147973)))) (.fork (.fork (.fork (leaf 110514274869385) (leaf 114912455614601)) (.fork (leaf 128107668906183) (leaf 119310502125705))) (.fork (.fork (leaf 128106595147913) (leaf 8560262142083443753096)) (.fork (leaf 74) (leaf 202))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7181279307) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411))) (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772278987) (leaf 14698504331)))) (.fork (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 59929625469003))) (.fork (.fork (leaf 114912724082885) (leaf 130306155323595)) (.fork (leaf 130305886871749) (leaf 130306960629963))))) (.fork (.fork (.fork (leaf 121509793849485) (.fork (leaf 8707854109071898083468) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 114912858300615) (leaf 122609439695047)))) (.fork (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 132505178579145) (leaf 132506252353741))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 132506252353681))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1728595) (.fork (leaf 63227757764691) (leaf 63228026200147))) (.fork (.fork (leaf 63227623530515) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133604958691475)))) (.fork (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 133605361344659) (leaf 8043744303020015894674))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 119311307415701) (leaf 9003002018649834406084))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9003002017000365523092)) (.fork (leaf 1761367) (leaf 119311441748167)))) (.fork (.fork (.fork (leaf 135804250415303) (leaf 119311441649815)) (.fork (leaf 118211661586583) (leaf 122609976533143))) (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 66526426882133))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 123709622509781) (leaf 136903762043093)))) (.fork (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043033))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (leaf 136903762026697))))) (.fork (.fork (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 9150562459341049888920) (leaf 51133398212635)))) (.fork (.fork (.fork (leaf 52232909840411) (leaf 121510733373595)) (.fork (leaf 120410684874907) (leaf 9224371956933029675162))) (.fork (.fork (leaf 1810525) (leaf 68725718556749)) (.fork (leaf 105180088500219139439820828) (leaf 123709890978005))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709890977949) (.fork (leaf 123709890928797) (leaf 123709890863261))) (.fork (.fork (leaf 1826911) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 123710025195735)))) (.fork (.fork (.fork (leaf 123710025195679) (leaf 123710025162911)) (.fork (leaf 140202833862815) (leaf 1843297))) (.fork (.fork (leaf 141302345490653) (leaf 141302345490649)) (.fork (leaf 141302345490593) (leaf 141302345474265))))) (.fork (.fork (.fork (leaf 141302345474209) (.fork (leaf 141302345441441) (leaf 8302034753247350751392))) (.fork (.fork (leaf 1859683) (leaf 63228831637603)) (.fork (leaf 63229100073059) (leaf 63228697403427)))) (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403))) (.fork (.fork (leaf 133606166782115) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (leaf 1876069))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 107598678076773038304280644) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756))) (.fork (.fork (leaf 107598678058756990325784612) (leaf 107598678076771388835266596)) (.fork (leaf 107598678076773038304034852) (leaf 9003074085041039229092)))) (.fork (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))) (.fork (.fork (leaf 9003074085041038983332) (leaf 61029942616135)) (.fork (leaf 61029808365639) (leaf 131407277777095))))) (.fork (.fork (.fork (leaf 128108608413863) (.fork (leaf 131407143526599) (leaf 135805726941383))) (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 66527500755045)))) (.fork (.fork (.fork (leaf 66527500738633) (leaf 108807751488355205487591464)) (.fork (leaf 132506789404901) (leaf 136904835916005))) (.fork (.fork (leaf 128108608659625) (leaf 132506789404841)) (.fork (leaf 136904835915945) (leaf 132506789388489))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (.fork (leaf 128108474212521) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 61030076801099) (leaf 61030076604459)) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323))) (.fork (.fork (leaf 138004616011979) (leaf 130307900137643)) (.fork (leaf 131407411962059) (leaf 138004750229707))))) (.fork (.fork (.fork (leaf 131407411765419) (.fork (leaf 129207851638955) (leaf 138004481532075))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 59930565189677) (leaf 68726792478765)))) (.fork (.fork (.fork (leaf 68726792429645) (leaf 68726792429613)) (.fork (leaf 68726792233005) (leaf 132507057873125))) (.fork (.fork (leaf 132507057823949) (leaf 9298240007368016167084)) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298240007367613317292) (.fork (leaf 1957999) (leaf 69826438324327))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 110620845065368920025317422) (leaf 132507192090799)))) (.fork (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 9372026984762365821102))) (.fork (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710)) (.fork (leaf 141303419363565) (leaf 141303419363561))))) (.fork (.fork (.fork (leaf 141303419363537) (.fork (leaf 141303419363505) (leaf 141303419347177))) (.fork (.fork (leaf 141303419347153) (leaf 141303419347121)) (.fork (leaf 141303419314385) (leaf 8892402629997261095088)))) (.fork (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851))) (.fork (.fork (leaf 7852679267) (leaf 7852679251)) (.fork (leaf 7852679219) (leaf 8255365235))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7986896995) (.fork (leaf 7986896947) (leaf 8255332403))) (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 16577896691) (leaf 16846332147)))) (.fork (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))))) (.fork (.fork (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 2007157)))) (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159669) (leaf 68727329415269))) (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571733) (leaf 64329148571701))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136905641320677) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (.fork (leaf 139104664576181) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 9298276040562678857908)))) (.fork (.fork (leaf 69827109511283) (.fork (leaf 69826975260775) (leaf 69826975260759))) (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204310421735))))) (.fork (.fork (.fork (leaf 140204310421719) (.fork (leaf 140204310421687) (leaf 135805995376823))) (.fork (.fork (leaf 135805995245751) (leaf 2039929)) (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)))) (.fork (.fork (.fork (leaf 141303956300009) (leaf 141303956185305)) (.fork (leaf 9187586568371679461560) (leaf 69827377979507))) (.fork (.fork (leaf 68727732068411) (leaf 69827243696235)) (.fork (leaf 69827243696187) (leaf 67627683373115))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139105067229371) (.fork (leaf 140204578857195) (leaf 140204578857179))) (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 9372081034554964132026)))) (.fork (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 141304224768237))) (.fork (.fork (leaf 141304224768189) (leaf 141304224653501)) (.fork (leaf 2089087) (leaf 115457138711704186634747998))))) (.fork (.fork (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)) (.fork (leaf 141304358985967) (leaf 141304358985951)))) (.fork (.fork (.fork (leaf 141304358985919) (leaf 141304358953199)) (.fork (leaf 141304358887615) (leaf 9408965512754617893054))) (.fork (.fork (leaf 2105473) (leaf 70927023841401)) (.fork (leaf 70927023841345) (leaf 70927023808577))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926889590849) (.fork (leaf 141304359002353) (leaf 141304359002337))) (.fork (.fork (leaf 141304358969569) (leaf 141304358904033)) (.fork (leaf 141304224751857) (leaf 141304224751841)))) (.fork (.fork (leaf 141304224686305) (.fork (leaf 141303956250849) (leaf 9482770506747171700928))) (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3227907))))) (.fork (.fork (.fork (leaf 3252619) (.fork (leaf 3293443) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023)))) (.fork (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3326217) (leaf 3326221))) (.fork (.fork (leaf 3244303) (leaf 3457297)) (.fork (leaf 3358995) (leaf 3211543))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3424537) (.fork (leaf 3244315) (leaf 3277083))) (.fork (.fork (leaf 3326235) (leaf 3359007)) (.fork (leaf 3522847) (leaf 3309863)))) (.fork (.fork (.fork (leaf 3375405) (leaf 3391789)) (.fork (leaf 3457325) (leaf 3359023))) (.fork (.fork (leaf 3408175) (leaf 3457327)) (.fork (leaf 3391797) (leaf 3424565))))) (.fork (.fork (.fork (leaf 3178809) (.fork (leaf 3326265) (leaf 3359035))) (.fork (.fork (leaf 3391803) (leaf 3473723)) (.fork (leaf 3522875) (leaf 3350935)))) (.fork (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3473729) (leaf 3522881))) (.fork (.fork (leaf 3547567) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3293511) (.fork (leaf 3342663) (leaf 3162443))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (leaf 3342667)))) (.fork (.fork (leaf 3424597) (.fork (leaf 3178841) (leaf 3178845))) (.fork (.fork (leaf 3318163) (leaf 3424613)) (.fork (leaf 3309929) (leaf 3457387))))) (.fork (.fork (.fork (leaf 3244399) (.fork (leaf 3285391) (leaf 3482023))) (.fork (.fork (leaf 3252619) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3187075)))) (.fork (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479))) (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3539325) (leaf 3359103))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 3473791))) (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (leaf 1138695)))) (.fork (.fork (.fork (leaf 1105931) (leaf 1138823)) (.fork (leaf 9664782352) (leaf 10200743943))) (.fork (.fork (leaf 10201653272) (leaf 10604306462)) (.fork (leaf 11678048302) (leaf 12080021511))))) (.fork (.fork (.fork (leaf 12080701492) (.fork (leaf 12483354682) (leaf 12885426183))) (.fork (.fork (leaf 12886007872) (leaf 1105999)) (.fork (leaf 1695879) (leaf 15301640199)))) (.fork (.fork (.fork (leaf 15301927012) (leaf 16107044871)) (.fork (leaf 16107233392) (leaf 16643981319))) (.fork (.fork (leaf 16644104312) (leaf 16912449543)) (.fork (leaf 16912539772) (leaf 17046683655))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 17046757502) (.fork (leaf 9664815120) (leaf 10200743947))) (.fork (.fork (leaf 10201686040) (leaf 10603446283)) (.fork (leaf 10604339230) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (.fork (leaf 12482723851) (leaf 12483387450)) (.fork (leaf 12885426187) (leaf 12886040640))))) (.fork (.fork (.fork (leaf 1138767) (.fork (leaf 1695883) (leaf 15301640203))) (.fork (.fork (leaf 15301959780) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 16643981323)))) (.fork (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 17046683659))) (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 86871082516496) (leaf 95667175669776))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 98965710602256) (.fork (leaf 102264245534736) (leaf 105562780467216))) (.fork (.fork (leaf 9664323600) (leaf 13892714512)) (.fork (leaf 125353990062096) (leaf 131951059927056)))) (.fork (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 139647641436176) (leaf 86871619387416))) (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 102264782405656) (leaf 105563317338136))))) (.fork (.fork (.fork (leaf 10201194520) (.fork (leaf 13892780056) (leaf 116558433779736))) (.fork (.fork (leaf 125354526933016) (leaf 131951596797976)) (.fork (leaf 136349643374616) (leaf 138548666662936)))) (.fork (.fork (.fork (leaf 139648178307096) (leaf 95668115193886)) (.fork (leaf 98966650126366) (leaf 102265185058846))) (.fork (.fork (leaf 105563719991326) (leaf 10603847710)) (.fork (leaf 13892829214) (leaf 125354929586206))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131951999451166) (.fork (leaf 136350046027806) (leaf 138549069316126))) (.fork (.fork (leaf 139648580960286) (leaf 98967723868206)) (.fork (leaf 102266258800686) (leaf 105564793733166)))) (.fork (.fork (leaf 11677589550) (.fork (leaf 13892960302) (leaf 131953073193006))) (.fork (.fork (leaf 136351119769646) (leaf 139649654702126)) (.fork (leaf 102266661453876) (leaf 105565196386356))))) (.fork (.fork (.fork (leaf 12080242740) (.fork (leaf 13893009460) (leaf 125356405981236))) (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (leaf 139650057355316)))) (.fork (.fork (.fork (leaf 105565599039546) (leaf 12482895930)) (.fork (leaf 13893058618) (leaf 125356808634426))) (.fork (.fork (leaf 131953878499386) (leaf 136351925076026)) (.fork (leaf 138550948364346) (leaf 139650460008506))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 12885549120) (.fork (leaf 13893107776) (leaf 116561118134336))) (.fork (.fork (leaf 125357211287616) (leaf 131954281152576)) (.fork (leaf 136352327729216) (leaf 138551351017536)))) (.fork (.fork (.fork (leaf 139650862661696) (leaf 15301640271)) (.fork (leaf 15302516836) (leaf 16107044943))) (.fork (.fork (leaf 16107823216) (leaf 16643981391)) (.fork (leaf 16644694136) (leaf 16912449615))))) (.fork (.fork (.fork (leaf 16913129596) (.fork (leaf 17046683727) (leaf 17047347326))) (.fork (.fork (leaf 131955623329876) (leaf 139652204838996)) (.fork (leaf 131956697071716) (leaf 136354743648356)))) (.fork (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 8] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩,⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)),⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.upC 7 0 [6, 5, 15] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [6, 5, 3] (by decide)),(m.upC 7 1 [6, 3, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [6, 3, 23] (by decide)),⟨(m.upC 7 1 [6, 3, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)),⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩,⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [9, 15, 27] (by decide))⟩,⟨(m.upC 11 0 [15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)),⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 12 (by decide)),⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 14, 28] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.sepC 13 (by decide)),⟨(m.upC 13 1 [12, 9, 29] (by decide)),(m.upC 13 1 [15, 9, 5] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [15, 9, 29] (by decide)),(m.upC 13 1 [15, 5, 29] (by decide))⟩,⟨(m.upC 13 1 [9, 5, 45] (by decide)),(m.upC 13 1 [9, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [5, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [15, 6, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 23, 51] (by decide)),(m.upC 19 1 [17, 23, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [17, 23, 51] (by decide)),(m.upC 19 1 [17, 27, 3] (by decide))⟩,⟨(m.upC 19 1 [17, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 17] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [17, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [23, 6, 54] (by decide)),⟨(m.upC 22 1 [20, 30, 54] (by decide)),(m.upC 22 1 [18, 30, 6] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [18, 30, 54] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩,⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 26 1 [24, 18, 10] (by decide)),⟨(m.upC 26 1 [30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 31, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)),⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 28 1 [29, 30, 20] (by decide)),⟨(m.upC 28 1 [29, 30, 12] (by decide)),(m.upC 28 1 [29, 30, 60] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [30, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 25] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)),⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 25, 21] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 25, 13] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 13, 61] (by decide)),(m.upC 29 1 [25, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [25, 13, 61] (by decide)),(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.upC 31 0 [27, 23, 15] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [37, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 36 0 [37, 52] (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.sepC 40 (by decide)),⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 45 1 [44, 47, 13] (by decide)),⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 45, 63] (by decide)),(m.upC 47 1 [46, 43, 63] (by decide))⟩,⟨(m.upC 47 1 [46, 63, 15] (by decide)),(m.upC 47 1 [45, 43, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [45, 63, 15] (by decide)),⟨(m.upC 47 1 [43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩,⟨⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [48, 54, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [54, 48, 36] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [52, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [54, 51, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 63, 39] (by decide)),⟨(m.upC 55 1 [54, 63, 23] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.upC 55 1 [53, 63, 23] (by decide))⟩,⟨(m.upC 55 1 [51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 0 [58, 48] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.upC 59 0 [51, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [58, 63, 51] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.upC 61 1 [60, 63, 53] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [60, 63, 29] (by decide)),(m.upC 61 1 [63, 53, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 60, 54] (by decide)),(m.upC 62 1 [63, 60, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 62 1 [63, 60, 30] (by decide)),(m.upC 62 1 [63, 58, 54] (by decide))⟩,⟨(m.upC 62 1 [63, 54, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 61, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 59, 47] (by decide)),(m.upC 63 1 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.upC 63 1 [61, 59, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [61, 55, 47] (by decide)),⟨(m.upC 63 1 [59, 55, 47] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩⟩,⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 3 5 (by decide)),(m.bitC 5 5 (by decide))⟩⟩,⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 8 0 (by decide)),(m.bitC 10 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 11 2 (by decide)),⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩⟩,⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),(m.bitC 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),(m.bitC 22 0 (by decide))⟩⟩,⟨⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 27 0 (by decide)),⟨(m.bitC 27 5 (by decide)),(m.bitC 28 0 (by decide))⟩⟩,⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 3 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),(m.bitC 31 5 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 34 4 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 43 0 (by decide)),(m.bitC 45 0 (by decide))⟩⟩,⟨⟨(m.conC 4 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 51 4 (by decide)),(m.bitC 52 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 54 2 (by decide)),⟨(m.conC 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.conC 6 (by decide)),⟨(m.bitC 62 1 (by decide)),(m.bitC 62 3 (by decide))⟩⟩,⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 25 0 (by decide)),⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 2 1 62 0 (by decide)),⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩,⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 38 0 (by decide)),⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 7 0 25 0 (by decide)),⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩,⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩,⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 38 0 (by decide)),⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩,⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 14 0 55 0 (by decide)),⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩,⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 38 0 (by decide)),⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 38 0 (by decide)),⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩,⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 31 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩,⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩,⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 31 0 38 0 (by decide)),⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 55 0 (by decide))⟩,⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 61 0 (by decide)),⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,81367350284302,151736094461967,327691245096976,362875617185809,362876690927635,362878838411284,433247582588949,332092513292312,464033908625435,340889143185436,464034445496349,393666775060510,464035519238175,376077273894944,376077810765857,499224186818594,19596021795,23354118180,27649085477,55572729895,57720213544,62015180841,53959954474,57720410155,62015377452,62015639597,62013018158,195732667797552,230917039886385,178140479787058,477242008440883,459649820430390,512430675628087,477242006474808,512426378563641,28725121082,398961164933269543421546556,55572860989,63089053758,55033827391,63089119296,63086891073,34536232497912903700547,239718501879876,459650896138309,521224621297734,521223547293767,521227842523208,486039173369929,25503961163,29798928461,21206896719,56109797457,59867893843,55570829399,32174977212080062009432,477245766996057,543217001664602,477245765029979,472846644777052,490439904563293,543216462696542,204533591281759,208931637792864,486042931925089,481642737930338,34536448719079703908451,244119770468452,244119233466469,525629111111782,512434432610407,525628574109800,543222907768937,525628572143722,244120307208299,244120305373292,525630184984685,552018464051310,521231599505519,525629647851632,552019000922225,525629646016626,516831405510771,552017925083252,31410196599,31409672312,31947067515,31945494652,33019236477,26577834110,26576785535,66311590016,67385331841,65774129282,65773604995,65772556420,67385397381,66311000198,66310475911,67384742025,67384217738,67383169163,60941766796,60940718221,56645750926,302267762492004626020765839,274910391472272,266113224183953,266113222611090,274909317206163,274909316681876,274909315633301,257312835670166,257312834621591,547622564827288,547622564303001,547622563254426,556418656276635,538822175264924,538817880297629,279308438048926,279307900653727,279307900129440,547623101763745,547623101239458,547623100190883,560817239724198,543220758712487,543216463745192,279309511921833,274910926442666,279308974526635,279308972953772,270504289996973,556420267085998,560818315169967,560818314645680,552017925607602,552013630640307,218839483159155665702949046,379611858025047785011482808,35421892403824187412667,295012731564574974149791933,2416686261896018120986900336830,2505885644570463920013420826815,305884946454854524398768327,2476109802223759511185823535306,27451673835331179581645,295005647204103767823323344,311907879299243541086212311,23909610725211147210968,2416152794,4026765532,6174249181,10469216478,36780085472,38390698210,40538181860,44833149158,3490025704,4026896618,7248122092,11543089390,37853958384,38390829298,41612054772,45907022070,129756600832247,116561923379448,129756063437049,129756062912762,402469848453371,411265941475580,398071264547069,398071264022782,411266478346495,402469311058176,402469310533889,411265404080386,411265403556099,31289353326164871090436,33650536567599693697285,33650680682787769553158,394124871286943072905269511,33945864629959086248200,191337842970889,200133935993098,186939257491723,472847183614220,481643276636429,468448598135054,481643813507343,472846644646160,481642737668369,226526510551314,235322603573523,222127925072148,508035851194645,516831944216854,503637265715479,516832481087768,508035312226585,516831405248794,110874169627,26714110299565811962141,37635807919851809476895,257527913381994995692802339,111947714852,111947911462,110876397863,20203726429766389912307142815322413,295012141304800008190693678,114094936367,4209126706414113260082641113392,494455678061052546466844978,295012731600610359648588084,2476152119350389026202514690357,2139382855178826834701491671350,2436553755900015486631912182071,113021456696,116243075385,301056917940763964056211771,291385511383846930658562366,461828554846805749273661760,19797493857452180284986300823703877,3268312835528038054057002471751,113023684937,102284235082,2436495720376259463441191375179,297423793991242605182685516,28042366043830084112718,229723062631056051436032335,102284431698,2466273990020326973536880857431,478750269027835068952154457,3819501137640591707,232141651671581512439763293,272040926715923665818489182,295004909280271238586569057,232141651671449569433620836,308304126367774272855937381,2525627403204806843238224007526,113022505319,27747218134252147839337,255110504842989654262878570,3783299521305122794240196153707,308303240906006947791933806,470287788290532664729211248,1938474340153056681989179226570437772317043,470277161668759962972721524,67797605706495997883648211980384342392,102283776377,3773371812585659403319760785786,30992789678531565876365894257316219,1881890119114936044387171766655,27009186215327559356800,70456386216624327301416111297609929089,102823268738,461828407236833154376339843,301056475002715806500065670,111950074247,3793203041324257920268678074761,2139382855178826834700954407306,3525797111177821447951515521421,114095001998,2357267556681259363553881133455,2079960525695456527984223687056,302259054529800367040696723,297430878405763610013012372,2436495720376259463441191571861,308303240906033336071000470,19554471362786811105982609728344471,295011697718145550341771672,3109780340941191454815375233434,301058836456188620449812893,250274653576205597506572704,70456386216624323759461067773664432553,3729382946277003693,250275686881884169804550578,30551231273631593894323,2050233037134693367833318298040,2436495720376259463445487063481,297423351269384840449135035,461828554846790351815905725,479948568225676996370371007,301058541254246842370396610,297423793991242607867564484,479958604479581744309408203,400169500385016218778800588,70457359891139638563532955323616924111,110873776592,25475914766627096899847914417197521,696982703574227489305465605738508566008275,308312981777792938081489364,24502240263406274219370601326875093,295005647204108173386584534,4594210436187886042,696981374102783355927101626065835537732059,195868859424670205243167197,227305210955793596409876958,276871759909884336914338272,276870283918123871910334945,295012141268698634814329314,116242878947,3109858930269051490465220039140,3763492480676610742045980365285,696982703574088768684406086027454928884207,2416744296976998106867177787888,301050571432061101766021617,2545476759631422333639653495285,102821302774,89162127092199143633015707725931961491289972871674,7356723978078082799304021458930359937515741652981875085823]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 697245771135566968314929170943232131058072285690383094969561010028295767114277641345381560223042926205586538299834561041563412285767120699587839393884161350121551064186887466902815226088792034939022957533812858601838846978976759876590784594553916949185443468236784014796279046172237273686193823089130920548435613767391306635387807661993311924269732293552464979484776701822900564991898645709303991788123860718898298670541797852617463449829289376561456410310909749297824613866101292408509475632187296219093249557144670096294703992584099857227620794294485247789734222701681083040888702877317727953391537166520481602036431755993257534654950244091529832429272444136103868841815322482127052068078880498783229621623079544988269002487831817762560059211231866142368862315821027347591288334443479214902721206402905813146382906672260776130859732543253245450566330849327036869234675654880982142150003839873465465042954685967472007019815863348888676436274880259483029999295071724574598501170914429931646847341280232993989496991202121143398861868021713047128937171610631327634868505877285066729245345787326049609672890348144075705422737343165156218519628300381732013392263429757473020931368382327205059605405963378201872250025280455847400329539057082291550978069218838157890686730504522036359307078872646950009058832545326122170332085586022030996695994171860518263992651146812148552661732246898830118717425020229182218696243383155408210341260381574820988529826026643659495536671873470816101543017912975357065930759344532291853883950011952969684998705467866041688120743617475411772932840736702055408453443759964948787459804040220052143855910043250050848802456533358298879655218362817168954674253907035595035924417022189170476974225425662624180731160105707882593891171615556549505376552812404621544874743790902589198348130044440890004056425433720068862105036099992001037507368955875976296236935771807242305782446592032837269192517640298393199445772702383994683005868294310054251745458364163917427298886194174655463059219042548057421856334876374635457585542901817713146303629551583866714708819326017144745501217104508994855097792534264117169822750936239692203622315475157662606246726281832545748685669407328341848051457545648280734526019103392881272053151503738771410755513648322428180859247230431588089726718927901792958950527580833965066830555844239653595159794372875848860020869122444176589894197918104066969748685221023338289706924012127497869992719543843880483206005672877994352311961032779782143931947606744836952791013123040320451004330684597483675331957848024429084419406791707205928652360896287104237930194562958827119758143552786208930299386229864594444436656692815437808682102910749648177732656101927867681602887388559982252430223219552189342397594096205191317248592679139547359848999664608371495425918182683805899793205668796973013278180102417928548497202346221785586621777906314564270410527720566808650302031944087008902950002188956723797706050725305002254771477664331042100352658366116251761568201029127707637597581221850680837312603067390727741985457435025230937693261606805720479451281604290051599994593990558774477617241070244250374419294627764846711275845743825426795319246406775381421517734470598519809607968318136810185770015214325835245043589127937385307357275147718702042151269669519678372001601994951172448496292263450776881863948853343997653887395862252551774990039754327116928727245190845732314392013539515152693115808214344249170854622871689478892667075119434625779085463024652252520057597811151698426789357137645012444749653983400798523581340248523794671139974618714762649621177534028025513090705991388173005610979990576569960208032159450542042754979880964052278925426590212515806444208854330289054622090369372631886862397742245048150718334422269107895950954735992226454416911364743825867326869361538346981219503328925431680114073313884938991398088085190234543838765596018203925926072822309160359835436579731515923007990958916060898784159937096180624487028989013243058681637756350012119968770201074312292982612448924228574864367567945843085513016584859990904001800011055280534909989525219200451164289840805914386319362735046866258461154908298502219496911115437555132060840420540294567237550628980258889883295124521136677223025577295874)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3109780340941191465814249509470,25962752096817538850997489246409372,111947453124,36749337333016075899726,27747218134247849235279,2079965361398698948907810526032,2476177510334501825987165655889,305885979580639835958940498,114094019411,113020539732,110873252693,86177190742,302259202175810550217937752,305892030166741407243735898,2268127411667032521142139196251,461828554846790343225611100,3793203032468739777816115024733,2416716485041508486718147040094,1822468994867658184605565195103,1399390647724161613779391335155947724510052,2436488466673677744486849549157,295005647150034184015811430,36749283289818937463657,96915919723,422944090486426177749676333424701661390285858622132941709488067438,34831632655246777521008,25475944477188039748974511996179313,285340734711801393967174515,301057360662648111433388916,2436545287220325404174139560821,30830530401702795198825277953577846,301057951030489675896198008,30992789678531565876407674893996922,26043881735241000870702729293337473,30992789678531565930450872033055618,164841148185308651430645697692759462789,5709682307680071592390374242083761383137514374,116241961863,85080896432399606458927044153314349964,166172891318783489594643439000368780176,2436495720376259463439580763025,19959772940113096557003625862894483,23909826915584906826645,297423793991242611088888726,28337117550869238256536,35420667275173707649946,302267467254038449236808604,37487134778853996598174,305885389230740095793468327,33649779844097590301609,35420667275173707649963,36601258895891119215533,20284846164662158320711406885868464,11463971552268592670908670496291684694258881467,2139382856949588158390166885308,93912542674972130984268088026967918352402088760276,23909718829193849738198,2476109802223759500190170059735,418008781797286446887536763532052069312328482785778701575692162029,2545476756826886822871376991215,20852545587093990983670891913942000,11463808173528260312116496882930177430578729970,92816594787550148581474041754013392623481943725043,526611279283043551086288954733179269496263033556498349506706805752,15578703124155107335238112896848890,45720632524564519734107047679980449888097746043555960946616638354948002815]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 150427848947890272604760232420174932467053364132382226930907085157831783026663353136433244744799482250106251390973453721119748700480974831692519983652449862558823986154481647748450785847784824381752366575438464306956541721218260231810964962863119923403590774818418156180857128586397713299158507096194151442738703734220724458168566196286412966850223571647972372178534671138480880943872177349861010558968789074866695786455154227193648903622085792971859561255648299761240761298107693441590932373032917075432853138981357854351202812490615852002346843818888546626637880267677226570591107784358433522853532010747877060698192122138976723067539595836234305866736991769330394916197356736218689976821840572525509106633723935990402059816855508707860635125344800016013028171325032976470360363908857986127056126889347898071223916228604410822957561480202591850448822707473241321121734231642648316884426853585772433526114383888979551542669534069037589078179062873284876229447880332153676943835117767144975236199353552505648259150013985807059841426840274637345694409668976776060387728123222380231934412976961976049323204673910455607348012057429068288988016926818075654097472883985834644716169905226409783168464939762121400459301189322574957212052362859841308411399131496803943025300592230152116675553440934579894808615161586206687446632727422829492560496388409327776263562113010230840497587403628774159628130940873492535366761079097320293221229842698005389470999747100852424966098911886230588198520579529850361402068466053941811241141569773938743379297553859559852602129134709407684494168717051371284919137975217354815395535977154404222939044470406079877066791775239298929994043151142508323670712732744129756319797155628714405748950071756687229395036291427157809859958512212399758781701405402062392072126669180194403981753152737730078587535409475222911277866292150530563815611388412715812516483510020849026879784386753233702640998735396742060470730863615377609014204697059796367103062088610286955532905740063813001740799149776869782795980529495956566294268554302631145102799542262425108024258981355843908225640710097657093739927049089894726880012085511346374438231642586671400435643632571512568231065799013372973438286548566725399725423835693985727588381217462684418267327140725127402202571987478698552681860316778138817094763455397814577384031542547445788615889614101670306490691566680680459765588908546186727680559643316257136145451747558936792513703106380554623103539476751378433272422665930221858400539706286033179818060307118578424021915484758371932497450905723026832751071047338849994665871934705553599642935170460281951393539939483165271883861026368595567310523698091463247799854563793488914186817616696414551950051289544992678516247593991613996944211011426953102335446683688380837546308578774240627116817106421363632501108336721731349476161748930288404028164334693535962255895701187546230425963295274678348971023989809589014740352256021556399607296163376927947323390497661478599859740010679476291430304893458624473632442460095876622680067726694495544673612)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [34684040540910610682961,288967363785980987213878358,257528946796050265823351899,3773371812585659403318149387356,696982703574187872805471228387572096930914,23909772878986988360803,32321614270791040504933,37191986873674107360367,1399390646182648963881408310904562674504951,25962752021863695313034906650055944,2436525943521749829172438078754,696982703574187872805471228394173193688360,15416493386690639906371913330038060,51628966329572565907989697920556516613588055327020482221577652,2436488466673677744489534002613,51629088929215835179098366588318688638322744826150256909751734,37191554706249824998850,34240472037204135482820,3763492480676610709047746139589,422945697375391654161136678695367918988217368897134972546686653901,32026394321216353146319,37486702611429177890263,470287197922664710911759833,92816461042988595803736805857578739278532871558621,287726349874259400194496402196063388392041032955395397603744509267148351230186383071499285688815936975438468475048516597488096767]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 15916269705422999197170581189216621141551487437322699534480964916505933740966729053072135150786946387803258860611017277319946337827413324210090228861188353115751670750383847445206486436333116714412566730576706283269176113579471289305637861717228867708213837719348364794772632305031547115282530557830524653611919889642030467792402857237333394872423438345627954119636696082651857163517419720836974866359571752309776255924682874552749873753025312734471504595395276508899873087592723344303528512780911990116186643313635964889149905898792336633338165831126088251773110207213928308328356340167557788636442865695383690330795292119069199331396733196184522383851162787519822108464615131232500275852756550894062741722870544031981428178865888539140340501302629579797028039912967913250475299274507546467066190964957230126462689406708199184510902762753389284624136590558315534845246692399040569269672267543405688946245459278030546623001515708690142687056438336948920275036730456399987661970822893303464228059407125792879208197014042525864755515015443669890628461385897262206570157863703482453549926485323876251364547034563049396682138774979244483054796669608893143282142357418078506926769149969600128711329923226453759264027628072276654653495836487695902952704000397226367001800601687292119747404753645051707684637399405603123042369483479631757754778748487913691994449575365845216509376389164537651875254165877519618127490433564655095864722228058581578927802487882205450686927507381817934086567197039633805303139148912681851493946057451064766403448985512238627672056544661242977484194635812882086215259651320973428511852842585622208840454876037399453558736945246711110578228523924346183068124409274472311781234785995437953875098137345544373858820608744547596093219656578412748457882224324180295768927344911595768943524356094135317972987468131077857173537823097545191443265818078648350805646121428630364925460251706656171009396231025912560158951972324349812725783424167380186041958683585964422216572169601615490450033722908484978329943013242662819210777502541834761911875034938141007156295288897540086153045711221154727620263612401670159565520944419757769703007971316185666683482247481410942960578523559715515619259237476152832945272424207480855478947413756808184086250646608038559544620762629769164627229336690600033997165527047789949645660086945345095981558807156047406963899718067079638073368424195342767018165155722381152644159756907857119693324218978214119683290373862748412358693087237694762687758120437444143565453342057228729508153022217254495839708283356266926018356486624435827657322485926991337241794731962877192486981218327981913689682294656559403906050259159986032948894444917753803214362216671632520752698476307636127504766352431389871726906357159591633323099538839029078212445940120748661787228015139272289880823847538377706654479212640128155011609041433498754711248565542584342543358102956)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [6302337110387994199769306068577652084725250181856826234404,680637185043761743939122031412482794526247,28337549854633500841515,6302367043769875817628722043746865350114555606069738378796,6302382013201020692846157397167856190656453498202815370798,769324972166845244374947360596151465157488764347913776,6302367044866180495159252681523928181872069725431700821553,769328991653219726535636446657993591555724015425721908,32174472690159508330039,34535439789602838222392,34535655966783267247673,27451890065298370401850,34535655962384952006203,31583672463447323907644,29517529023204852635197,30108185121534821668414,36750039967126250624575,36750112020318482077248,31436639013189729228353,302259202175839138057459266,340930363327552033328272963,442483380261475680100226628,336094070185619924984600133,319167042423477278177629766,324003335781555780356019783,355439244482730615270086216,305885389230775280165754443,379621450313938522672109132,253902021276796855387788877,297422908529495076428682830,308303240906033340366493263,279289906697023172663088720,297423793973223807016080978,3783298311641415378067088447059,3109856503562975099229216085588,8600633083084024328786146398639701,236630168396478300677392952305434891862,493256788495342665231177303,493257378863210619048629848,4090253029095270880087980480090,4209143638755366494641562392156,113023030877,475123491568991181428037215,489619974782594029768021601,109799380578,109798790755,109798921828,109800363621,769326433668504356007804495912477583601300542705800806,769326433668504356007804495912477583457185354629944935,769326433668504356007804495912477583204983775497197160,769326433668504356007804495912478469081044877783242345,769326433668504356007804495912477582826560457296680554,769326433668504356007804495912477583349098963573053035,769326433668504356007804495912477583385127760592017004,769326433668504356007804495914897206163989674191132269,769326433668504356007804495912477582826560457296549486,769326433668504356007804495912477582826608839030642288,6302382011008143728858001336698371631780461387355358926450,6302322144612387684415934430623969595723950790768325990004,6302322144612387684415934430515016364419132188076844783223,30255578934535570724472,34682797512225863112313,4863953572553266812,93911516579318920935968691245229003324211028465279,93911516579318920530211559237894200382779911739010,93911516579318920935968690034384722325916060391045,32470161148247404025479,2416677798529620899475105158793,6302310171990171777491884292780581352591276389081510483594,290167876593017188353742475,51628623023633014929409768728714542688098328451215638312425100,6302295194155258677718675933552621121096681313345780225680,769324972166845244374947360596152941311345826830128798,2416750342639167902335458449066,2436534410725430145565474789111,4576066273292424957,34240472021809630516997,20447046011897116604632826269275950,3464738239995405510810762525472310500914026515803266371287701934053170,25680461966938727683892,167502525477800362327216208234809530221,28337549850234917918583,302267467019816075650635677,2416739461273719753907621894048,27156778182317086840738,2476109802223759500195002423203,3724005336778040008708385937317,2436525944407211570107343935398,20852704107498876407818934840203175,34978161647371867461544,2416739461273719729718365951913,2238410805652363463629657446316,2436488466673677744489534298052,51628966326580873528271524741052907308340217016733984265508835,34978377824552296486884,769331914522689919144131108855818523841583748675442662,282914765478284221047969767,51628990819569666229674539890027692011571789547834929745139697,411048357058066173695498227,28383337892912577353981136673490193078603453321936962832581492049427470327,166173297343346817027320409715485775866,3464762926381027941476443986341376466096796924274557186659938368657406,162185045507960006854077768269140465663]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 20359626252118731490630055949245482642708397181763330451069684766173528016350406582740214621512623606125809359912370785943191929177268801882593976127677138935658636244521439809939848771499780603494606121542953616981161249855573992147647103955407698100062040961340580841514616288668644144098812072289371548733850293380291058894192793596202736248669491167017488439203795073061270720753682138716400379376210637894242048349127116891270277534410440485409107368301921204777589862507939493744297602478283722833047014039428328605155682209699953017327994857628468085803168140448703322490586492413077048798091450511012534399354821349948977688260591415400609474388021404736972045230854738997444519690986469655815229378270996225869330317580933449060956418394029475653151489371727970753945048492429175356555789965368350452969877809324183026109699616627301632150042223999353837193080589799620320636422637579631651903994011956108058220448072164868924376572219740963066718278222512505130858795362981086961564188963312132245424207998494818647502732116676636158054830901052489522241525355699827438187042635990285370222403219333211047221786846599228754295235434450338272688434160303188393112353117523202780482778094530258204376240845542007828245873475028504891025137224899941522795556898765315998952849791826745662231786790515157749473456655107937153379129906586553814589386740725143913236992833867252709067623683524979006330921671420848103147421466111049400609170188439087614431307565664123576034701776740652152253998656877640566031777636010598875947233554343729899908792025691368628199661649888970041688236040855658426073532614348355882259827151610736318280035691152076247889233057588239873713646039768543132277659757704051386728371893944668494164946296416811192478135694027088422321737682674937068026992897440629997015450179142934918254337353194421079800242925200518774782305402095062428777250948054004058266157011897769748222355914111227101496385283558406304942630899833653905887205537974866340182303958100533669008470986926624527566986789773483783689309578113236225714991937627808532094455545546152107406774868799788352990340574109309804305772707519149243769433874793099432491037889890508285228244510348248835400718201712186352035460104017776067873686522316015102051030093383445737939029795056379872656296532417686539028242269141131260070886105035352418172849672858945535322929033887265578845534847197048687530778115035405306660125144720468486686741606304667288163512293837948166524781673757172903669420410326807623842914315612685760952313093862619963843005454524889274490535177052070220722142540735278848249758601498656635124613657357632796053833499890901846799820239509948783089991240155395394948894858948271828050786756794166062869020211895413351224340240160758516276554031593579354163880482962700811828358163226931826108615012143371252355227675776295458677532901347424424858990895484518114426613959614437446446137719876720569089319165770701865491959696968895964580853939719573127929411055597364430734472394495056571917149353502907823880253130755510451536673126233541604955743919273271450057414465168208691737019686751980051050187463045926279327728037293050128535732242108528332590622256439557326417104293089258447071983286602199689063724894116639223720003305534507434117984070965346724220936829127011470510009913536016650348362501808431227152840322890019607137617325)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [6302334118695614481596126564968346836886939895358870165521,3842681951956134581177951197205,284123838835811646958573590,460619480228118677377423383,10385851615280202687426567234557977,2079965362136568718453262358565,34535493832798366832678,3109858921414632362678089488423,317309547632615659758158690172641915485339541842368556,769326068471539103141555054156042412808497811512793135,295011108088942715088803890,2228552016921805903403476981812,6302343099623175879994557952937127360029497112401917941813,2228535091960079097015898347576,2238416850724183394544560216121,28337495925805704812603,2297896001934901052658784933949,32911838036754411624510,2179005401573027461312218011712,297428516934256610371115075,259945322155253498645157956,51628402230521340990922137724294860699860870815793034602911816,3464741532411228570856559381083864214928667048086134539360199882741834,93912497991788045916078753355918561682428421118028,34831632655242214119504,2436495720228595419067758450769,6302310171990796198357443150208713131049176957798789322834,2357267556533577324573147830355,302259054529800367040796756,3109856503562993133419739551832,28042438110221288937562,290168320341799025710209116,27156489905753658497119,422940876217881098986511819933395144270031552837376800384513120358,259947093583189105867266152,290175845820747581702445161,252571818262182395195226978814201174122,301058541308287839143499887,307090477604956506113710194,229723062631075845329590387,301050571432054504695732340,6302295194155258710385783157962713613580643626797139138677,2436487257009826217531498338423,3423140386208716929,769323143817780596983493093275620069018694140630046857,769324972166861572610917277093210655294378449550350474,261155133526676654541412492,222466703393909317098969230,769327895348585752147964668575236913081284563983308943,35273525729731649312913,422944291353642784852220218471489971621340861471392090903704672404,3109856504005751019983640270999,51628966287656333172500314397645901675116910720483016062703769,297423351251352848142473371,3464757988662054346989065286158123420978743646756007618672491595471006,36306507388855183972512,2436557382677474330519436204193,165508358440621088918065079992240740516,3525934928721257509079556954277,769331914656494388341472854027659024121763327290808487,302267762492004611255802025,301057360662648111432374442,2228552016921805903403476588716,295005647204103770776639661,2387036154918913922263687665839,74445774203715786664649797383481399473,36749301299813494134963,257528356446190115056556212,227304768017763046341253302,281709381649664939238496590,769333741176652890921202089109713583442352209262975331,1260165177169609706096111527340017896493736958324054375,470294576908542163070753129,36601078573765005842795,243021246520722781740603757,34481304688683962324103680413309294,1822468997524277513199124158832,253908023169185270478725872963636599154,33797822254624552360308,37634654943364911503733,299849023337181873363261814,362693684952237913229597048,227305210955804592599898490,247857539806734889492552061,37192960029470452226431,37488324008449295554948,37488324131611509561736,93911516579318921341616882105646684806483553982858,33208084958790971988367,51628917295706320526083536793222585831451799322956301889608080,459410703171512495842433425,295004614078322860752017810,297430878387744801109088659,459410555597559907776633236,459410703171527889005484439,259946208121428378947197339,279289021235282238562310556,291384329711228145885452703,1881896165367509754192568359328,2545476756089449403287930673569,2486073775323033812326495164834,3525804362518949643505245526437,6302295197078663452915647147100349665954150017154342623656,4090256657200985375872209492396,20608176124192823071773857920719277,51628573968805910165393095577623132368074158869890603349875118,6302367044866001909507969802188659581237738140952239184303,51628794648155756371375927228157560683780619036529634074597810,19960248367116178744670220459284918,85080896432395979681468193672747456951,85080896432395979681468187071650699704,236630168396478300087043061359214991801,70456386216586847059251190246918003130,1842276036823921285408309909951,276871612173775768615229889,19797493857452180447151076344535493,2228535088418015971499210840519,1881890118967272017599482239432,461847149182795861154798027,696982703574088819461061451322748981090764,307094609207254655270558157,253902993706008952314042989545632242127,430393531643407235837729233,379621450422038109479049685,290170534041230249865812439,2436488466673623688094765652440,2436487257009934310518014187994,28336937351888429029852,296213834703536110908840414,51628402305352051743988753717630151445482426826696373061458401,36601583168240442186212,28337441763843861027302,187009140617222875335308292538894410648236616445865256629615950816001151504243720849889769,2387025266911683102404143880682,276871169560024181851691499,18199259295180862886298241711057086235334220270,150218342226820857967099706199779580399,422944692965572178783356492636224638697295841047415380150446365168,295005647258153567937763825,302259054493771569484634610,37634727007558166059507,36601799402618561010166,20284846164660830155138099798448631,51628402230519879087871393247744310818089991058574518303234554,253902021745186611139287547,22433835009961551174141,422939871464764649636380244196683085597891482276088486463695919614,2416716485041508486718147172863]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 382149392699482202028404157551837670880935665593436748591690776663534358717785266886476944172019587021394406667282740056555697300632385496688606500633925195974535357567784758107211289921682534482577761556694876481772109719818957445567219812556975550856636966632690239172840638020745785244306647078396879324203331714020684286382070422704716976198102603763064432672941820723064240816251221388377357411677676337441644964910459065743824959930266235427800373890276275440574614263050630744552387450435045512930506883691846980834979716934393323262317884968695819062805955774984588469158413340497439751004400809978274332804839016324947772614347104571024939948251057488311967242978922268017923286899285802395663758631999073800654333333799469882181882040278035394359707638485408160735035313924341656933384575407680864162869706126143517986885657775541820546664929409538815884206747410528400085877681907859453051449644322100919350238510781649537459573123513855916959001154210009362205971002241337020968716446156058483207027941744318172598090718106843799941388321792108090148420545482143305371847556045430324099826239337620250717870175908329470194897947937709082054089646696898277381242909321439263154308059425565635083628712634318889648930719814263096828674200790001443409901392816359637903754305012735275264021392698932931871627742173635633026951940172675278564905655182938635605540121557387242948968596142155555006118243723890283188648241464960185871568119773704190603039869341898709092546451837953682946290344004793564681816095177459364285951921885827914490172873670761311683090813128072505985544622487568759345954018357417650363181954273192519910349108054329621734835718446030876831225248526982394354635865283522096913920384392504172706461904646563131475691736007264678005846759400497492307683483872717553325183910033357025683202164893545813042454115906922098572700251389278401341165343681939877347087150159105741552139306143970272147119562844028916926886211620896167633328096742107554296453922676100922106334558061122648295287010809027206221852800429074105359339050225346431133948506093523103202496395060936277855485168399703279676766022552907768372783466836981263791399021245754634082715643323774298795718299553444436257228361174601669268205356617605950236136306632254944873452553434992177407421094802719730438987761171047925837360070352528989628187898458872489388433405540361700341335386097159267496252967363701376425116088515560424636935826946479679749424401546424138789264044355719264442412828879091191916782942901885647775616071310013134556758431091045048989413976873819178773915150863478995166369801674572154662747570548338577114561694286297391670152171871801053729747151511559843501484292233224920596523827146456140694245887183918628091245689918515665144081327237048450984503234505716320520932348438675564876755081351949727902542878032173334445158177142347503878514175747182210749473483450760278995524610752353270639745477290620058289893731917440587060683404322717106143272928234228323506058833211261740563841820475727620066199434015258868659879279601326725200974194503490236645297172774663447351380630910787208718850388645195192966874539397095031260010035783221061909562768529157412993582266996194871953109294604640854476715193108509255545541344990826343401622986682701717182933827806193825480028105452574167817120201739925688585165291022240020305655254862200013743552119181700840834986385085941511798277221219618526332923044316704266425030132043979107377261583223365280428155113283602843088504305377371271716376126030980)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2971186667866800910915966474754,310730685662932197788752387,2436488466673677731293783857668,297422760703314519340653062,1822452069906255648387078724105,304684285785520993186748939,279289021235262444668557837,3842681952546502449131768650260,276871169560024183193868832,162184639830051325739460424228714715856,3109815400085126236027799542484,461844935573579579212274389,3525783811222792113366019250902,3464723423825255200034241877393492623369851136944019251908099816168151,9539021569493110035019335308501399168373190399372365535960,10004900213916340247960272804755152404200068836972637362906,9539021569493110035019335308501458412379972143828822301403,9637101284108526921954269518239078200131571447648572840668,10029420142570194469694006357189498107131186918471118232285,15603727120481248401687583856947109241092876011374859642205599772081521635571271932639,3120134566063294672903681010855477522714091653136161077809364884169025812605115105,3464723423825255200034241877415273353308822382518678166566650314365666,3464723423825255200034241877415281329650451813584356289250880362060515,3464723423825255200034242457267328251942644117939309521086917831236324,28383014287976490598680514940684782586425648613538336752819790556900301543,56377825827973983312616,422941679686903228115649722602536898198492154886644153440665082601,14848506667860637198618251117599471,297423351251339651318586097,2436557382677474330519436303090,2139382853850607218198875577075,2228553225847157128277437029108,297429254335577019732663029,2466273990020326920764349258486,28383014287976490598680514941175404433286885630161272589431014114499697399,2466271563903627561578576091896,2386991416988733892787251747578,4040782583748739252703300098812,51628794648163794853383250008858364755008741248812724906269440,1225136165147423413257320280452261236677380,302264220284781517737892615,31879288760580645821193,7234148276030813192048381379667334156210606759608227863306,422939871072421845931886639717621892680944998916935958155555674894,3297028567968914194,12332715314162286802272137536871193,9735180998723943808889203727976641163499221971494622075675,304685908125993219816987421,304685907621590061551491871,304675872592813963555412769,6939909132184562531243578750454534036962590592605433010978,3050424501049752415786249100067,299841054757941240663939877,307103759260823717947415335,20121962888672446874397580663233320,422944693210810377437840303272713572183973843655140975319641922345,31436548934595548846891,1355807253637117919983243959011779775306543,2456268906358843221427883907889,51628402230519879355480335630030609360502432233452469451397943,422940876217881098986511819932730530272141512752564126112722361145,27451998048306876816187,4107678717906164541,769330818173274777958909733307490022240671795869293375,257528356446190115055901505,302259054529800367040469828,51628524928940563841126931143969845914073333793589016420326214,297422760919513692418054987,6302295197078663414794716238941135924702811476547333430092,35126762546024131369805,31731696813386354170702,37339507038180726315855,27747164064665387047760,36750166096499361028945,272037974534283957713115986,499298908349729660140624723,301049538270257989645081428,259946060457416992473520981,295004613916182279050861398,51628990840523216676105665496487459286570713380137827608992599,6302316158301502705735796680528131727354284637932301491032,769331914656494373719234594993732859037761438383250265,51628402278413653520065947777915376093809757673112652209363802,93911516579318920530221462759536721055880230378332,30994017786378045936772819428776797,85080896432375420562882314982115384158,257528356446190115056687967,45059183765722087085558027321939132167485360760897328886434144890812767072,422940876217881101178808953654031570762763101701078120642387549025,93911516628325564028731609045769148946872228289379,2545476756679745222442729479014,299849023030805142541474663,297428516934256595875502952,422943085757691957290437823851908539861341569730194571982536088427,3464749758527012496163968935055914988621448578246706787348024158231406,4468072241212070768,299849024472097779044850546,307095494650952598994852723,307103759981399656179080053,290170533644843099149212535,276871759891869938404858744,422939871072418847660429916644099373345061250882167257352271698809,14006403423132898435764934128416279280176995198,295011107998866309462498175,422940675350691418953546910736104072423287560832494478209158912920,20852783346543937684947298684771225,2466271570397674122256652737434,6302331124077287692382976926934215573817667620894793964484,154206675261193696308501428277889604549,422945295886124789725997141490229546972111875123999895230174632917,3525793483662492838916586085335,20447016290455841378974566117940185,295005647204103772118817754,295005056854223827994549212,2367221859996695764190116355038,259947093583189105867463647,2456305175609279303395256867808,70273840993099402357278384460610043695943097572481630718412727436725932551447559814052757650508520425,28383378341061708000750539432611959609124491281266023489104188197666462719]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 42270025479402741929508431244679628934851450085600396970044067386963994456396596489374282462216970315191897167358615506446955924261585470463292329005808074712996906273603667790490053911342279513322029288285150128281202267653856459328788727174170951204499050723673709191391695273146512738249274896073917654828498343461573329298773780990775917071973896356170128188091423830828242946370101394271411627941893628611814696644433417895240648884323277403968388582347655089658127658841926654739917355728847364707875584720005747634922189437562055819501610299134528414335473312327680771859087833587141388083713556111788067039913984954282165941283776408768523717078482147949629254802876528758472230878407307721861484679847519890568096266009769693791093864840259535825020318487844437405078837243000574237191598304808358051710024607060099203345880871406259045385136784110552815182563822756804896802027748519104980495587061591388577626982759285168812379508307611234539274658579806338156198303470037238199148101786048515224639615947339861228440980775218961892334256659865324910351901490276673736288585328993095846856049851121623756854669748191664438739478536224925054648048901437632756553825128003610871721308781294447374926296922931012401149524165546930020594863112679950232222584912538089959027443948032796564355951992282655424609528618650724836667058950969430881302863333350759574173869812341411166815171890006770522300765829432424026175843696359802465691625011431632802588506167512178144559261382114165147859020080134019148623888882780163292592860308031003061542318884639893411487220522087179119168827395691527214121700754739922384643467153221705033429317579642140849367897618085305446961303837498644887690709113845968074746817105789572318570608692749927619307718129185584175425676105527003345808458084130305999595265431251269178917649891736117713260554948187986941891702055317244163556671223044198303213951369275067143883594184646692574933599964679652448315715107912965574521712373416245718263320259230998175886985894700032708194873877818722561597618319006061719004778715400997476961985030802664676912464088191284827828370794307477863021135607604154796803257999157816101926409475741484070846692536720571245127395869011766028617335345119522197638960404509352498264434717321807748258990598146279562640654108396075938856693015389576317022701076914601275830268219480745199154764617982690014859355155983338498308615333798947524737041131672766361520304764678193141303484128961373271358902149533483196445659009935096936973952967850524470259606376405524468136742488885808856952087108872088977240598234230513813391681009053668261869305269623608783492886691138457005857653386273643411529285074145908971821307671440785587905622655846116078002199615647934539352186048092506607229566680656326278417779679670651441760639108962629521527288074791065475497301700896120228268562378187378387174789030690798778261196334368451467931595227066583387268555314352869662009935454435964902355811807181067266105543828714885743136030055559095329021977199060726473763299303361053915273430951212912434000377716449550670563102916373039213180908255561293687980845955621451323322318726148971522486791571100826658654295157673747136591445883759994394827775301989696172407465458946340666350204099077290200874215209190255880461892949583164274413843786092083553326960035752991227687995968678501031853986832073214133770)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [166173459780896683451999504693614681106,11062481899490220437428360996191008725929860126,299841940598164860685458475,7009648574642826795738430157866328088472951418460133714452907579170674221319414335936787510149324867994000478,1812563058030099669030655335521,222469359995307095705197742,2297839181240535336194228264214,30911660040108546434440618560199994,295005499630151179220852028,226095842198148417166548285,295005499630151179220655424,2416680216823981986503558208833,2297893584083135722607916260810,33797804220431612353995,299841940814399215719194062,232141209364116480169123298,6302295194155258710385783157962720869201957059745468030446,769327529794590782761593863151149362038285103235603967]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 660249758265234924649487152492838530853891310397982183239355816292046072075919914022730659182396958092497294664149845252303193187636713003269900221098434995821937941519734144999107695846173183110587763177143615640693512840220851950406644621214596002397429666897059242241932262181130819489441852351917014843595228043740439465774971290735979593656021949913606124084985105988927946554298449870610908894259054704051903268903028716317433129638636562549600373138077142952827908607673470847162007034788598334830441079314461455633097587949516374968765583513256894391702856375424793810880241676111666909260391196496214002441724370218311466567479518566379708286401880829221479467716399313256894327967175084216366624094515239312424849200959978601170358753860775989319072341211013570752356724749626496933768082912283382968160231490134721371482875431972448461908555424107211672702404893338126617713908538890156106356375181183261219904009450495038245575880101130403482669655561673347467386901560270079812365758680411705492520190242655181679082751068799795439747189564126068297030101191664855597698877885937450108488375321613906368667548651189983329179203084486525561237534100752883093865935013662917274513174286677346126276496930771238407794733662808516524220433742063493732735009236340616297635237603101749950586757009492600811475012205010587831106071073707409509775558392424242583442298903051730771155355808798767326432626727669730912181669135786514880321715498429057108158940684228368181048306467230320819325113306862050652391198004082825854348772626147622048493742773744940426363886203488787742103104522144819234364825015373017383792568493298386096483772887265520252888915243827081759193528203406142977508470396802252734291373562175673429191168728079984187586730965973550804693366076702713002500017441089441363444016711419294040102193738710200461696307220048314043645756765317476889758249669455215073403956220455184907423253222476539124527510604634896015583551481148961332531460402628402206824644362640829935048011909572094498132718989042328607961722088678490896656464394147743511188365669838625707468443049762545990623214525154403421043446143952564796171026043644528106656439099010108423093332400912904962101061425314848742946512112702943352773293275771231997430800580442150773594125919165797366326122673346837135200293749614398213429198669149930060956693387041012878576239127679925742293381504282509102363291015286154788275209977850258244959509712936933596536026396181771749748273780174500788154372579588413050267469445121627133953586024367023681360301029097543093728566087974048808790226372137876311613146591506354644297504582788966085594751912348661066790010210152709002371423767644757716187793001164616633229260219166998449578360863789664309856967334116443855202846137729030255516474295743593611866106368192469743817030885555677651306070967442381126369652)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [284123838925890236575751681,2416681425749801598933709659667,232135009168210984311365144,2139382855178826843498389610010,15254075620891415865506705872920092,299849024472060377393962541,257528946796050267701943895,301049538378344382580563546,307103759981456849305902702,299849024472148353088265841,2416739461273719729719708131100,25802975976718726094291887579256464860890336909822477536083966952167126932673137942304,28337441623105835802403,6302295194155258650491433876135163624129388221698574655311,11463808176186391666286799652524971625549143894,2387028896198043255503705382746,307093872112330767941443423,252573441607618231214372233678394138464,1263279692931679371526087973231215791349601,291384920277302867188096868,261154690966963866065608549,290168910637725959495098215,25475964284228668315058909844971368,37339579102378276298602,2387020428994507089476137131883,2387025266911773189790659452780,304684726615631593969065837,304677643984518454491651951,302259497341767516307955568,31731822944967077961587,295011107998866315905245044,37192095226146978176886,6302358068323213233519705433901137735618018856621636493176,1822468994867730253194719403897,279289906697023172663287675,17039076246625870066642097822867324,3109856503562993133414639050623,30992789678531565876401078630064000,83086648750900355681845256570205642626,10973262587139491819096032550400008889999761283,18824057038719933631408865756585860,422943085757691955098140755471468818376189359159557243858675212165,18256298122621367925345027650789255,51628794648155756192937293215289354971250866364036038572547977,2436534410725430152168987205516,379621450331966111025307536,159522938236945068141191004466941042597,33502710378242754944934,3109858921119466405711731138475,276871021986040802896420782,422943085757757807438960223679243070994539433643656457706270007216,6302343096698700707139682770390760625795723792416958226359,11330118039870736900258375333520554983353327554,257528208872237526721667062,126291913823769722112944677404126486523,93911516579318920530201612191526495345449845891068,24502240263407897550874485151178749,37930559319124327243775]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 999942593888125912665589557236897885017753268489477736388049095685117516421365985271833987477494541949117299640202771635580908281353995587696939982880169156400260321154353273653961996170194901513887161840450905974080900445078754473929736713744938520988919571716433780843157952533430478567750993310976004720694968250014469783874161884545667836526992551844454389762690188156200888781141551509438451435848686717802993918595246347987132719975831161703664668112984036278183863396635293295151728627265699213945070363488268586041666717929695530970485472170718698896918305807264901387226002162205233878004311080102254057800621711639194431809722541010425334498922770475512972639225693876941331150283555164659550116652174806054929559072705204214096557780686190443780710765555112451037089317477732047823029527558894502508994755673465703354643905374918745855660014890200560213118431079249534483050658402515338908117611266659229583554799186615896777039099499496371671925995562871256870901296166934789584512343850527928981140414338643071564950873408353846888318769206967054016347713071109154625278179515587666533950881605884266040057207159672752163587583120354067891918478709712258859299596330737451618504879463444175105068478883908941268330636205345751751085452241962064344942669019674417281126080724724993640567393219457536308980017969784352113378020496875010899850567538124631292220158330656894307694999921497335820887985817761849820671810059033522784378848547399577666015124823634894771336792062375407715629823995672147605916302194490397027874463715228647913848901086276996151194724912151285076407452296706996717434418686031988094903600087732347003368053565815185089574817325849281253021000532317843933542937510356768499606981580773112301846859123201195953849795381075789631194805325584072056046426073353551163815872608503465234543789391284925623726609057377492448740747167977428374862354137144909065569132033519432038816293436014442475953338479072634523614130707796814410176241072739225089286900736521713472737459109038516787076738492105126768412878351468845550249825755676467916964332974520582977763388191361532002809386234986953524759057651260132298522375340179566752106653938082036962738820233392053360180329996165093994529507492736564212954882388066374123873716536065699179266305526478245232812540328709901337161471070487586170704172048179172068700773245957053248543907246121338954671333894019420588347330740013414325097907656232591384578271471695301407183826172923620277405536958714730308212014143792722406743244022274649074248512656943286429773720380046101595750334050545208032081832805520662042527939892288768611057736534178242236471158866158736091093372810353301441585782062248939030872112145022612578130365522799664908646581789277596601495894970633388445418676375322604031126687150358172853982364843120175911060965778417253019021699389645057147316404500156801673821363404636679744652591393037548047454626854428218622667885549491149169607302743846031543644488493325939846454843269806976260796675022083838634352683752076436145371042486249602694258465041579752204927355656905879320432576707311017064039818572483607111265405297933642962360881990856252328035828062802852324073138)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3109852876785516261938224767162,34535439787401395216616,34535655960183509000425,30107680711777067639018,304677644146914154834731243,9539021569493110035019335308501399168373298520951015743726,10029420142570194469694006357189498107131295040049768440047,35273525729731376750834,34978377824552023924982,34978161645170424455415,1263279692931679371525645197321452721185017,15253956775020424180203468629647610,10973262587139491819096032550291913697477959931,304684285785520993182589180,3109777922941762106782305296674,6302382007718293005106953285696478917221459071085160178019,422939871072418847660429916674010329941763273821266749384994988388,3464723423825255200034241877415273353146384842323807816523873757241701,10004900213916340247960272804755147567906386439921512751462,10004900213916340247960272804755152404200032766390955155815,9637101284108526921954269518239078200131535377066890633577,1904751845761871142784128888787488921031845214901513172629128952013044291599933803,380875801521398275500937623395444033534435016251972787815426717648878849040748,422939871072418847660429916676670084185846168355214121578234388846,422939871072418847660429987459390655754717299553030249893678293359,45059183765722087085558027321939132167485360760897328886055816132492403056,81960142552402659311290554817284434680197591421268126699102577,422939871072418847660429916679993478812704359645030878249668059506,3149777340908047618932115183014705183214152454812314152351581429885436151431700852,252573928623278292400632431446867747190,287758586387105632583098743,3464723423825255200034241877415277342209892995415369402531271093920120,83086567492464192736482694372107755897,162184639830034396645680959728705970555,301049538270257990450389373,673062992346603791120247194239769020800014553227925186998506168703,2436488466673677744489529844096,2638514562303063105651225781547387368216410722581977531440120213167904451147211145,3464723423825255200034241877415264047171200576836221804785547048264075,297422908529495077502525837,2139382857244862179753859850638,297431321127621364546642320,769324972166845244374947360596151465391675944971182481,769324972166845244374947360596151465139474365838434706,769324972166845244374947360596152351015535468124479891,769324972166845244374947360596151465319618350933254548,769324972166845244374947360596151465463733539009110421,769328991564038531123750870977805001630395050992509336,33797732176031713468825,31436548934596890370458,301058836402119036642304411,18337199978859968013561975852245404,291380788206617160766235037,422943085904910304070926705059898420976441982059601016644395508132,422944090093969616601063035545675409823545228986639261514887078315,6302322144612387684415934430515016364419132188078992957871,51628990834535444155745086919405783640572358278156581709554137,6302379023333823066694215014792611898297737019501523149277,6302367041942641822922987475731789928095657312181300765151,28383337876456125440237185911848244010674945097288053444423810480118079969,95651886660055429418951181483061850281220382153258149021573974348735551700606207687690546592976613773144348312975619944873944734020901544447]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 4878628405532182372270594430875620563855083028747506347584377437459763573416033157877617024694748069825502759983547476226885727516252976576895563683058804037822713907847984147758989124868170079213235409550741744384556520910578013144347098689128234858055738607563924720893346381340851868767998560308823263663970206203743348546152124430771734167930534030804507162990719239629790727938746676548449036036676671290091976178525531152648736364033308074857466663607131567235334875954165105647552956445177816997188251079380939644331811154664820216007891798496961314478576937224611972817252189068700626180099788407705241576815742084906280869849327919672386074670073042211343725064643146288564975058021610298778827161469916927204040492776149314806497024444164433595697931210594133505683581050733977887956779534692183210298203910751355759303430484108291961030108340613610232792959524242491211257241137875485720536495682429027119638847411883451344455275830932399413904375515078821701928740224225502560651859760687860805716834573351184915041229097529370919349535096940326537551623451372006315604952104245517423964106480352473337705464103197001747514083672995741169022672774672094739898535596354462010499121078792280486856328949115466693405031185069004105960582857672620219595717262161800762229393967142862675737588305249647621369571704273012264673281089809905123459018011531217868765254716093579492106125267974233013319607551689162732901657348449214476442750131717431062806721501968356304668776761529771136507718492013593604407962807955854381826195001976542755032371264197482991925524080549798908364708121583613409005535291191104809765121403602278610042086101555978799857322112936972052068440420457095790540755075223021094442583419225880330960063494471659959793479008774826166441259787813503989618447157866121937599908190454391103949313151064509230981325010488090298546946203420806620641523980512280431573367820152798615977389423456532883079429111965701519091906164305723183091664578648901132093787511441990741772152832837744399338193579863445161054376278149444073613570031395299690245007301010954071469238676955117940648549671105792510674808801140730460878708574107112488840198750433716421437443167593176602137970545622320178531198902433773631858263181679363124597525146965953284347990797691394848722218615215962576012144071471157887936801794539880272495998883716268304145318607483366758447754100904618224660833354232560533939587153133639665367431527972442304083696243272474189569931137224403796311886072662898737549879041989817862959681441829726124045443078476370458852418606707144257862113976599684269934634604965710487428132035314300615975601026711726243050548485509427568850387235263225561673663260102689614957486471439431357710744110948437624735262888321018164720262338596128495679747044328657107979135361170514342777827345951988796833304180632368162356353423292768029674551818724507890231199581254916704579335027674551786653608831766759865418976730643681806659233543881328312885187891208517414331434030015696372351713733521578093432777027598052958215993096017743325798122467683721213903602775086866825834531421561579656331618253620779184698703020943699769712476144)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [422944693161740586018436196151469865169638094589590144527944131100,301058541290275639657800338,769323143817780596983817611832903944588266964849533588,2545505776506883874185662702229,422944692867474491715190311342528277405147240655361717420504294050,15254214270175963456093280316826277,51628524928943487201251637722710955252847229148841240371307176,422939871072418847660429916674010329941763273821266727392346514090,3783299521305122719464814518956,769323143817780604959753543542203692971145790953366195,769324972166845244374947360596151464761051047638868662,304684728399037254392521399,2297839181978405099142073557688,769323143817780604959753573252764193098414619503108793,93912497991788045916078753355918165244711712072379,769323144754460908612310318991846896877710958054875836,2297839182273552999923379872445,3050435381382128947448821457600,769326433668504356007804495912477582826560457297633985,6302295194155481734179298012281362079036318618679604683458,51628868207941717978637172978290482703794614796153485249487558,51628868207941717978642618826362888012180951696899008250520266,6302310171990930122627967776293888975705320024558525489870,84416119937478124540857959035077731025,310731275904538832265814741,769330087422456115165906741891659537765614999877984982,93912765600725110641386759348957120450309230174936,6302379021506544426925324501806243579041716249898897384153,3109815400085126236027799708378,422943688457637043884794640841662101852418187037712966176342287068,769323143817780596983411914082115973452037815955891161,6302343096698700707144335960871359871108543390210118296538,51628794648155756192953627433515488580476845992999486475215836,3464749758527012496163968935055914988621379246349918474259010315101150,51628402230520975615561813635581285145135762937750113194615779,3464723423825279761874746415623083352767789689288264534473257847628775,6302343099623399067136237893597912029727224541639219618792,2075226752785753327049693656097930038092878264656146616505256320475105057546314734,3464757986050338588518339068784441482062244488083657673840801399186415,272037975092747905303880690,1938474340558704874062212580968800921461748,1938474340558704874062212580944608443409398,3464762926380856281010258815157996308542706022892504920350324348429311]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 714289521267147612430376978345962384187911134067675281261302988462493670106817092447027813984681087170583376926362142472919363385051472630677671150192638202971053041318052671771038096325353315139015875004605270703922362727108797066387199153318953217722047038972893574878624227308022213210762857821248957565019553341876096548813264039250422793438507154428664471984671370001462834746764220501144449969050713422156862474428438353828863518384068028545408201294142152249664861943723625524856435406576187251085666571986510210610216661039200816137984096899586896802978218211999671084373792192204039893257984873243308191532799872342125683959557415839167545957010509967518556782975537015630476646867548260834779063245010823726463605212782127856344997157392808483505686814987747915425832591166532659051814079785924453728719012457764922445139520486222446735469387565595753478118163598976978191801477908840299189172032975620326138522826293370840662401228552498716762438595580554361280776336802435064519849226759455116038633094666833321296488592488645801608556810949945532918119212000217045329894648289000217476212593725509663035968541224332707389615135532736625764617352302780060513399622620206449072505797032465009323070242672056585186285476291558524580574343882075469757764804608666693461311261525570593142938799084846544644087521083362951741924002369305917797422566027260085247834333678889660100003928440639836385316317998519266480895539299036095470394665831084836493239258310412794503466100636290706447534060523653937729128773692516827661899997640173842596218174256815202424756537314941837931252624449583845069144242969981904628983510464300619780355292596156334031102724456317127400513188127179784227082289105028817778733183457991805568217148622340445397236889720248261646100314723703800079953511923895675138284825164940948990497414908225821002917146792737338784852703076962374306224014605698352051456485915973220766383625641770199869026687993583332345301569841516443866673009085348428516149308239181389852009911702625518039384846004395180060931669268577748362588959112906236030807565716252527348945199108758995353372748207036406408712129398235574492460381237141130082185420071134151076843937321922923550014327249747136638637633758402003704964384378448609270213566286493995882602321280992077991488010208117012322944340944455330183640234168523420327320126050411086295870759141269438134862629755297653879823918119342708318841605175793928648476196927535898308816888288259601055726343120603161573121656566787615367320442347750176379262632369368408744057701068391189713865194821748143402443640834752145427277864205590077123691027251454243472059150181490562476901663624303197911138968259413506495749119555331445439688138119034270889149112474906781406100245022259549919838807069304807643871916448652945402384208994814109179044623192208368306296954998457491836674929197300927755280534977332394957554323764169162088806057571512000286961297149951320)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [769324606791316120956731110477660433156942457113682971,307104349664727064778843165,3909590726132737060,24503517949301797123170526361592872,6302352076164760495439108029576474939427440953484756919337,769328991653219726535636446657993591159286298716677163,93911918172426841013832815043908566361445500199985,297423793991242603572077618,769324972166861586568541538244350880616953664335258676,2693845784153945568554172949558,85080734004695224972547160525899834425,9546239215172788418416292318880730469934714264704066842473183780190532623053386185176480771155009,7009572407734861036877140930099804178978202950708612639860271113879205593069056276884976944356153176875279430,23204334446100956482164211436692552,93911516579318921341616882105646684806481674773578,769323143817780596983817611841368934082763393571497132,301058541308287835116971181,422940876217955930793391114544242030286902672097840039322000303313,11463889865887444927376247883637570926040851858,2228553225847373309856448685459,11463960644619764482576648265555916733828834709,93911873592717173891518163465873803554476214461847,769333741176549439099969883507866976825842690616993177,217629966953473944232961435,3763492480381408793662777599389,310727142518753657482913182,2387028893689268060276178298273,10385851615280202795499763614623139,302259497323739918826579364,3464762923568714703557026100573950877142165564891245335969573478081958,422939871268605222963531196579731775006337142305627582626037769641,51628524928949333207768293561409388598589122686758552736114097,51628402230519879400081826027091865550723026555953939242821042,2287990063768978781201242531251,769323143817780596983493093286496120309301482705855928,11463971533655505952607479093543354550411601337,276871021986051799087097274,2387028893541549979299991528891,6302343096698700707139683176038952698828735833645274899905,28383014287976490721316089960512409205451186914405838063813374245184939498,422939871072418850218593250372235052455276683839377794235521508863]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 55830294923022168171475413933913965357405953344765740237144469907813702835769907049331645622721475271286702449463191890306322271742840346456773848116244631295017295210087754443648027648316840287772106924586723775617213079921714570587851036537960637327912616531876229542784188560243035495566739470471642057827337136221344281220310722712848219193375582175811173174709800475747685681931208198584424478859515970590628961527127006961193428476958456777599140814167869721897642094039709854198568755657441989984681971340003215655944635501546114300489756348665565650841060518976317593293694177427330849453353379031708874835589261955560226493002620104762285641958690937243137717640328407752108730387324090662410225086770030692085764870186619142239971521991367483190915028014805685083746038236728606859878287616425200517066344026197257673140327061887717033995570398007284163418340083098360545672769646891728195392155233212901499691910562137212710111754707597423211332704492409810578013380513227898710959451787584870937662004682737922755619657189957283094253858155593564271189239067477328912522279108203393724862188912492111862263467125517087763537112614046458963567241857092672892014715720759070218439427623226447324469865946650892092300110257750417873011035258991167060778731671797644335490008028414579826384919197838862214161238357581365967547775230099510024617551369952610073223149416416995318115112748434849273498973847489134534050995235237488689148340525358811274674554907403911894899043896316278309155097614472948232677519125164882803294534895562693673908695749195568822089838075287619363919048319321299361739446436901292785514049299315005040477586422939936305745057195931900150805205060895286039981922349410243320103994755391623779933719818316175937865121188874247785214006141549774339209389001942161761005512780437869622606298272759618858390780783461891363552608258434874800000087822178860019298758002285860947770037129630017800735450639159811251588732798264580967358713734199424778206350710678481987751260591836612555095075698885834284411536336687222081175718946153637478927501584870265476576501711874084513840336035595577320795501392914191877555113889522100609042908892932720910335391276830737134241852544990374284073618632045592457966185584729542650265819709857310320075303027624689909973574353123046866616308444157660831948805153289188367781454653830739822162249208924593186965928351102586676947273830048459974030099922641743261418887946453135775081679132091156891836060923136873091566526050489194500060177689402421815430397936521379090131959998227807341556813980188987760327645603922551515074210018472419602929973808990671084773326574188169799288568067533937071723519687823906569244814581471471621771331630334780295115943274406711952817774893516873155634075777640174905535964549965759905534737488022085375276321482372377120172782545263969664999444461644075448595341113423425730398481538047606571581777617212662697222156436065793237526363783792)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [28383014287976691809271933768137683018554010801527355794314524368154404582,93911516671890347706889741427372528731923487663891,93911873570928468584611822477234598222360806172436,93912052020456833619443357413275959617001427838741,51628721121309120405861925497374992833973278432948837521041174,11463971533655505952607479093543354550411601687,93911873603606209632988194296701790992292797228824,769328260813198065667816652641465783585705667052447513,93911516579318921179417040909118203858390829246234,93911516671887689250898171595626721117802926974747,11463938866548281542514986609581041100663301916,93911516579318921179357605278351782798569457854237,769323143817780596983411924025542203967530490641262367,11463960644619764482576648265555916733828835104,6302307178834461668323388842660529000062225571003594188577,769325337720720423067857752705657477929072909163439906,51628917268765364451124587666033483284748151744596378282895140,422944090265725865950459929681953281182460323394341420517360412453,11463960644619764482576648265555916733828835110,51628402257461566091929726893931826654076188120133839504025385,51628500409011909986905205387327007824168477254422848200779562,93911873570931791654601284766916857740011507033899,51628917268765364495905753135004062644341972219256128419407660,6302316158300521429390918286100133952251127644894885324589,769323143817780596983898741479782950468648823870990126,6302295194155258650492763591017728632022168009705287591727,6302295194155258699500735668387514895689172593445482800945,769324606791316120956731110483711703947573266880931634,1328616569487384284585354351132468401579831,769326433668504359330874485374767265086078107998496568,769323143817780596983493093287709917060169878845269824,93911516579320915508129113134930315470915075581793,3109858921414632362676747085666,769333010425730773647537117065749814364364640353199971,6302295194155258715830301028697737493984131842132273276772,124962604430918696984994641409408935781,93912810202215507702514185664937641334811860936552,769323143817802384360951326543911652217108971486717804,150207221174784378946831425610218815202697396845651034781079586498293133061074684761122676,422944090093993565133204500148632097470925850636759433294803904373,15173064852527202651081277008619384,28337333719231024768890,1361292982525194778237791808919421026117499,11463808176186391666284377226093212087230932862,769323143817780596983411517884483593460557097672353663,422944491828480681348631899258127579962742715533410100576995518338,51628500409011909942227481104953311973357648554971349992613809,3464771154707013730677933605668263885175303883754928738922517419141043,51628966287656333172440417389907825025072027625039074839013306,28383405299359856481713632097634417747358929012487218865070419682152818687]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 3374367274574981821409559332720869290494168157831102700840840715174005362330095227160607634406417589068241223770444620823254679879687853859902179591253378204725535465544772143653896974274892862100815127391468010604403060332075173678295750495003209315422890716133757933410852335244645897239512577099748049549109547408338387608365162909425991675460120759555937677504465332381464151703226579410897273474954631141713058909610947232423921170122180333650695560155880936538360806143238266196237765856118425430014494220637820035505778747016856638544331252162415403127132676623954244785275025496703965071443414181389635670071608073632555725734766800912560389986649755680163631378493844102954542233587720917585331840398048589595269935874634458942284785759058208449562715648860205474313177295510787912499907135350348976963727946215012673083440663114122468704693320422831799333112285526334599510611581514348686143090821892397501431431520904428662318416945437214539444691850711001661617271015484562898470665192703037539949064983888289376215808338719056530620757434761090439588228282210953553868329673708691199951356176060777149671547809979670582724298966866645299775664014972309250706424171827323791975936056979213141036931570059030910314404999725787829995922595123984956623206307874024904809641822095697987599015230231741860032743718148651641797500826150020128245034007996710012822626529249613930940725005716463372567649373131061756484442716593893823711307171925811020150225185540712782504318791393439647351489919343490948654833100198190355944156824635711153953763043197750611955743130768442465793132690169960722005726238183360354785000733325922611798080515511707984298649818065308896400235201513849333582954500758941585958465374891521124403721498608705824872417815778373982982250707844368483999978235208793577886410271808835888738799422388287741822853884459140264007602862662403030823273435520193688843845455715825889704671193218911619195127842258458651917331564363375894608125299480865148508825795166992029616786448863768603242305008464832973246238324161464239776131186193591574933399085938287005287970152518325645484439220419763301960171896695645198880548135830072786895653934591794897045444331292198962339189183747042741559839182261386439598305433319547603777481247683432974192306568878501547913166830612217361909058630317168362257674805966002855581100899470576257136609781582957634890136802045325477741922281812422150664053074211875709458331559459778134610349703210893223415664847478312137395055856791022595349666650668299447226344621240895395014018567390247025786865769440040145932042842705659093513483663357442479554496410798054695870064320133947178258721336403236521359171253290731703774535977737298786386052281674831766357067770577917458912170145818681520506591267338640621824638534094427855416039664697680959742491165891469964041215830937378516990179361421304386188052117445781798479430578802818468711631318241494715803935169894975121682034944005739957002533770189965396391843554040064385382106834030709732422435531192535594)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [769323144888265376479288065259573359201354736848873494,163514841351775775617445062872111360025,769333375801140107039016708612701403594795105165518884,93911516579318920530201610982600801857999859886125,37548964849964492258881028383415691194273847520033842701249795394437916728,93911516579318920935968690034236589806023089596474,6302295202193919145452875965806870454781398781595223337019,93911516579318920530201640001396129830508476770364,6302295205482297829447407531765161328393035575821071558719,6302295203290045373451053154459634079318611046337172744256,93911516579318920530201650882023654267350401951812,33797822252425529305367,51628402254468411006290429269986788941201198045859754359925017,51628402230521706544819113764522570785500657377098565181253914,11463808176186391666284377226093212087230933278,33797732151842458151201,6302307178834863125293770622792192486947774964485460338984,6302310171989814922012564836959904019024564858091306494294,769323143817786050806852323860137141579693114195716453,259946060457370807347816831,769323143817780596983411666494107821228082056167434640,769323143817780596983411666494112544207076465367591313,769323143817780596983411666494107821264132843418954130,769323143817796939842593694819491000733508359909812629,82964478830064528233504281124267227110376940820166277511883158,63078620532359523573672500232762551876641485823384019247147415,628634369298931227982063026321356490868824104746435708297021761944,51628402230521706544813667917423839985169370479572596609526215,6302295194155437132688901356802118161140874433936368085463,11463808176186391666284375159211199101815499246,4071374889423769789884703850049040572531302351776210288717409001449967,93911516579318921422746520517300896647564013873648,6991159462655134966249741585277572673347506352446409706253855854223322520231221695303371316080080883255749119]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 10640544656373351299009128324185047562783375815792020427933364922131442430716693386979577695861548981172338057877865211413208930963928444271469672364524470092152485733257355255110507337549315080527957178754819798917922167719917744264581500161773702495932450915333426021879549718389392709602177421033985012546129066116097538311822696492901814965707119447107639103375366130141090216666772101765003502010575112222959615779956890936967452555054707067006922911128317251415822737134103132279896490142460622806831595147051939210059418412677476505973119945831009633809609571380881970134844271287271646227443294419378454637502972966667524731452904085410087434045481355798132432150956320235937073914179243570334742995908742693816961588900033896905296196031365682325070964050036542855111082138089043731903317948876296429136196730126133356211657238443463038086260954909890918598265171883778308174197524557493849246436336807521746090380619900228523019622850782045978382902772197886260433824991505876729027731753463866048807099380273993117542530792946902446447929774623245647542950669485786154238736198343666380179591219907284099434148584389154617390775495938189617726815719208797208188459431162380935372916287571231901769982440632956108424689303272855959700521245060849131380899848282194205634367088047128253252702621507053355713172832400968960318971792490875020121595807125398154418023026373387160068104445566104328142626606395061001276621018519435406827751035228442126064457006091727542572765819612216397355256293295233677044995658908722199485639095630580405755521528987615052534770456314786709246691404283424398218108875177573895060178663231346907520042457602090104418476223893303396466799593976906916845006144408497986839689176255710554364487119007836313030290644722464532763627791729443011338203520810908557524976451931132855855424492557996548272016815085472502831635191608065863630669925294687336117835501404755500774456108547123573249663203873978998276427354556142056958470753232246288178372116478265090385461483245427554748231660570336485456191657179768821855706810533034770201852911502560596387935855917968545240513855821149007685486670785471398930998712099777860892102001436205377283615660962083755460091585723641644539334948315884919836462957430022076247270145918223703537198235148476681352769390063053569521194408685864365186451221588337738671009386847893882722496666652488544355804570037154965922857784655498927625155368620156642650607633396411564767381999950670574989728433913453932462378680440494189490384936667173177080874333087194164954450304921194010801816098696463644245202171255538973029054355345986443942594587917580992368208945473632330540428579906764811341900788902692462124744432167588196707312717339354955044698884236982455937662695179086400838005768259147564431241489554481025281669649628056854011250901079697457902902773950156513649074045976979694459560970534111851790257347569725587373098127780445894858804840356110770362523878679263123044269619673043202923577527203888529116712801947157286073094863432297817457056100626438825840398665507543636092714378520063418060)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1399390646507127888950729389534552920435644]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 445 s13 10752 (Replay.Compact.unpack 445 10752 88932855008154649867729166218753715060308033955031117478591146678805355154092346683329916911665817228515509226744402984763408280638336617474996806888890984645082121358765577412623501990229738037898021662221307439524641481970219766597015007413601806413903335769682453372306882270753867450245575309360120110990252087899045801668758796329425278060524669584725659189796882901574461124350887952534115755111996827651459479986065543028906990357555071157703678098781824521535577693057343980122481360948382947575595453762785794719763597682032903605809551873031129434210272145953846677989221019660814983970229664026467306234198182799780157858082569252862199754510079914738416366311311331632055620153970407089891564265725128120600919321949850134383373142811127942721020754271363525346659954049487216569959966323504728152412219991749134479120608345803984468413081243011707348845793855579747346853009798594722847911088635934937616741589852935293926417054411608409677106554607122728935974644024734283897368351339890451302328379619622449581829197638070789778040665798083073723118718134892027945458477090189489191928412676761353688402201380813995573900454196010769388979670408120558377257968531228374033459951636464032529714884013095809385949060850665368156690587600095471393646221183430551799206663116921400097201731784184376479928293089720984735771327552312088269989764718175277384510612787402869450137581699897311793594938300947289143536176298070477841276667660977013369870887437727090230533202498100568197175608099917718413098709548466603356690967935022826853809433696090953527700961713415712287260463326248985946110871061999214229436821588215009065414834905858491680318978459881243903193249943416888400077377613514331432148228422180155386385349451320910100639678408517732272136588848075791729407469499606161306022744609977708360575992600462434318794237895769298857874881512034543984948702144987619075026922486274739292648226225653751267322165977907203673336055801016129566479641300697961192547107046829030982542841366933372768836386836102853019077797788837387346155050268474199503263654733768674939845424416123647579231911311503113102196886801138177088494726084546558139105148061047591158971838330521664165562324070869536224904747752987326812738848695159851218874830550985066257797246438877602284543779055404806588738916839253221047347946405589157665368243573190164459300363222050180072131633022558667009121559803448550718186675278933757387710280987605522133996299238790933)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284187732612054894979773370549055339239303221832458737725472768 := by
  have h := step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))) 11196
  rw [show get s14 11196 = 231584178528552284187732612054894979773370549055339239303221832458737725472768 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have bit9 : assign z 28 = true := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (231584178528552284187732612054894979773370549055339239303221832458737725472768 : Nat).testBit i → i=40 ∨ i=45 ∨ i=57 ∨ i=112 ∨ i=157 ∨ i=169 ∨ i=183 ∨ i=192 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284187732612054894979773370549055339239303221832458737725472768 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284187732612054894979773370549055339239303221832458737725472768 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284187732612054894979773370549055339239303221832458737725472768 : Nat).testBit i.val → i.val=40 ∨ i.val=45 ∨ i.val=57 ∨ i.val=112 ∨ i.val=157 ∨ i.val=169 ∨ i.val=183 ∨ i.val=192 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
