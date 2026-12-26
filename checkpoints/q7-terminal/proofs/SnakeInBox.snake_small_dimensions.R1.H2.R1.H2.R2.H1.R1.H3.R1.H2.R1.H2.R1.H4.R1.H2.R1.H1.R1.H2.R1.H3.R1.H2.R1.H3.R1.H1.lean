import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 9866109059))))) (.fork (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331)))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))))) (.fork (.fork (.fork (.fork (leaf 11545744547843) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37935634227203) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))) (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 7231862348606289805445) (leaf 39033266823171)))) (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 109410601984131) (leaf 109411004637315)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 22541666164741))) (.fork (.fork (leaf 22541666230281) (leaf 40134926082057)) (.fork (leaf 79791760533807327459983364) (.fork (leaf 84122371432581) (leaf 92919001325701))))) (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932)))) (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (.fork (leaf 41234571812867) (leaf 111609893707907)))))) (.fork (.fork (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 24740957921293)))) (.fork (.fork (leaf 42333143965709) (leaf 24740957888517)) (.fork (leaf 42333143932933) (.fork (leaf 42334217805837) (leaf 81000834017446539126980612))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 7526974222789667537028)))) (.fork (.fork (leaf 7527046286980775231620) (leaf 1171471)) (.fork (leaf 25840603766799) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150))) (.fork (.fork (leaf 7600842271574514024582) (leaf 1187857)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))) (.fork (.fork (.fork (leaf 79724190736521) (leaf 114910844559497)) (.fork (leaf 6493974569610265067656) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (.fork (leaf 1204243) (leaf 12645793161219)))))) (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 82814444134824463330082835) (.fork (leaf 83023128322179) (leaf 85222151577731)))) (.fork (.fork (leaf 116008477155459) (leaf 85222285795459)) (.fork (leaf 116008611373187) (.fork (leaf 98416693764227) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 15944596496403) (.fork (leaf 46730922074131) (leaf 46731190509587)))) (.fork (.fork (leaf 15944596496389) (leaf 46731190542357)) (.fork (leaf 46730922074117) (.fork (leaf 46731190509573) (leaf 83418980840614172431630340)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 7822122132367603810436) (.fork (leaf 1237015) (leaf 17044108140563))))) (.fork (.fork (.fork (leaf 30238247673875) (leaf 30238650343447)) (.fork (leaf 47832447000599) (.fork (leaf 30238650327059) (leaf 47832446984211)))) (.fork (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)) (.fork (leaf 87421443301523) (.fork (leaf 118208171548823) (leaf 118208171532435)))))) (.fork (.fork (.fork (.fork (leaf 6715326495144419672198) (leaf 7896026202252887867526)) (.fork (leaf 7896026205551489900678) (.fork (leaf 7896026205551422750854) (leaf 1253401)))) (.fork (.fork (leaf 13745439023113) (leaf 31337759301653)) (.fork (leaf 48929945346057) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 84122774184073) (.fork (leaf 119307280507017) (leaf 119309428007049)))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 17044376608787) (leaf 32437673631771))) (.fork (.fork (leaf 50029859676187) (leaf 32437539397651)) (.fork (leaf 50029725442067) (.fork (leaf 50031738724379) (leaf 32437673615379))))) (.fork (.fork (.fork (leaf 50029859659795) (leaf 85232590957989897410068490)) (.fork (leaf 102815008776339) (.fork (leaf 120407194820755) (leaf 120409073901723)))) (.fork (.fork (leaf 120409073868947) (leaf 8043492070650799079562)) (.fork (leaf 8043618171440365453450) (.fork (leaf 18143888236565) (leaf 18143888236557)))))) (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 51131384569869) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280084) (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668))))) (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 1302559)) (.fork (leaf 52229017165851) (.fork (leaf 52229017165847) (leaf 52228882915351)))) (.fork (.fork (leaf 52228882882575) (leaf 86440483642843358226989070)) (.fork (leaf 86441664234464075638292494) (.fork (leaf 86441664369572614550798358) (leaf 88521357615247)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122606352326811) (leaf 105014166282391)) (.fork (leaf 87421577519247) (leaf 122606218076311))) (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 105014031999119) (.fork (leaf 122608365592727) (leaf 7010483411371519295630))))) (.fork (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)))) (.fork (.fork (leaf 1318945) (leaf 18144022470681)) (.fork (leaf 18144022470673) (.fork (leaf 53328528793629) (leaf 18144022437905)))))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 18143888220177) (.fork (leaf 53328528777241) (leaf 53328528777233)))) (.fork (.fork (leaf 53328528744465) (leaf 88521357598865)) (.fork (leaf 123705863954585) (.fork (leaf 123705863954577) (leaf 123705863905425))))) (.fork (.fork (.fork (leaf 8265006124671624773784) (leaf 8265006124671624773776)) (.fork (leaf 8265006124671490523280) (.fork (leaf 1335331) (leaf 21442960056323)))) (.fork (.fork (leaf 23641983311875) (leaf 23642117529603)) (.fork (leaf 28040432476163) (.fork (leaf 87650737709102135901454371) (leaf 91820295217283)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94019318472835) (leaf 124805644050563)) (.fork (leaf 94019452690563) (leaf 98417499201667))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 24741763391523))))) (.fork (.fork (.fork (leaf 55528088969251) (leaf 55528357404707)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 55528088969221)))) (.fork (.fork (leaf 88255274414894044026257412) (leaf 95119098552483)) (.fork (leaf 99517145063587) (.fork (leaf 125905424130211) (leaf 99517413499043)))))) (.fork (.fork (.fork (.fork (leaf 125906229436579) (leaf 99517413531813)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549))))) (.fork (.fork (.fork (leaf 8412490009117514285188) (leaf 1368103)) (.fork (leaf 30239321546787) (.fork (leaf 30239724216359) (leaf 56628540153895)))) (.fork (.fork (leaf 30239724199971) (leaf 56628540203047)) (.fork (leaf 96218610196643) (.fork (leaf 127005338427555) (leaf 6715398561535624495238)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8486322021408760414342) (leaf 8486322024707362447494)) (.fork (leaf 8486322024707295297670) (.fork (leaf 1384489) (leaf 26940786663461)))) (.fork (.fork (leaf 31338833174565) (leaf 57727112241189)) (.fork (leaf 31339370061863) (.fork (leaf 57727649128487) (leaf 31338833174537))))) (.fork (.fork (.fork (leaf 57728185999399) (leaf 57727112241161)) (.fork (leaf 57728185999397) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128104984289447)))))) (.fork (.fork (.fork (.fork (leaf 128105521225897) (leaf 128104984289417)) (.fork (leaf 6789194545579406164104) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)))) (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (.fork (leaf 25841543503907) (leaf 32438747504683))))) (.fork (.fork (.fork (leaf 58827026571307) (leaf 32438613270563)) (.fork (leaf 58826892337187) (.fork (leaf 58827831877675) (leaf 32438747488291)))) (.fork (.fork (leaf 58827831894059) (leaf 90068884478223274941366282)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 96218878664867)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 102815948431523) (leaf 129205167038635))) (.fork (.fork (leaf 102816082649251) (leaf 129205167055019)) (.fork (leaf 129205167022243) (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266))))) (.fork (.fork (.fork (leaf 8633913991695749628042) (leaf 1417261)) (.fork (leaf 59926672416811) (.fork (leaf 24741897609229) (leaf 59926403964965)))) (.fork (.fork (leaf 59926403915789) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))))) (.fork (.fork (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 97318390292645) (.fork (leaf 103915728511147) (leaf 130304007577771)))) (.fork (.fork (leaf 103915460059301) (leaf 95119232770189)) (.fork (leaf 130303739125925) (.fork (leaf 103915460059277) (leaf 130304812884139))))) (.fork (.fork (.fork (leaf 103915728511141) (leaf 130304007577765)) (.fork (leaf 130304812916909) (.fork (leaf 103915460010125) (leaf 130304812884133)))) (.fork (.fork (leaf 130303739076749) (leaf 130304812884109)) (.fork (leaf 6936768500368374268044) (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (leaf 1433647))) (.fork (.fork (leaf 61026184060971) (leaf 25841409253391)) (.fork (leaf 61026049810471) (.fork (leaf 61026049810447) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131403519221931) (leaf 105015240155303)))) (.fork (.fork (leaf 131403519221927) (leaf 131404458762415)) (.fork (leaf 96218744414351) (.fork (leaf 131403384971407) (leaf 7010555477762724118670)))))) (.fork (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)))) (.fork (.fork (leaf 1450033) (leaf 26941189365801)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 26941189333009))))) (.fork (.fork (.fork (leaf 62125695688745) (leaf 62125695688721)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 62125695672337)))) (.fork (.fork (leaf 62125695639569) (leaf 97318524526761)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 97318524493969)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132503030849705) (leaf 132503030849681)) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (.fork (leaf 132503030833297) (leaf 132503030800529)) (.fork (leaf 8855301943827497320616) (.fork (leaf 8855301943827497287824) (leaf 8855301943827363070096))))) (.fork (.fork (.fork (leaf 63225878470707) (leaf 63225610002467)) (.fork (leaf 63225610002451) (.fork (leaf 63225878437923) (leaf 63225878437907)))) (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (.fork (leaf 133603213598883) (leaf 133603213598867)))))) (.fork (.fork (.fork (.fork (leaf 1482805) (leaf 103916265447603)) (.fork (leaf 101716973740197) (.fork (leaf 101716973740181) (leaf 103915996995733)))) (.fork (.fork (leaf 99517816152213) (leaf 103916265447589)) (.fork (leaf 103916265447573) (.fork (leaf 101716973625493) (leaf 103915996881045))))) (.fork (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)))) (.fork (.fork (leaf 34638307581975) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 1515577) (.fork (leaf 31339772715033) (leaf 66524279136297)))) (.fork (.fork (leaf 66524279136281) (leaf 66524279021593)) (.fork (leaf 101716973658265) (.fork (leaf 136901614280873) (leaf 136901614280857))))) (.fork (.fork (.fork (leaf 9150449853405433495704) (leaf 1531963)) (.fork (leaf 94902964506261946789871642) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)))) (.fork (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)) (.fork (leaf 94905178124557991190806554) (.fork (leaf 103916399583387) (leaf 138001394393259)))))) (.fork (.fork (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)))) (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 33539064438813) (.fork (leaf 68723570860077) (leaf 68723570860061))))) (.fork (.fork (.fork (leaf 68723570745373) (leaf 103916399665325)) (.fork (leaf 9298023808194401632412) (.fork (leaf 1564735) (leaf 34638576148527)))) (.fork (.fork (leaf 34638576148511) (leaf 69823216705591)) (.fork (leaf 34638576082975) (.fork (leaf 69823216705583) (leaf 69823216705567)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 34638307647519) (leaf 69823216672815)) (.fork (leaf 69823216672799) (leaf 69823216607263))) (.fork (.fork (leaf 96114251527134608856825886) (leaf 96114251527134608588390430)) (.fork (leaf 105015911243935) (.fork (leaf 140200551866543) (leaf 140200551866527))))) (.fork (.fork (.fork (leaf 140200551768223) (leaf 9371810785588751548590)) (.fork (leaf 9371810785588483047582) (.fork (leaf 1613893) (leaf 46734412161093)))) (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 55530236715013) (leaf 55531042086981)))))) (.fork (.fork (.fork (.fork (leaf 55530505150469) (leaf 55531042021381)) (.fork (leaf 97926090784102505085681668) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941))))) (.fork (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 8412670172895966150788)))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 6912925767) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15503794375) (leaf 15503909063)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 1646665) (leaf 44535120453701)) (.fork (leaf 48933166964805) (.fork (leaf 57729259987013) (leaf 40136939708425))))) (.fork (.fork (.fork (leaf 48933703852103) (leaf 57729796874311)) (.fork (leaf 44535120453641) (.fork (leaf 57730333745223) (leaf 57729259986953)))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 114912455614661)) (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385)))))) (.fork (.fork (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 114912455614601) (.fork (leaf 128107668906183) (leaf 128106595147913)))) (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (.fork (leaf 7181279307) (leaf 817072465783336024931681452042))))) (.fork (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (.fork (leaf 15772377291) (leaf 14698504331)))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (.fork (leaf 44535388921925) (leaf 44535388921869)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 59928551710733) (leaf 100344827939109294114897932))) (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 130306155323595) (.fork (leaf 114912724082829) (leaf 121509793849541))))) (.fork (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (.fork (leaf 121509793849485) (leaf 130305886871693)))) (.fork (.fork (leaf 8707854109071898083468) (leaf 44535523139655)) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599)))))) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 62128917192781)) (.fork (leaf 53331750395921) (.fork (leaf 62127843418129) (leaf 62128917192777)))) (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 101553310987325458780586000) (leaf 101553901283135817486237712))))) (.fork (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (.fork (leaf 132506252353737) (leaf 123709085524113)))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 8855446076609906966728) (.fork (leaf 1728595) (leaf 63227757764691)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 63228026216531) (.fork (leaf 63227757748243) (leaf 102157552558725185994768402)))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (.fork (leaf 133605361377491) (leaf 133605092909203))))) (.fork (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 1744981) (.fork (leaf 48933972369477) (leaf 48933972254741)))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)))))) (.fork (.fork (.fork (.fork (leaf 119311307530437) (leaf 121510330785989)) (.fork (leaf 117112149942421) (.fork (leaf 121510599237829) (leaf 121510330671253)))) (.fork (.fork (leaf 9003002018649834406084) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))))) (.fork (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 48934106488855) (.fork (leaf 52232641372183) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 122609976631495)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 118211661586583) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 66526426882133))) (.fork (.fork (leaf 48934106603545) (leaf 66526963769431)) (.fork (leaf 53332287348761) (.fork (leaf 66526426882073) (leaf 53332287332425))))) (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))) (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)))))) (.fork (.fork (.fork (.fork (leaf 103972048137830297584074776) (leaf 123709622509781)) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136904298930391)))) (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337))))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 9150593986187843240136) (.fork (leaf 8265118743802991411352) (leaf 1794139)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52233044189259) (leaf 51133398212635)) (.fork (leaf 52232909840411) (leaf 104576584825608357357961242))) (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 138003542139083) (.fork (leaf 121510733373595) (leaf 122610245066955))))) (.fork (.fork (.fork (leaf 138003676356811) (leaf 122610245001371)) (.fork (leaf 120410684874907) (.fork (leaf 138003407790235) (leaf 9224371956933029675162)))) (.fork (.fork (leaf 1810525) (leaf 68725987057755)) (.fork (leaf 53332555816989) (.fork (leaf 68725718605909) (leaf 51133398294557)))))) (.fork (.fork (.fork (.fork (leaf 68725718605853) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301)))) (.fork (.fork (leaf 68725987057693) (leaf 68725718556701)) (.fork (leaf 68725718491165) (.fork (leaf 123709890978005) (leaf 123709890928845))))) (.fork (.fork (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492)) (.fork (leaf 9298167940976408625308) (.fork (leaf 1826911) (leaf 53332690034775)))) (.fork (.fork (leaf 69825498701915) (leaf 53332690034719)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701855)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982))) (.fork (.fork (leaf 123710025195679) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 140202699612375))))) (.fork (.fork (.fork (leaf 122610245099679) (leaf 140202699612319)) (.fork (leaf 140202699579551) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)))) (.fork (.fork (leaf 1843297) (leaf 53332690018385)) (.fork (leaf 53332287299617) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929469984315408416)) (.fork (leaf 141302345490641) (.fork (leaf 8302034753247350751392) (leaf 1859683)))) (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 63228697403427) (.fork (leaf 63229100089443) (leaf 63229100056611))))) (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (.fork (leaf 133606435250403) (leaf 133606166782115)))) (.fork (.fork (leaf 133606435217571) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (.fork (leaf 59930162520133) (leaf 107598678076773038304280644)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678058756990325784612) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 125909316706469))))) (.fork (.fork (.fork (leaf 130307766132933) (leaf 130307766132901)) (.fork (leaf 128108474179749) (.fork (leaf 130307497435301) (leaf 9003074085041039229124)))) (.fork (.fork (leaf 9003074085041039229092) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 1892455)))))) (.fork (.fork (.fork (.fork (leaf 61029942616135) (leaf 57731273252903)) (.fork (leaf 61029808365639) (.fork (leaf 61029808136231) (leaf 108203214782563847118798886)))) (.fork (.fork (leaf 128108608643271) (leaf 131407277777095)) (.fork (leaf 128108608413863) (.fork (leaf 131407143526599) (leaf 127008828350631))))) (.fork (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (.fork (leaf 1908841) (leaf 66527500755045)))) (.fork (.fork (leaf 57731273498665) (leaf 66528037642343)) (.fork (leaf 62129454243881) (.fork (leaf 66527500754985) (leaf 66528037642341)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129454227497) (leaf 66527500738633)) (.fork (leaf 66527500738601) (leaf 57731139051561))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 66527500509225) (leaf 132506789404901))))) (.fork (.fork (.fork (leaf 136904835916005) (leaf 128108608659625)) (.fork (leaf 136905372803303) (.fork (leaf 136904835915945) (leaf 136905372803301)))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (.fork (leaf 128108474212521) (leaf 136905372803273)))))) (.fork (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 8855486620552901755048) (leaf 9150666052579047833768)))) (.fork (.fork (leaf 1925227) (leaf 61030211084363)) (.fork (leaf 67627280851019) (.fork (leaf 59930564976683) (leaf 61030076801099))))) (.fork (.fork (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (.fork (leaf 130307900334283) (leaf 138004616011979)))) (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 138004750229707) (.fork (leaf 131407411765419) (leaf 129207851638955)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712165) (leaf 68727060930667))) (.fork (.fork (leaf 62129722712109) (leaf 68726792478821)) (.fork (leaf 68726792478765) (.fork (leaf 68727060930661) (leaf 62129722662989))))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 68726792429645)))) (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 132507057873125) (leaf 132507057873069)))))) (.fork (.fork (.fork (.fork (leaf 130307900350637) (leaf 132507057823949)) (.fork (leaf 132507057823917) (.fork (leaf 132507057627309) (leaf 130307497500845)))) (.fork (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)) (.fork (leaf 9298240007368015970476) (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292))))) (.fork (.fork (.fork (leaf 1957999) (leaf 62129856929895)) (.fork (leaf 69826572574827) (.fork (leaf 62129856929839) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897071) (leaf 69826572574767)) (.fork (leaf 69826438324327) (.fork (leaf 69826438324271) (leaf 69826438291503)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422)) (.fork (leaf 110621361574202983892762670) (leaf 140203907735787))) (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 140203773485287))))) (.fork (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 9372026984762366017742) (.fork (leaf 8855513644349823500462) (leaf 1974385)))) (.fork (.fork (leaf 62129856946281) (leaf 62129856946257)) (.fork (leaf 62129856946225) (.fork (leaf 62129856913457) (leaf 62129856716849)))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 141303419363565) (leaf 141303419363561)) (.fork (leaf 141303419363537) (.fork (leaf 141303419347177) (leaf 141303419347153))))) (.fork (.fork (.fork (leaf 141303419347121) (leaf 141303419314353)) (.fork (leaf 8892402629997261095088) (.fork (leaf 114) (leaf 242)))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (.fork (leaf 7852679251) (leaf 7852679219)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (.fork (leaf 7986896947) (leaf 8255332451)))) (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (.fork (leaf 7718330419) (leaf 7718199347))))) (.fork (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16846348531)) (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243)))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (.fork (leaf 16309313747) (leaf 16309313715)))))) (.fork (.fork (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 66528306159701)))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 64329148571733) (.fork (leaf 2023543) (leaf 69827109511283))))) (.fork (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 66528440377399) (.fork (leaf 69826975260775) (leaf 69826975260759)))) (.fork (.fork (leaf 69826975260727) (leaf 65428660215863)) (.fork (leaf 65428660084791) (.fork (leaf 140204444672243) (leaf 136905775538407)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905775538391) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 9372063017957162926262))) (.fork (.fork (leaf 2039929) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 141303956300009) (.fork (leaf 141303956299993) (leaf 141303956299961)))) (.fork (.fork (leaf 141303956185305) (leaf 141303956185273)) (.fork (leaf 141303956054201) (.fork (leaf 136904835801273) (leaf 9187586568371679461560)))))) (.fork (.fork (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (.fork (leaf 68727732068443) (leaf 68727732068411)))) (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 69827243696187) (.fork (leaf 67627683504187) (leaf 67627683373115))))) (.fork (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (.fork (leaf 138005018665147) (leaf 138005018534075)))) (.fork (.fork (leaf 9372081034554964132026) (leaf 70926889607277)) (.fork (leaf 68727732019261) (.fork (leaf 70926889492541) (leaf 114852675792889672658419804)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 2089087)) (.fork (leaf 69826438225983) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))))) (.fork (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 115457101795695841518534718) (leaf 141304358985967)))) (.fork (.fork (leaf 141304358953199) (leaf 141304358887647)) (.fork (leaf 141304358887615) (.fork (leaf 9408965512754617893054) (leaf 2105473)))))) (.fork (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (.fork (leaf 70927023808625) (leaf 70927023808609)))) (.fork (.fork (leaf 70927023743073) (leaf 70926889590897)) (.fork (leaf 70926889590881) (.fork (leaf 70926889525345) (leaf 141304358969585))))) (.fork (.fork (.fork (leaf 141304358969569) (leaf 141304358904033)) (.fork (leaf 141303956250849) (.fork (leaf 9482770506747171700928) (leaf 9482770506747171569856)))) (.fork (.fork (leaf 9482770506746634698944) (leaf 9482761497348356702400)) (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675))) (.fork (.fork (leaf 3285391) (leaf 3293443)) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479))))) (.fork (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (.fork (leaf 3547567) (leaf 3383707)))) (.fork (.fork (leaf 3211529) (leaf 3244301)) (.fork (leaf 3211535) (.fork (leaf 3244303) (leaf 3326223)))))) (.fork (.fork (.fork (.fork (leaf 3408145) (leaf 3440913)) (.fork (leaf 3457297) (.fork (leaf 3490065) (leaf 3522833)))) (.fork (.fork (leaf 3490067) (leaf 3522835)) (.fork (leaf 3277077) (.fork (leaf 3211543) (leaf 3227927))))) (.fork (.fork (.fork (leaf 3277079) (leaf 3326231)) (.fork (leaf 3375385) (.fork (leaf 3408153) (leaf 3424537)))) (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3195163) (.fork (leaf 3244315) (leaf 3277083)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3326235) (leaf 3391773)) (.fork (leaf 3440925) (.fork (leaf 3473693) (leaf 3490077)))) (.fork (.fork (leaf 3522845) (leaf 3440927)) (.fork (leaf 3490079) (.fork (leaf 3522847) (leaf 3359011))))) (.fork (.fork (.fork (leaf 3391779) (leaf 3424547)) (.fork (leaf 3178789) (.fork (leaf 3375401) (leaf 3408169)))) (.fork (.fork (leaf 3424553) (leaf 3457321)) (.fork (leaf 3506473) (.fork (leaf 3522857) (leaf 3195179)))))) (.fork (.fork (.fork (.fork (leaf 3244331) (leaf 3309867)) (.fork (leaf 3326251) (.fork (leaf 3375405) (leaf 3391789)))) (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3506477) (.fork (leaf 3522861) (leaf 3408175))))) (.fork (.fork (.fork (leaf 3440943) (leaf 3457327)) (.fork (leaf 3359031) (.fork (leaf 3408183) (leaf 3424567)))) (.fork (.fork (leaf 3473719) (leaf 3506487)) (.fork (leaf 3522871) (.fork (leaf 3359035) (leaf 3391803)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3440955) (leaf 3473723)) (.fork (leaf 3506491) (leaf 3522875))) (.fork (.fork (leaf 3244351) (leaf 3277119)) (.fork (leaf 3350935) (.fork (leaf 3547567) (leaf 3195205))))) (.fork (.fork (.fork (leaf 3227973) (leaf 3342661)) (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975)))) (.fork (.fork (leaf 3260743) (leaf 3293511)) (.fork (leaf 3342663) (.fork (leaf 3408201) (leaf 3195211)))))) (.fork (.fork (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3342667) (.fork (leaf 3457357) (leaf 3244369)))) (.fork (.fork (leaf 3293521) (leaf 3342673)) (.fork (leaf 3195219) (.fork (leaf 3391829) (leaf 3424597))))) (.fork (.fork (.fork (leaf 3473749) (leaf 3539285)) (.fork (leaf 3490135) (.fork (leaf 3178841) (leaf 3277145)))) (.fork (.fork (leaf 3359067) (leaf 3440987)) (.fork (leaf 3490139) (.fork (leaf 3211615) (leaf 3244383)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3277151) (leaf 3318163)) (.fork (leaf 3342687) (.fork (leaf 3375457) (leaf 3408225)))) (.fork (.fork (leaf 3440993) (leaf 3473761)) (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3375461))))) (.fork (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (.fork (leaf 3539301) (leaf 3424615)))) (.fork (.fork (leaf 3457383) (leaf 3457387)) (.fork (leaf 3539307) (.fork (leaf 3211631) (leaf 3244399)))))) (.fork (.fork (.fork (.fork (leaf 3260783) (leaf 3285391)) (.fork (leaf 3309935) (.fork (leaf 3342703) (leaf 3375473)))) (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3506545))))) (.fork (.fork (.fork (leaf 3539313) (leaf 3359091)) (.fork (leaf 3391859) (.fork (leaf 3424627) (leaf 3252619)))) (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3473789))))) (.fork (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255)))) (.fork (.fork (leaf 3441023) (leaf 3473791)) (.fork (leaf 3506559) (.fork (leaf 3539327) (leaf 67)))))) (.fork (.fork (.fork (.fork (leaf 195) (leaf 11678048302)) (.fork (leaf 12885426183) (.fork (leaf 12886007872) (leaf 16912539772)))) (.fork (.fork (leaf 11678081070) (leaf 12885426187)) (.fork (leaf 12886040640) (.fork (leaf 100065222246416) (leaf 105562780467216))))) (.fork (.fork (.fork (leaf 123154966773776) (leaf 100065759117336)) (.fork (leaf 105563317338136) (.fork (leaf 116558433779736) (leaf 123155503644696)))) (.fork (.fork (leaf 105563719991326) (leaf 123155906297886)) (.fork (leaf 95669054717996) (.fork (leaf 100067101294636) (leaf 105564659515436)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125355869110316) (leaf 131952938975276)) (.fork (leaf 138550008840236) (.fork (leaf 139649520484396) (leaf 100067235512366)))) (.fork (.fork (leaf 102266258800686) (leaf 105564793733166)) (.fork (leaf 123156980039726) (.fork (leaf 139649654702126) (leaf 102266795671606))))) (.fork (.fork (.fork (leaf 105565330604086) (leaf 116560447045686)) (.fork (leaf 123157516910646) (.fork (leaf 125356540198966) (leaf 131953610063926)))) (.fork (.fork (leaf 139650191573046) (leaf 105565599039546)) (.fork (leaf 131953878499386) (.fork (leaf 138550948364346) (leaf 139650460008506)))))) (.fork (.fork (.fork (.fork (leaf 12885549120) (leaf 13893107776)) (.fork (leaf 116561118134336) (.fork (leaf 123158187999296) (leaf 125357211287616)))) (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (.fork (leaf 139650862661696) (leaf 17046683727))))) (.fork (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 138552693194836) (.fork (leaf 138553498501216) (leaf 139653010145376)))) (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (.fork (leaf 136355548954736) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 8] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 9] (by decide)),⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 0 [7, 13, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 37] (by decide)),⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩,⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [6, 5, 3] (by decide)),(m.upC 7 1 [3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 13] (by decide)),⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 41] (by decide)),⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 26, 42] (by decide)),⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [8, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide)),⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩,⟨⟨(m.upC 11 0 [10, 9, 3] (by decide)),(m.upC 11 0 [10, 9, 27] (by decide))⟩,⟨(m.upC 11 0 [10, 3, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 3] (by decide)),⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 8] (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 8, 44] (by decide)),⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [14, 8, 44] (by decide)),(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),⟨(m.upC 13 0 [12, 15, 9] (by decide)),(m.upC 13 0 [12, 15, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 0 [12, 9, 5] (by decide)),(m.upC 13 0 [12, 9, 29] (by decide))⟩,⟨(m.upC 13 0 [12, 9, 45] (by decide)),⟨(m.upC 13 0 [12, 5, 45] (by decide)),(m.upC 13 0 [12, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 0 [5, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [15, 12, 46] (by decide)),⟨(m.upC 14 0 [15, 10, 46] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 0 [10, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 6] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [15, 10, 30] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 6] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.upC 14 1 [12, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 6, 30] (by decide)),⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 7] (by decide)),⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 7] (by decide)),⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)),(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))⟩,⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)),⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [20, 24, 0] (by decide)),⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 24, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 1] (by decide)),⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 49] (by decide)),⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 49] (by decide)),⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [19, 16, 26] (by decide)),⟨(m.upC 18 0 [19, 22, 26] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))⟩,⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),⟨(m.sepC 19 (by decide)),(m.upC 19 0 [18, 17, 23] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 0 [18, 17, 27] (by decide)),(m.upC 19 0 [18, 17, 51] (by decide))⟩,⟨(m.upC 19 0 [18, 23, 27] (by decide)),⟨(m.upC 19 0 [18, 23, 51] (by decide)),(m.upC 19 0 [18, 27, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 0 [18, 27, 51] (by decide)),(m.upC 19 0 [18, 3, 51] (by decide))⟩,⟨(m.upC 19 0 [17, 27, 51] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 23, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 19 1 [23, 27, 51] (by decide)),(m.upC 19 1 [23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 52] (by decide)),⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)),⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 23, 53] (by decide)),⟨(m.upC 21 0 [20, 17, 5] (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 0 [17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 17] (by decide)),⟨(m.upC 21 1 [20, 23, 29] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 53] (by decide)),⟨(m.upC 21 1 [20, 29, 5] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [23, 17, 29] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 29, 53] (by decide)),⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.upC 21 1 [29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.upC 22 0 [20, 18, 6] (by decide))⟩,⟨(m.upC 22 0 [20, 18, 54] (by decide)),⟨(m.upC 22 0 [20, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 18, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [23, 30, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 6] (by decide)),⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 7] (by decide)),⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 7] (by decide)),⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)),(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 8, 56] (by decide)),⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 25 (by decide)),(m.upC 25 1 [24, 27, 29] (by decide))⟩,⟨(m.upC 25 1 [24, 27, 17] (by decide)),⟨(m.upC 25 1 [24, 27, 9] (by decide)),(m.upC 25 1 [24, 29, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 25 1 [24, 17, 9] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 9] (by decide)),⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.upC 26 0 [30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [26, 19, 11] (by decide)),(m.upC 27 0 [26, 19, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 11] (by decide)),⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [29, 20, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 21, 13] (by decide)),⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩,⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.lowC 30 0 [31, 28, 22, 14, 62] (by decide)),(m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 37, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 0 [35, 37, 49] (by decide)),(m.upC 33 0 [35, 37, 1] (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),⟨(m.upC 33 0 [35, 49, 1] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 0 [37, 49, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [42, 50] (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 43] (by decide)),⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 3] (by decide)),⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩⟩,⟨⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩,⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),⟨(m.upC 36 0 [37, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 53, 5] (by decide)),(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩,⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [37, 47, 7] (by decide)),⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 7] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 55, 7] (by decide)),⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 0 [42, 44, 56] (by decide)),⟨(m.upC 40 0 [42, 56, 8] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),⟨(m.upC 41 0 [40, 43, 33] (by decide)),(m.upC 41 0 [43, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 41 1 [40, 43, 33] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [40, 33, 9] (by decide)),⟨(m.upC 41 1 [43, 45, 33] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 34, 10] (by decide)),⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 11] (by decide)),⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 60] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [46, 36, 60] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 47, 13] (by decide)),⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 13] (by decide)),⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [37, 61, 13] (by decide)),⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩,⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 43, 39] (by decide))⟩,⟨(m.upC 47 0 [43, 39, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 39, 63] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.sepC 48 (by decide))⟩⟩⟩,⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),⟨(m.upC 48 0 [50, 52, 56] (by decide)),(m.upC 48 0 [52, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),⟨(m.upC 49 0 [48, 53, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 49 1 [48, 51, 33] (by decide)),(m.upC 49 1 [48, 51, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 33] (by decide)),⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [51, 53, 33] (by decide)),(m.upC 49 1 [51, 53, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 33, 17] (by decide)),⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [48, 54, 34] (by decide)),⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 19] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 19] (by decide)),⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 35, 19] (by decide)),⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 0 [53, 60, 36] (by decide)),⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 48, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 60, 36] (by decide)),⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [52, 50, 62] (by decide)),⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 39] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 23] (by decide)),⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [54, 39, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [54, 51, 63] (by decide))⟩,⟨(m.upC 55 1 [54, 63, 39] (by decide)),⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.upC 55 1 [53, 63, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [53, 63, 23] (by decide)),(m.upC 55 1 [51, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 26] (by decide)),⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 42, 26] (by decide)),⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))⟩⟩,⟨⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [58, 63, 51] (by decide)),⟨(m.upC 59 1 [58, 63, 43] (by decide)),(m.upC 59 1 [58, 63, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩,⟨(m.upC 59 1 [63, 43, 27] (by decide)),⟨(m.upC 59 1 [51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩,⟨⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),(m.upC 61 0 [60, 63, 53] (by decide))⟩,⟨(m.upC 61 0 [60, 53, 29] (by decide)),⟨(m.upC 61 0 [63, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.upC 62 0 [54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 60, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 62 1 [63, 58, 54] (by decide)),(m.upC 62 1 [63, 54, 46] (by decide))⟩,⟨(m.upC 62 1 [63, 54, 30] (by decide)),⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 59, 47] (by decide)),(m.upC 63 1 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [59, 55, 47] (by decide)),⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩⟩⟩,⟨⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨(m.bitC 3 1 (by decide)),(m.bitC 5 2 (by decide))⟩,⟨(m.bitC 6 1 (by decide)),⟨(m.bitC 6 2 (by decide)),(m.bitC 6 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 7 1 (by decide)),(m.bitC 7 2 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),⟨(m.bitC 7 4 (by decide)),(m.bitC 7 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 8 4 (by decide)),(m.bitC 8 5 (by decide))⟩,⟨(m.bitC 9 3 (by decide)),⟨(m.bitC 10 1 (by decide)),(m.bitC 10 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 10 3 (by decide)),(m.bitC 10 5 (by decide))⟩,⟨(m.bitC 11 0 (by decide)),⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 1 (by decide)),⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 2 (by decide)),⟨(m.bitC 13 3 (by decide)),(m.bitC 13 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 14 2 (by decide))⟩,⟨(m.bitC 14 4 (by decide)),⟨(m.bitC 14 5 (by decide)),(m.bitC 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 16 1 (by decide)),(m.bitC 16 2 (by decide))⟩,⟨(m.bitC 17 0 (by decide)),⟨(m.bitC 19 0 (by decide)),(m.bitC 19 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 19 4 (by decide)),⟨(m.bitC 19 5 (by decide)),(m.bitC 20 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 4 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 21 4 (by decide)),⟨(m.bitC 21 5 (by decide)),(m.bitC 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 22 2 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 26 0 (by decide)),⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 26 3 (by decide)),(m.bitC 26 4 (by decide))⟩,⟨(m.bitC 26 5 (by decide)),⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩,⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩⟩,⟨⟨(m.bitC 30 2 (by decide)),(m.bitC 30 3 (by decide))⟩,⟨(m.conC 5 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 33 2 (by decide)),(m.bitC 33 5 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 35 1 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 37 3 (by decide)),(m.bitC 39 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 39 4 (by decide)),(m.bitC 39 5 (by decide))⟩,⟨(m.bitC 40 1 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 41 3 (by decide)),(m.bitC 41 5 (by decide))⟩,⟨(m.bitC 42 4 (by decide)),⟨(m.bitC 43 0 (by decide)),(m.bitC 43 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 44 0 (by decide)),(m.bitC 44 2 (by decide))⟩,⟨(m.bitC 44 4 (by decide)),⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 46 5 (by decide)),⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 3 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),⟨(m.bitC 49 5 (by decide)),(m.bitC 50 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 50 3 (by decide)),(m.bitC 52 3 (by decide))⟩,⟨(m.bitC 52 5 (by decide)),⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 54 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 54 4 (by decide)),⟨(m.bitC 54 5 (by decide)),(m.bitC 55 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 55 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 5 (by decide)),(m.bitC 56 0 (by decide))⟩,⟨(m.bitC 56 1 (by decide)),⟨(m.bitC 56 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 31 0 (by decide)),⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩,⟨(m.pairC 4 1 31 0 (by decide)),⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩,⟨(m.pairC 11 0 31 0 (by decide)),⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩,⟨(m.pairC 21 0 22 0 (by decide)),⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 31 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩,⟨(m.pairC 21 0 61 0 (by decide)),⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 31 0 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩,⟨(m.pairC 26 0 47 0 (by decide)),⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 28 0 31 0 (by decide))⟩,⟨(m.pairC 28 0 55 0 (by decide)),⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 31 0 38 0 (by decide)),(m.pairC 31 0 38 1 (by decide))⟩,⟨(m.pairC 31 0 41 0 (by decide)),⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 31 0 55 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩,⟨(m.pairC 31 0 61 0 (by decide)),⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,36243148801,37316890626,39464374275,43759341572,39464439813,43759407110,39464570887,43759538184,43759800329,28589718409227,46181904453644,81366276542477,151735020720142,46182978195471,151736094461968,81369497767953,151742536912914,327691245096979,362875617185812,433244361363477,327692318838806,362876690927639,433245435105304,362878838411289,433247582588954,433251877556251,50583172648990,59379265671199,59379802542112,332092513292321,340888606314530,464033908625443,340889143185444,464034445496357,393666775060518,464035519238183,85771840229416,94567933251625,94568470122538,112161729908779,367281180872748,376077273894957,499222576205870,376077810765871,393669996810288,499223113076785,499224186818610,27651706931,57720213557,62015180854,62015639607,62013018168,178140481753146,195732667797563,230917039886396,160547220000829,195734815412286,230919187501119,178140479787072,230921334984769,230917037920322,459649822396483,477242008440900,512426380529733,442056560644166,477244156055623,512428528144456,459649820430409,512430675628106,512426378563659,28725121100,398961164933269543421546574,58794086479,63089053776,55033827409,63089512530,63086891091,34536232497912903700565,178141555494998,178141553659991,169343313154136,239718501879897,239714204815450,459650896138331,486040249208924,521224621297757,459650894303326,486039175204959,521223547293792,450852653797473,521227842523234,486039173369955,521223545458788,21745864806,25503961192,29798928490,21206896748,408630210234900743977504877,32174977212080062009454,208931102888047,195736424386672,208930563919985,477245766996082,490440443531379,543217001664628,477245765030005,490439906529398,472846644777079,208932176760952,204533591281785,208931637792890,490441517404283,486042933760124,552014168559741,486042931925118,490440980271231,552014705430656,490440978436225,481642737930370,552013629591683,34536448719079703908484,244119770468485,230925091967110,244119233466503,244119231500424,512434434576521,525629111111818,512434432610443,525628574109836,508035312357517,543222907768974,525628572143759,244120844341392,270509123408017,239722258862226,244120307208339,244120305373332,525630184984725,521231601340566,552018464051351,521231599505560,525629647851673,552019000922266,525629646016667,516831405510812,31947657373,33021399198,31410196639,31409672352,31408623777,33021464738,31947067555,31946543268,31945494693,33020809382,33020285095,33019236520,26577834153,26576785578,22281818283,3664450022650534889795930886316,67385397421,66311000238,66310475951,66309427376,67384742065,67384217778,67383169203,60941766836,60940718261,56645750966,302267762492004626020765879,274910391472312,266113224183993,266113223659706,274909317206203,274909316681916,257312835670205,279308438048958,266113761120447,266113760596160,266113759547585,279307900653762,279307900129475,279307899080900,261711418069189,261707123101894,560817778692295,547623101763784,547623101239497,560817241297098,560817240772811,279309511921868,274910928015565,274910927491278,274910926442703,279308974526672,279308974002385,279308972953810,270508584964307,270504289997012,560818315170005,560818314645718,560818313597143,552017925607640,552013630640345,30507002302834934255472677865918684,379611858025047785011482846,3723878398533908715133967536352,35421856170492501987554,295012731564574974149791972,24015403061363887770891570612670693,2525699939344351588941450088679,394127675786517427570020586,295005647204103767823323373,251482546378130106297258223,311907879299243541086212337,23909610725211147210994,2416152820,4026765558,6174249207,10469216504,36780085498,38390698236,40538181886,44833149184,3490025730,4026896644,7248122118,11543089416,37853958410,38390829324,41612054798,45907022096,129757137703185,120959970414866,120959969890579,129756063437076,129756062912789,411265941475606,398071264547095,398071264022808,411265404080409,411265403556122,391704363136410020340699419,391706724319651455163306268,31289353326164871090461,33650536567599693697310,33650680691583862575391,394124871286943072905269536,33945864629959086248225,191337842970914,200133935993123,186939257491748,200134472864037,191337304002854,472847183614247,481643276636456,468448598135081,481643813507370,472846644646187,481642737668396,226526510551341,235322603573550,222127925072175,235323140444464,235322064605489,508035851194674,516831944216883,503637265715508,508035312226614,516831405248823,2525699939344351588937154498872,2525699946428766109927489311035,110874169660,2476177510334501902959958921534,37635807919851809476930,19797969280835569446359799835005251,93181881081063554290827707446968378520659747344710,257527913381994995692802376,2079954478262363281442927645001,2079965361398734984301899256138,276870726549865660946780492,116241502541,111947911502,110876397904,20203726429766389912307142815322454,295012141304800008190693719,114094936408,4209126706414113260082641113433,29856974723800339790458176694391130,28558900489821163078034899138744667,473913975381508598435877212,2476177510334555939557612818781,494455678061052546466845023,2367220645020199975997378335072,295012731600610359648588130,2060145022143449308805405741411,2476152119350389026202514690404,2476152119350389026210031047013,2476177510334592010144664064358,116241895783,301056917940763964056211820,20852783344124462227777016631529837,2416744296976998214624686018927,5709682305685905030576451060872606052309700976,291385511383846930658562418,36750364204313750999412,295010370147117758516138358,278084965896596592349352312,2228553225847193157073919119738,3268312835528038054057002471804,291386101679666085457367422,126291426936989628764777006963582243201,110339330434,102823137667,84567363973,102284104071,116242747784,102286266761,2525699947904559654834552148362,113023685003,4080405130438466144040979927436,102284235149,110874038670,101210362255,112486945168,1709784646780773366659653855012440492937618,113021522323,83086161844304760700203810415336296854,478750269027835068952154519,484784271504135513069195673,3723878398533872666537954611610,102285480348,3819501137640591774,3070237586602510439716137669023,2198811231504886504404969623970,162185370026511246986551563982979010979,113022505380,102285087141,3783299521305122794240196153767,4119990186111273874514359095722,2466236504464184582819367489964,105505984941,1938474340153056681989179226570437772317103,470277161668759962972721584,67797605706495997883648211980384342452,301058836672367999631790517,4139789973480088190715560038838,3070244840157428127491185906103,680645826161727554313344698854611398824378,83086648552810605844948581005076337084,24015492190628864552925920927945149,696981374102704108421036125896660724355519,85080896402656397139494066357909393859,302266581756288517379789252,105505788357,102823268806,461828407236833154376339912,95842636236,3763492480381354750471275680205,10304702164991478401066422056653262,111948763599,28883300220580992939598538756723152,301056475002715806500065746,10304702166201142054406405964435928,102286004698,3773395998924588214412358717915,37192671763905632932317,83493163487,111950074336,3793203041324257920268678074850,3783299521305122734857978089955,3525797111177821447951515521508,4169529558678970041954773570022,4080405130438466144045274894823,114095002088,102820712938,102820975084,116242289133,99062419951,284125610047548079492993521,3367459260879326734260856033778,295012731672674566863458803,3723878399419406515654096589300,1881880445346907620353327534581,101211345398,3367435082362934448275237442039,297430878405763610013012472,302259054439693164347757050,10304078169458791172989369094705659,114094805500,302266581756288516842918397,555392668548685884668290331002590109766143]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 145906013678178251057800514249095374132369872282063954303274878018864646864936832190488329995302006488745106492949483560543584461943021507836329197256600027659092036152799537300510283496405744177802389311389294984279725440475091129858632654874512053848106883624639497146580890533885002409757253570938345480642932243137466536056318974091153914723953969520305499854213999645737022099365955753654859816135723056986614071479386799062288169260465893889739030621384867534636966549724148416382736297861350892487873672080876720932485966552735051484100736308296390862042285081029027065398829397663536519558295973820666303580597952191399246249560672219957135473883903359159307002799778293311157326982133302666547319723403927668115345715433890298070985337167616661483344585993144383738569162481346077778958128649411313353361560165298691285191945833765257926375192988828776848603396614944084391075406527636264170077308038107961119474297492075195323861774216815543678485671976179889426165652282401551287319732918817481368867029632551888440985696441755778578666321479137597542186915707540467169684675753184768020471380000168621429872016098349731528084457280381914208000286074888799429503726323632246847662271483733352746284044080838894526198458211939037205512634165732881478269386411081960734829850718480012954853292610528192667379733174666372785443606633968435339493430524850638970867252352064643517903269261742155728027912577759887330898095867937194815546896376755984020454601535006047078275409195708489303517408064415828775282078202758797714485676055105369313844853229493048835163056939886232279376536841361947970326217272839058671552425431358971001631381544733479074156762884932039726623793132619852723620579822349193989043478669366586417954329976536599905241076915545436652812822088048128185446237185237378404915932890836947824590580412644228811014618912295204403606775855467940060433467044059013117811412924913252704959427333759242565124813602504664174079831664033893603126701362265502889243133042418672291956632807734210166203047233502149375429510440190256858943545803656710063275621089600241482113571034358991374807395113136738449941466295907886201777561089885141482999168483426863706914901594932561745332967244736010547489412306475242260871991871546764878967328675727276633289632903626001352836867953374366944610778146219538801977952874282202937201003336683323894947444413561679961067056327915473389726332119487978226684322708021438193090194287033040705282438498522288930076255528232294675465319184372888963768287253856983512894605976461575921763436902600592212701260074707698235617171125387984964938123520535188115188660982030346710377940783671262851116436979332412950928311136217847608574037660932183667079848377347127783384680103567231135610226271572932313338998163096825499956295794957414261639247764005121252086452899740284097310972294316454075297367684216057583048277181749507152253715364487388975601806664309449208333432717404000809708858652576161862792435935743206455371199712843839506441470018257006141390612231867614400862843204547706269807377871470048287643063175637115110781257144302216265286550864051383340309218011665959938836041524657874618238237850620140123171544138267451016247072194305586321778916044997683923066626724758343218206588014910127150351781716475897949562963593967345515454684746886091219736157281601413840438954362144035967863177672015551619700580609130768085919618094508749101542682004966012405169395170988554207267336642373932194387206990620308624030289634162396274590870396305514790690174736847203589416169818394156786379775557230341449518502924734698630628351935332730801203772298937335450686608854269457717673995902233613627484917740633447007703856023578962602974970096238607518582633649231896926026415971673137627206605996052531652280514788956411816049406711963890105984336710259288749845817680154170298333047635175710202535584320413924579278685774000594590171040766191094450576499120219372341120510169115685332084707544794982779128771922761872434612272279968579457786886615488972802206829234566500352191398490259814624819132413638938474255842072517143162710789807497314167191558478838555486839964123728285811929247046776704928169395724426538835046486749359264076645302935285200306317340415686399019279388125904828560358908350085431712955281707124690521009619171405830943378850843424184048896654883033441951509952282192671086599879368821437122373048371630075156750452470411318399990566049808386)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [16815420743458435572145318164672261282710884871,75729922594317519256485578309858745209281148339661022053995027,24339961175909654795021939850646037,101212262936,3070237586602492414317411734043,24501695551654658545891650421953052,25151356598886822673028006196384286,308312391481982579375968799,2466273990020326947152628322848,70456386216624323759461067773664432676,30506011840789780536712606355067429,23041728506159402222755218484400678,111946928679,115170382376,461828554846790351815905834,24177890131257704209623073411109421,30992789678531565930422283925426734,30830530399284500837729454481379887,30830520495764186554687255288386096,116242420273,101210493490,285332469561573088397005363,479948568225676996370371125,70452816175774495827795735522111001144,479958604479581744309408314,70457359891139638563532955323616924222,268405146651481279625531967,115168023104,696982703006230821012279327862065770959426,24015403004544226530929624579445316,3733781919438559667073520112198,25475914766627096899847914417197639,3119741889989765757008772010571,30506011848043778176258150432543308,301058836672297609680687693,22716853402797709424417319644861007,25151445798269497118827035401425490,2416735828444972180940004954707,114097164884,4209150892753042071183292895829,29856974740725743986936139279012439,115168154200,3119720129029576518541408604762,253228318989209752806616308309103350369,1257898213499594034883698889316,2416686261896018090199500362342,27585315141253940271372237661835880,101209379433,261155133526676654000935530,276870283918123871910335083,3723878398533908723922275439213,3723878398533908688737902826096,25151356598886822673028008880935537,268405146651490075718423155,116242879092,28558900489821458297999871284515446,28558900489821458297993274483053175,22717170333583424735482398665904760,3763492480676610742045980365433,3080101211478870072072065389178,3783299521305122734856098255485,28558900509164714133691705498047103,3783299521305122776637540635266,102282859139,3773337960891534470669895209604,3783299521305122741453168022149,102283252358,3773352469772257303686535320199,3773352469772257303688145932936,25475914764209097614608468057952907,24015403004544226548948421135438476,23041728506161468258095874416710285,30506011840789780536692826153063054,37635645825446913348240,30506011840789780536677421714018962,85080734083956028483959120700346536596,22717170333583424789525594731221653,3367345621852282965716307153558,13827757944633161430636732442040208958226633368,2337458098053444064108645585562,301058540497565136473854622,301058541308290038167605920,3763492480381408725488492253857,22717170333585490824875045145940642,3763492480381300654490599133859,111947453092,162184964378319173067663356096038965925,113021063846,3763492480381408776077034001063,374776154674522877107835561,3070166259093691429063660081834,257527470516024240295744174,20852783340498423053022842209178287,2476177510334501825987165655728,3723878398533818651929728488115,114094019252,113020539573,4169536812676555550893413208758,302259497341767517918794423,461828554846790343225610936,2416716485041508486718147039929,20122260008790461174800590100402874,24015403004543193405155310282773179,3723878399419406482655862362812,25151356598887265412911167240442557,29856974723800044570495402229895870,3793181271361012626553895588543,116241765056,23041728506159402222755220095013569,3070273863969513885511768937154,3644777174263631538332431291075,163514598081719703039442622885966910150,25475944477188039748974511996179143,3773395996563080669823899800264,696981373615926283982748220930853237166793,111949288138,2416735834053304849681847063245,374784861591768861665694415,3070233959382329738058779628240,454574557099129818909020883,3624823851101936661010415194836,374784271350003903954096854,287123632921345234632269049637967237849,3733733552221550857218802979548,84416120145519756447639098199015985886,489630011036498777707057893,3466348180898822679940456747751,3723878399124258614864468775658,3783299521305122770042350179051,361484464525216039005655790,70456386216624325530816945786311742191,232141207274246138462376688,454574999821002989960434420,29856974723800339718409370964759285,37192743583977506771703,37192743713720954688250,696981374102783361978372380764608531010304,116241961768,299849025120563342383289130,277154422952952319776017004200585204527,114096771888,3733767409819642805337719968562,232140618113349487755760442,84416120135592052156078966266611766116,6302376028351815594100377487694137807759718879096027911061,28337117550869238256535,4576057476125528987,295011108088938300936131484,127895220419994674564521869248765150071068923040669,20284846164662158320711406885868448,166173459780912400963321895001596203938,253897639031031344501672564474706105251,2416716485631858346868913836967,212794558696984766614901672,272041074722333990310548393,3773371812585659403318149387178,3654553752791684163433583874989,1137989315717702197197987425071765377782702,23041728536384761322409794609124271,3793203041324257920268679123888,4540129834176254898,23909772878986988360627,32321614270791040504757,3763491271455481050852513190839,696981373615698460698393135481845781009337,33650680676175667401658,232139437269527187454071740,3763492480381300700669818606525,302259497323733320948093886,302259497323739922316465087,696982703574187872805471228394173193688000,295009337021325854984934337,285338963446067922303620035,3793203037191682791817545257926,3773395996563116707419159270343,3763492480676610709047746139080,470287197922664710911759306,3763492480381246595901639005131,459410703171527897864082381,276872350151616307126080465,295012731564574974148907987,10385851581424081578169382155883480,22717170333583424789525594193957849,4129922732009881286858633024475,10304702164986902995967419068748765,680637185043761743939122031412482794525662,30506011840789780536690616122512354,1125473186451626877995780006771354576774523099680019437,304684728561435151883965422,30507259758095331026126583596061679,3773396000105323967916474635248,696981374021673534231614373698323306943473,85080734133505069652937873131429991411,2416724952245188739340851319797,10385831803405642649062245852812283,2416724951802412891149093475324,244598398151462392337370587051221881855]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 522217354578132628741061431195060787472536071694768716070929360596494786634813753760486247826434622915839540871446070760321517837556947438555121983875216369351741464131082856333144774971917534653845996513558775746270102950772130955706919957850385108711335768252286561856040388482794657879375023514169831425014382484493285046492777256742808308492896997068380481286213380781827519280331441870111793508386345079330633930569707245337876935043614184463228275496356840202270315979308088312143604991372011220953675529450767364394556770858389702680467353705796478908808051886921641943868172283855446537845832143992644320293903007237411759852659715530881615495884855828434242981681290478200120735904158416075675257822785171615174612756509114119874009759474895862705865125744936156365103072867764928931499748561117968471614549041715075166569197048935738580423647867861906530357894285968856527169309844224487518236145163439380303998473106460032087795027268738841768503864592605856486563564420385678774508888370186663115983392511320128917348369832980912757532624750600871372540959530321468614805487583921575859922652348858262443304031595518848088993005420538255245501552790467492291464388243493526099148170367026536213123728879519663654686381006668893893577170822785535332121747692705418867416816386718319143470133456748679857822871835211813555309765938801793399106509558789578160016007233714874964355354136714527742337227868400003530382795720591370322021250460058278339460284356412321737980563585428993953845161430247502779824142624847455014168548293181086216605620904770367686013790689096733432654529360317914449302822724661260141082679450307894028681900227077434370415779604001681869086726355290306041023454479511859404729959795509329422615735761386491439384247712957318934762946662235219920343939668769645781652414948980964474972914557830517987451338909841707199995312811934853521943100261124233502125702316798370615488280852727394491683984272930961804012261278073394739132199792167616254271269026407074848320757125423802464021383212426793424178107999902749480089965723251762205229456959623617470426581311716203820192541730106702187560805652229573750762844162881405044200790795058093109161535623520041630005596564386621423110904132846729972323801785939735208956282771502603368334906951643196651420689316619847607996588995569155401167025617856640928808883333516718116421454187314529805941506584179229413228528787769255395385669610366274843474135640335514756988982469555526237362398411156931633312076684152796715890275285489956282469547995085742151864020528633583632520786804831558776578600554838724991788530625219539876665908649813294465223706384207655483754587752764379208849307823267546771490249869039267909355200451592695269018983067183527947499587253739651947188127434796594828683035390580065337165865442865642105745690969195829586159272732354135548025430446589243100277501551858676696224303164234023016875906409152668213466141286639797366559128807456104326661595753792654209972728634277028187348171760572447882669486007031510180585081906209929022798332247958665523679242455223610703510451865836944434910068769960895461197863058090686274770300741989185041425640899765169514935152688617135537197105089398583488176302542982240454720702842021197397966889345788657145909971403888463045443977909892036668035961794822764659714314834428597974266148816074693707536685044303518686113600330441480153512303070355899863524846189487080387083316052227028633058790902517223344772813350433804416804094154380938027707547352377935347018143678088766488670459117029584932724251720531279137480878475213744111718)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [30992789678531565876407685096379392,374785156793719442012574722,3783299521305122770040470344707,2466254643221995685269370573828,28558900523671824005096054224491525,468280382616925646485327670351186534470663,2515784337298990773607721866249,2377133843235266664079709705226,763345969816072636750460579405562890805908394743960587,301058983453634264909747212,308312538371322039957984269,278084522940520851268703246,2377115705658155273135950140431,2218658173032152683010557219856,2387030109256474025168583267345,2466258271770738362762127217682,2515764992124405432545580160019,2278072040624667082946726859796,1687964714027935174759746394394301533066264,2466254643222374073399976662042,3763492480381408751883483223068,3644650234838908650420291539998,30108185147923100734495,32173968282603196322848,32174472685761461818401,34535655966782998516770,33945288098829181195299,33945288098829449794596,26861594246142497985573,34535439789602838221862,34535655962384952005671,31584104822205959607336,29517817271173190390825,31584104809011551474730,29517817253581004346411,30107896891158669956140,31584104822205691008045,26861305980577678693422,33945288085635041661999,295009336624982708357534768,406215605132538870822868017,360275538129065881879254066,360275537912893099765470259,340930363831959589640279092,442485446296811935570007093,360275538129070279925765174,442483380261475680100226103,336094069753274360757031992,442485446314837330271343674,423142632894712303955416123,423138205676134613663028284,165508926912646266161367912363954541629,308303831273901293110203454,253902021312832249476518976,406213243949297436000261185,324003336069786156507731010,162185370026511245363111953920644093004,1257898213499503969488221246542,1257819624170995367112986006607,3763491271455481050856539722832,3723878398533872686328894493777,3723878398533908730530352501842,3109856503562975099229216085075,20284846164662158320718004760450132,30911660032861337989466484223644757,35049271596843900279592537636475990,236630168396478300677392952305434891351,67796956609947007405797159546214552664,10385831787687244639828752843969631,493256788495342665231176800,4119990192014934616617689289825,493257378863210619048629346,4159626034822479776645955523683,4278468280955347790035913348196,4090272371908672979719595070566,4090301392622498481251604567144,4090301396164705704361229620330,4209126711137056274081923863660,4209138803052015969734732485742,4209143638755366494641562391664,115167761521,115168220274,4248709354123799555275068380276,4248752881947676631531862561910,4248757717651027156438692467832,4129886453165805148516367045754,4129915477421837873158001595516,113023030397,4169500534422937317313139020926,4169524721794883800937960510592,4288323435380931724071840355458,105504412803,105504937092,475112864947218479671547014,475123491568991181428036744,475121130313705348586345610,106578023563,106579530892,107654648973,484794307758040261008233615,484794898125908214825686161,108727407762,489619974782594029768021140,109799380117,109799249046,109798986903,109799904408,282920816586847326348252313,282920816586847324200768666,282920816586847320442672283,282920816586847328495735964,282920816586847322590155933,282920816586847323127026846,282920816586847330643219615,34536232493511633540257,30255578934535570724002,34682797512225863111843,4863988760683451558,4863953572553266345,4863988756925355180,28337333750042583897263,28337045488880106607794,28337333719256258319541,36602663928806581245110,295010370147117766032331959,20284796639806441709977091107198139,423138205676125801732084924,1267804147680352996499180033214,2416677798529620899475105158336,295012731564541987458782401,424348016777308802272924868,295012731564574964215747781,2198793095403964970727503336646,295012731618624756815860935,2416697142818690463010056737992,3723878398533530386369204688073,3070237586602510439716138194122,232140618563834795087664332,2297829509686404462172570916046,2060145022143449308805405611215,2436534410725430145565474788560,2416735833167861145145346495697,2525695107773648276458404779218,2416739461273719756116578145492,4576066273292424406,2476144861072528324441068770520,162184964378319168934655794120283395292,2387034944959824541287104648414,37488252071820866032864,2317670402747001198388252251361,20447046011897116604632826269275363,30831778316589461103425851427263718,3070293205897184004040505758951,3763566225299181169420174005481,276877515438073544204883178,3773396000105323926129932506347,2228560484715800079741590738156,85080734133505068915752721102109676783,162185370066125326029605977209815700723,2387034944959824541282809681141,37192960029468036306167,19797810808792143628950065310078200,167502525477800362327216208234809529595,232141208373131048906036476,155537688445777277531608459808732091646,10705403166358850700887272667791065811720246531,302267467019820483630142725,696973397598874853089400212353379520746758,696973397598874853089400212283006481110279,2416735833167915194939288753416,3070244848421623515705372251402,3723878398533872701730917553419,2416739461273719753907621893390,696978715322273227600782983254887592301840,287752387290192760381084945,94230648082,2476164203885642158507327034643,2525624985795799388758018594070,2129510768264001333967905723671,169496610900009478621999877383841125656,308312391481982578569745689,2476177510334501916162689406234,32764300128355721909532,3723878398533314149815147074845,2337456890013122228009368130848,291386249379750242970801441,3733781919438559667073521161506,264782796933714012697236772,308303831273901288814613797,2416739461273719729718365951270,2238410805652363463629657445671,295012731564508993519981865,19797979184356031357397783963899178,3109912123005168592740819735851,7601842432611695933899420826577002598989982170316887233841,28558900489821458297993273677747506,411048357058066173695497524,208709403989753979929430320979849418037,166173297343346817027320409715485775158,308312391481967185406956855,166172485670591416561234960056685761850,19797929666752836502499743209002301,10081102089498557185378438078499934931316118847,2545509405499051036976123712833,297428516934256593191146819,1399406601462274136352246328366729336624453,3070191647421347058410651850054,27585226001110549700297291700278606,285332469561559861776782671,287752387272167393330435408,25151386309447765522154606459917649,14006153015856436930172827817199496164164572498,30845766654107052021075,3763492480676610673863373526357,28883389355890008650011861386040663,443691420259010822885676376,10170294133399294109311005329425288599973434714,680643163324250194075370870743721303119196,102285612381,83086161804701564202666733377900811618,25232525848965277569521101042521443,25151356591633120091309052928169316,24339961177118137820708011818653030,10304702164988673919436088834692456,2416745504574418062178744145257,2416730997464582686614689027434,3842681951956134581177951196523,3763492480381300674281539540334,3109856503120181183861853427055,29856974723800044570495395517994352,244588337076039802588686110220977739121,2218658173474874540779586458994,392916535835196397548017011,28337567983399742739829,286549955535177423356171639,32616654085183168976248,3109858921414632362678089487738,4040787420632753455921579234684,3733781917667456045622029194623,2307797108824925572868450817409,1328619227943653168704001684171605659358594,4107742508908418435,18662045389796671580519756151657860,295011108088942715088803205,166172485690398457189837095243128575366,303476393019612087006139783,303476687915280499095573896,1328619228187190671815517607022257095972233,2238421686427551918456736683402,291386101481450518387627404,291386101679666081696847246,295012731672674566862411151,29856974723800044570495395249558928,10884075940563433656482255243651220361149683089,19797969280834683930478898686629266,696981373615698460698393135481845244040595,3793195785555478722275456652692,1328615238961551985241418645183443440244117,286549217611371284277499288,144902403888464179111295630985744356761,15578742729772703643040896451089820,2387033729982698209565729756573,298640689741153570307315102,10884048717309547152757959446569460772217296288,278082456760941851757778337,295012731618624760842425762,35126023839124121130406,297428959638095568348845481,29518339723916216669610,167503093424890599386037849567758783916,11240887867063642683024573263847597223783634356,295010370201167567220512181,295012878904311796973835703,473909547045901844202263992,286549217611371255017379257,3109856503562993133419739551162,193451598171349688572155323,3783299521305176813237878625724,28042438110221288936894,3549179592655148480,696978715159984189434856885181354175927747,227305653569584767202825669,2476166622032429292946103637447,84046559112975310273539404243732443905187658077642,1361289658887129440048280389664088835233230,287750321236831137860654543,10884048717309547152757962546126934284653565392,33208084954392925541842,3763492480381156550297638573523,67797605706495997293460516603259196885,37192905966481298560471,3783299521305176784648696468952,206045917742718942024021449646495733209,2357323175976059072650696005085,19230042004891513066336222298772958,22067737067318784428360186361943519,2416720116099134423836301366752,2436561009897618968197820126690,2416735833167915194936870966755,461828554846816746537981413,2357324384901914691888170341862,696981373615817302942164531988236096935400,304684728399169200084915691,297428516916237797708994028,34481304692310739782954165007095278,301058541308287839143499248,28883300220580402643788181124978161,34093618750726335108596,10304702164990592849198520632841722,454574999820996384031806972,3892234614885201898028365321726,4143813095423579647]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 221728622871345419204838528268588935408021278680777072345766728278594981709289810037844252730937289831205937751913234285739085163251995986273017825281800554885903490041389390387837552460691469939395451742369577442511599859946089246123865745454049434891588833054094228916014658166920585068426807007696973557269384682197721663897330127963083413618678750404838501071742946540825406147047704307243866549798748053006865149947198859979225610521219743595923728396559788665777775929458061115232931050752384266715590262914766821136758832113003076399633445737844720491845643457201741810975063698036922728684359230486816402767026429977247824671331819239352030774388027862851814793085676711250492552425998888842965385541810140204307503928319095540004187339080232199272181739089846757786230209236308849838100758591846624836037302484631040405370799626336811291235492426540256335959155557236298779357826982707330158416494701085158328054632372352586117941043531505722216656182568095354889812323650258464472295604184329181647552053627086443440832382341753180475767652953714888916589790486314061420187945625975976403398428101119961565247473052017689738098268205841695945895838315384565225813752561802695468434902530284886198380621858784674033676101318992245451896036312633386072678942103179867668682908891998724924355815699785817971133194208741513774877718213724094859790213876319122335707165470458010983972071244872209636642309868402826030597409929449151560242053838294784982116483109534755905487334839116074725607017285122077156614097205597092678741322146571703555591071058880244470497349647171402843532415613141616973246635221184802492911150115491592743560566154002828993991658324878242529315251507900158397099025862085479285373372440935415499115831150094650384332534371891970542372464714477309281132537262122067268190561420735424445541631691104244749244650202018533857801796596344861617507459512540730452790701503980159330318910192355212911095321913817548201222578361705843637651513719848465644996639697188852754078403442713916004846912890918025107487709877683965274648744178670399284936473042430501039270713613034476119149394365312023350388957635479340122712684355843528763951770661705212047093384814152415815619814844930843425398214098170741012034564311650215984632043595239845738161225298915565626358941715960863555554767596046737892065125343937155841982461446774788896611170885736489932482671936646738349842102467310309500614761434841249328748595279147237594858156483698175015839041560991710187778233745936096970071092333106064364491205130980356181459441115658844255695010475440282162976942530557717977563263826548124980831586543453078846076263244387308133767659670072993650427575208339987446194913328042127231442262277242323613582433392211892519997548471990633051843405672693556842124263636861689423358868034941401983396297853355189208326808712819454323436734391304556878343630053608601343008348744278930428945442251487466155325679447356054880171176147435556437702597655695420235071316530338406049076748416463872734695728694014501911099460097586290549653128984299666712143776328020239782883545067723943509097658265577061403897947298092812034102238615808174864786011325357713652418745799638181394132046918500888771737786104323711591195272639271950247514592059198186123712200083351523272010630158666819211976046630114988067272380688269905608072069339158256271374525384987999899686571588830881211682387742517342391953110930218408601924920756004902261280427797546790629944147577875331470841866122787733434494178013030653919800110418868768108668806247232767428867891063982499981088117468881446765362192057717810714243261585613320821338910985693211816788341119715662358141968359907063584759847441381871699588116048852051528029646145906956019856824894407814430090615057468342301514133322350337267432583692764875531999241426937037742227746837061936121986216967492283564256062073185363824244052201225164553991361522032408115726700251274705052339054879988300988759311542594681751967998912685181249059981547863527348400551765063785764963118994526796135644094051303267665597660777009552376859066252196878888350077883125326)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [273244834714925284021343744,2218658173032098639815028774401,10142373488557809100456557798528517,37634727000958949561863,3763488853161210035830299432457,257529537037775644066321931,2416735832577565334785567102476,1355849129268398212393925739957937076442640,11017896743314387497753152948306224144218854931,555407955725550533873889756378362844354069,3070244848864273304883368334870,232137076626887056329545239,2278081712621519810338830161432,2466267943767591090154230519322,261155133526676654541411868,222466703393909317098968606,20365421138231644363140675460994592,686072397344930927015661243424196337473058,3783433726238289540885537297958,23909772878988867474983,85080896432399606900892277393736373800,696982703330798934589699265315005591983657,30831778246471320627713809648096813,374785156793719442013099567,3070240004454149668973682398768,67798741600669224645452894423341995570,303470489268775985860318772,135596834322724938003780128137981990453,1383073708244919693518825412260563230987832,3525804365175551058874964514363,10142413177601617588666006243120703,2832594202537151925979143673410,36602664199287515420228,232139437269527187453941317,295009779797257610433041991,89162127092199144931218662076586494744749487953482,295010812923025336249751115,2337456890013122232409830594125,3466348180898894686956422927951,85080896402679367025142574303210149467,454574557099165003281634911,631635859755516942799583184777927449515618,24339961197672090435516342991754851,2387036148129485328603557598820,696981374102783336583550101968689448752741,32617194543530491057766,3070233959825051595825124316775,422248705955434,1901671769201714720458137409132,2060145022143431281212756727405,295005647150023188899534447,2387032521352242679496432883313,2416735833167915194939288622706,2218658172441802829456323122803,1355848464654430051048671629087049395476084,745385576194913172782740968224239723932181096334104187,9991866436278837767995297776654282891297035901,2386991415660262039515493176959,19554233678300153756698561294374528,297428369414349415783274114,1633482978791837565825409317131154222913155,3070244839271966386558696986244,23041778062448813709110373809428101,1208810588607133381217317584812089359111817,23041728506159402168703226862933643,2436557382677474330519436203660,1546370692859918862853756888927043240728205,549962108707949380422198944963818795701908,479958309151519384916858517,579285906007988436431581652728403278976458865303760303301979674271,2476149696628070683185024571041,23041728536384761556596974963693218,2476169039441184532649277724324,391706724553847431879595685,90989450219105611911955673714253939524076925097640,2357267556533595338971657311915,2003805897119490486601946643012169627080367,272040631477986096472168115,2466271569364566459110237279925,307102579966384845933778616,91354959443803881559828268764803782671543530690234,91545704125,302267762492004611255801535,35049241881443712377145271124760256,5040545601560716992998840440027482803316922049,285334093019179959473772227,17363565088512509717354553282827973,20203666995343958978992000513087174,3070191646535903336276329207496,3070166259093691409269766526669,374785747035484401603122894,3070244839714688224533295077071,1252388663997044768903163283301146961123026,295005647204103770776639187,295010370201167567222085332,74445774203715786664649797383481399000,301058540515579529613907673,10304702164990297935546492332054237,284125314881608709078587102,24014927624686742370886763183380192,550804898609266247932789832295062168526313796029454054,2416730997464582618444968105707,3723878398533872664338930374381,34805427028982903952681496392341230,67797524626382444011397843746247808752,264782501767774641477981937,3070196483124643542324197758707,24015373314535170207209913720805109,10142403270453787094221273487939318,34978125583382422361847,34387757689040325973752,1355847133154596370656849398475542618969857,4129908220029492986305797822210,478752777568851908727478021,34388009943404070901510,33507511276721658901699567054591753,19798018798434926801814218594064139,33060384707474399074062,30831481242412103922122629107848975,252571494337839955330118649648293779216,1355847134777367443422545915224913008924433,3367459272833249254982841603858,90989450219101622767268362187481719517346709640981,1355847133154596370656849506575128620701465,10304058361208794047365393947498270,308312391481989175639512866,4090301392622498481252409874211,3109856503120181183866148919076,3208861485036234814373688153895,10385831803404314033131170755811124,25475914801685945668672159140976437,253908023169185270478725872963636598583,10304702158946406833337084407158584,85080734004727865674042408792043951929,411053226980487224038823741,23123185018779166221138430469642053,22717170333585490806856248589948746,34156845574283226654767691946825548,3723878398533818590357076350801,253907698650631610280138872415893886822,11240925980015937226386776271805557459139860336,295011697808224143180666737,2416735828444972180931950581618,273244834714931881091110771,2931567749578026543114636859253,1633553424954927371564205739463043518437240,307095494705136548119058297,3882326258719940343936451811195,19148456740462739556785849406527358,37192960029470452225920,304682366567314857698269058,304685908918776304995669893,24420932359207715757531639950382982,307104350277216629134727048,307104351286161486278301577,680645826161727554313344410589044968658826,3549205980934084491,51652612997558112589708,37635645810052944598925,295009336624976106724366223,2387032527107716926675613652882,1901671767873459075158502283155,19960278086147424687383575307229076,442483380261466868974720917,459410703171512495842432918,308303831273890294772242327,454574999820961199659194264,379621155166037737070303129,295004614078322860752017306,264782501767774642820323227,272040041236183747312162716,264782796915679820830971805,454574999820965605759784862,411053227052551430178740129,2951402603913293970901254084514,1238086335987392001253194373027,3109852876490368361153159927716,3525804362961725590651708676005,3367328694677325181649181906854,4209143639198070324804252407719,3525793483957514632296224036776,3525804362518949643505245525931,162181394238419629127263435800323299244,3367348035571725408464978876333,2545494897356216012100217345968,3723874771756359772857562863537,3763488853161210071018967537586,10304702164988674459868046803376051,8600633083084024112648552952436660,10142403270453049909069244167624629,29856964834787577992600490628913078,10142234890053606314054211425572791,9087618921352024811390322480584632,1388518230010332960713868485348841427572665,10304702164991035931339861804750778,85080896363065285472934564519535351739,85080896432395979681468193672747456444,85080409565416877166995646704291878845,206050379892671439265848464571390039998,85080734083947566003203784101304637375,85080409565427757499354152972433266624,253907698650631607918955630976775788481,85080734083962073113039159651401111490,57163132643667681455728475384666265539,70456386216586847059251190246918002628,2052663664323876836022251746954880496637893,555392668548685893131951695983097139042246,15612209523925131172426983630989572082039035847,128617809089700860333219428829049656055407378110412,124232813523199499542396869181042300533244967458765,9244375313765968602896380110397918853172734368122965006286,303477131033490219975055311,165508683404873059139980390862378833873,7061745378840254418,276871612173769171545462739,276871612173775768615229396,4745411392863657076115270882196448845756083626333652310024307985913819,11107099728096437515142092565397331026569598943,226095842306254599969642464,10884048715314325628384766451984207245547149283,2416685052527422594399930554340,29856974723800044516414816594991077,2436534410725430145565474985958,2060175245436513613930310342631,2228535090779325331316591237096,18778588743498439090413139357896324818662627308,2228535088418015971499210840046,1383067065512425200060090617695749386803187,11107099725437413249634414971590954603954313204,2416735833167915199338140571637,680645826161727545850863673286640745715702,15578742745490510257565925365520376,2060180078778338590842872305657,374791651651070986844608507,1687928160582549803537793932736770232489980,2060180080992452322434877003774,2228539926335264039821157898239]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 88096331502768218056419847009626730289020247775366178073205415775708967479070947256682795271354822051457188843167199340454233497401999554314891684980864723716377792719135959704794781981324413045081738206955068734374868513579566500352132775670183736363465676820514039157750278376963871713259325421468671895953080429350678032956639545953254569682755427048970971748128852777766677412070515136871415390498977937217152930280799773112169337773807399615546730179935667213491272804151254703495798552492068266343955693837321720224739473782201742498560463358026720275403590022846054108563225025626324885640827770425606318487832824542612918965371082367107351128312080822269012226385637490348636442438125010637556399895118501686502776366019244525146016781484532694571017219881094618254030413549512811957326811205422594827612121084697248465424358802395929065845166685674062307476097065127458288316503375739549366084712740759181225998172163087725214507865979945575325959212638168599680306801161015539321236390183658968981707113473203415991960447256116697606569285441302845258340973591838736754066893720309993445026969559594539137951224878240086279865117936956332473801533921901064471337384582035496277385979755788899023369757280461183561916622827618995066013864734517949569665845474528021460275953004001858757785285150621462473328676567382988944804275401329179117713349233533423696641854069420136624422597322326215759989386498758641872002550380149938262775958495334636770123485210512047529737113746744729478897027807966847087426571120930916493977144445952427561380422175288803805922112972277287942016358099383073557765728411178887345596993699478569455019536723155113135432476039590455470967774716508667448699444384488561310704349963218034156833676242434990023003702280638044394080451378256759120590739249296114913273983825809329808283416353117372276907827193601514465315668690325241535768149255425362158504551748445695728341515975202505199509135182138046997096753383284067295642869557403692773560622960417898581361016311308562388277685331873922219230166911132016283421963876766385380863902140472103687073438774168022222661078633619465647695954768474133847729606384373550235786968533504705134368455631387488326207421397975525826905959001083622393406974618575569308412830265453067032245162184803156146742857429367083240827175755626491983677759386709637813198699654783974511972997189327987339279691765157922050268004154138768264065744253494015466601225018341722046577993833076457402157481688421630329835633638507282387856706647198342506179797872913640147718260609468963873466143029955922817186964577478674335827548252527573033597113190859948789715470060821902554346996111032720432295474424420406874256844787785400778107393298501171853941735150942559706807143014460830762653927866520679513185911274380179792708375074216742499736140154182162157502608294336129186633857256557323987444735882637996535345826861797536879568008172143793426991244573007476402413614795210459437745787549017710601794114736543310782616684255030532497155084913157326369520985498546579914346277696697116736257850129246480037245752557709912778029615822636416287958347763048112893457770848180359643752462152475787463751487017371382857272770891849897453532025635049494816006907384395835834712021764776258630322295948956289789224966659216020670838894817067527537704189341534588366120562730102317458010284386125100317594605462902806652465803469869773533487404361619480233264609885492945083913087939212375918936412804513361196727694668325238592019015018669674625087632322173258398621523352631814147314052282489426704493305114989958895792832367406073962464051894141617408888696516141282062895971217173196856406848405901788985591749708141540213307564047655639349022358981587833189361091915184548229075328772901069632045973265599018897253750314)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [281713808976379604833343489,279289906552890390252820486,3109858921414632362678088964131,158196793197129258453795472420391819311,70160553893299944862402642754435702476413671053375,1355847131207257254439991392606333849049166,461847149182795861154797648,24340129601038615233457584094713968,85080734133499024582000645545273890967,696982703574088819461061451322748981090487,696982703574088819461061451322750323267770,1355847134452809244247543921153055932815574,10142403264408420504685349713516763,2416730997464690779602815686876,162184964378319173952674655696291109085,422945295763480232682972700900186395591832218062528362771194321293,2268163682245922360590442961294,30507239963142927494290798783273359,1128483882054815427291976250097356114758292156196821412,92084639625218078996022998752232995682321354234302,1236237474771948237645946701200454775748410263541094877,2416681425749963746114091489763,50021930187640028452899589673013329075484359069054398443297264,3773395998924552176819246733809,575683305448845094085540149171269955261342083858159385108312564390782573758985230071080205581507458144767]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 26840868548094787610252756658548346117073317024122443133890151185975703138854879076670106038468874412612814756059809750680675015893370493780517830198584536277845007129387323663574339965568966968057388791527151226034618080090235936871749186241521112380988344728452080179136706505386957827203960522087791912874001403636993998160487746350826125740303617055467576870263839484253576742107984605473775191918172760012502950078213691968291000034383541057911124376203871300851778529973292469679124305203888391823830568418930858122373819846252350603790212916153963594802701144893004315463500703458453471556350094293918593378573853323505069392924362829458511905452271094771599838314443028412335352399643043129797293743457645699138674064081130534504213461780861095408524959249363315524484118327430787886954568954289499414837674189947636481731973819106771419866931891951149169373624975582340804412919021257322749359278847806288873618590351860318806989157723664284612496391534990819906559993807703890588483242485495085409067849040645714040908065509375991507289329360704744267065481369492953918672925419881290564346862459434940484395801635488502410073195249233811840663151076974953731676487204349231682546693957056918681468038035952472708009143771415585059661364737456495543112156388603773119291065711192909964995065227615429341646006194492156644143651660263996096713249635858365304479833308800918071665385162443975359621994017834297607916637345244584639640868312371179021055352806540515794974759575396719484177706983822483717226471187506238958840070639502877526353066782473198869523597467418139826870410769502817563201459638436983278563520369699749139843410357401412557590625917354473407895394906298000869762061435403071448728981259583417873534591624463578906146216983756464251118692237087021397465014507865115512808262521870809362789733199543420519005044500872041176904741484155729387337726879026372903628370131878091107697683877945551720671202279638602860891546571452220582316187558443151068570223566277260947176585575700351167501413007288119061836237067374183168541817523905456769397703789374424573639633450325356891776956604307912745327075236710142614445017310026993504506544126049333940898527992403208161681287185244191304332800875185180436871046693409111432331526516883272378405221906164825848492353621495450430357141857375210908034925131942263981155494725108160069945036633483649184724622238857267681004116992379109983950998842048338050140847639735419836059303261315153334524427455894049404476969637881701264461595017441771227492633101919853331823497446909611498927749393418056135845020909995597001883651318498445704713594383929962037179245619925892363402250501519435236236852647792208718794726968930524659895577400473829482986736040926878750555525827057657122493818336157632921001619697343321060691791268724897661860122311906250460950024369552855864783047361096487487117736600956536566590899789827402894538)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [297428959638095568348944938,193451598099274489729489487,2268180609716298340578940164688,51629064424252958091139634219787970311921262054417030204627764,295005056854228226041060149,162184314905402554967696391214505007928,3070244840157428127491186432825,150907894869622587603185731867889738111368883313468,927965128758554053046877837863546392833130854178593598,2515784337299044816803250314048,193451597955055929306880836,374784418923954293264587590,430393531643407235837729608,19797890041790804217986280237177675,34536502762275232357196,156867889997223168684656622728185387854,1065605694123323202886403400936096342299163153603369810,374785747035486605189782356,461828554846755158048349014,1328615239042711351141929650579851876244313,1822466577016127052733388954458,2525695107773648283055474547547,2525695110135119790055116446556,3783299521305050719057461844831,10142324031407546594694035724639074,2377115707429132776204614507363,1306833179064279535551787825961109169380198,2198841456863986158979214941031,23041778062448813961316353404705640,3763488851832612035582506212202,3763492480381246611295070231403,3763488851832612105955277445996,232139437521728770345245549,15578683297769009288208008463948655,379621450331966117467986800,1355847134777387254089951940153198919031665,295005647258153567937764210,2387033729982698209564119112563,295005647204103773192559477,232139437827973541247884151,206050461398655715811387715161016572793,1355837826611247120556491958693208275295098,290175847027696876595223420,1230603282409491843918266367004386586008445,20203696714369596246749858442812288,17663899846303076964073697593491385225784400770,1372180684819442497272825114518492808092553,23041411559657060924858603296430986,10526997206099347379422238043349551516364053389,19960089892662723320120210279308176,84416120086088964778120943507185507218,23041728506157483707319558921690003,423142632894712304760724372,1355848464654430051051770826274790396926869,24502240263407307255064124298730391,10385851605610567035968202602879897,1053714924651991962367140609291533174364189976364358556,25151445730569651220407800007072669,3080149578991026780494838078366,1916655063575693999305181991629208116861858,2416716485631804297076852038563,2030447760270347919835995937703,1257898212318245725861173304233,3367348040441665843924300503978,2525699947904541684425098730411,30586745259802338931347782088924076,30830500685095895032000235791358893,90989360972566016124133174530302704863726127815598,3763492480380958365525756189615,4080405130438015715899931990960,3763488853161210035821708483505,4248721444857843329249409637298,4169522304385912375243768634291,3070273854377098878590574173108,459410260377623521054333878,10142403199118751949583155377511351,22067737067318341706502417332706232,696982703574227486886433140666165929941945,272040336420104511019817914,90989450219106941139951433241503715519844698823612,212796772756637965832395709,2525699946428766116524559080383,2347411190672353560825658612672,17039707665120274088873382851348301961787218883,2693850619857224027070871641029,696982702600533162111968560114199327710154,23285474029140240649479316111662030,2416697142818690463012472658895,24015403058946036005546128728759248,4090275999424091667344141687762,253902021709162212166835155,3070244840157428127488770415572,291385953727318742602652630,1350402613336522240233946066489203585817560,29856974723800339592247008747101146,29856974723799454220641849069542364,3723878398533872686337485446110,3070237586159788581946303749087,691528879971449522330355999681588249730017,1916655063575693999298098441904903649041379,3644650234838854613822638234597,10004861306917527871156475653150116907816458512433911372781,1045417885457652033969117699810419135355886,1328619227943643260345179929275338797882353,134471443490243762224105332146567265596027457281011,3644777174263631538324915100660,3109815400085126236027799641078,10304058361208794047365393947597815,1355847134777367428915288505896773236038649,29856974723799454220597860818656251,17039674998013049738208055701392465379283901439]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 29884112494560213706444296763541560743736847844602999159971596584944816966619061055718471912112423171717157134389365517033318481772851014338506937064558389737668336465713586792726239951636957926396708230188559343420177175428375935895302991702749291415409598910204625595488620390812655620148677277750204054406977466913228308530580476823274047268572218103603923489046564995897163902269782553182088254548154059029139595795796589835713995051249193651384291588420575582955066039530391770767696199958184160719730750079192207567282083896844044249523728300614349203363545664935547502477838440358308859237154248148450098393520868971376277028539870663082171767370761241211124349461615467246376005291871981079815729997340535618470778685343851890391508072779985325584853119147339533644833405165797180993238126231688713846506926880716439048484303642898546502959303794389956783589410102820567890715813376433369541553088545951134818381164146526087872205362977795902651466534932424860102305866818897837688329835871624107040289594940542006033308660057881532048630419362054761718956878911282830361263308854796137825808200122348395783039503085892489447801578384304111531127061218043452578691014191124049878389882010680557284590119881962388366501831740590605460832962888743436722699781068423056907774911313497738841291642033525944342477506693163221185308716447263574199414055297397245001320757752268547348365300055789617892115547773792176665181625228693817718821790340455766427207461732584798001410389282711760839408605858587542824010321858586196629313514612164340929663006298187134405701008962940050273270645935839776544144093685687143445305661271224412257111984035226977113199409538374794191180893491388709613601498894983434075647821128121169938733155765445994127695139803955964529776718689370681752932551835377767114314812080509081051894316519755664251485575137381976911427994626044969138458160205100130662302237200572016163359973021711702772570040507812827588280920121533950429095475817360448720430894304577233902552185512486284260065351225854274527299657632768052751758265114477462977531023365845252722231432557702429763058279788322920074279511166299148195994735504041903453349275062067827425782507652497986113614876684289578414331083203050958421896276441676095441761488654865325897961297975041385733006771556079910732412740421022883373726354830036041436183888375049652170421449138544305306246562433578749012761406968670020251556921366912885018589651123230127079912691050470847523102356347755220051794996729251757203734773856903467360330017581050963090177448448838417522217148837616658156492270165745327977527432625607047152760247249810479382944798274674825760010394161589449194908213221486796674380847735240247108359689403208083350111610766654226493890834505034837226164466743969544496211686504867392097771953267683535576325466027388237071567700790479513847631535770196419091514900318693220122803896432412992406990696821570194772147641717914737504865331883989801587882092639440313379681659119053850775283869563160154434867023294024578169467080106723967502870126805760508930436930113443423715107282012505706906824376227136367356074115452523660740855285570783405490072952504074595912826131155547760627408)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [189999819328024708911029572467102479997931130916572254347622506147823309143947646988098571,24015403058946036005546125238115341,24015403058946036131662312263228430,8564063334952213800136677870360157295491619857,33183923690242615170442493933329428,3783299521305122741461758975000,188759219443262211137809332244851104793,85080896402679366139698865363563617306,1053714924652580042084010682390563095941817307922832431,605584246746155173723923065945734052298986481368758649852575030323,1306839162537352082585361711334026641808439,1355847134290500465535451398989014953368632,295010370147117773816503354,473917517606792294112369723,730417972194748023817074124408693281812014525019331645,128627310138254399668458335252754284172585120603198,28883349732136901950712539292802115,1109328481019049873395005070404,1236219568611255471001806895837006494341994658791726149,28042221911050895465543,85080409565427757056632295203404029000,85080896402684210254710646885443738697,299841940742086534714661963,1045415228786829455761797949068030960081996,1045415228137732917650324074786775141325901,75731663524217719672497119274487340461822808748589907410361422,3892315606715947087957032311887,3852701525458814919160260336720,3971543769230211425550576262225,4011157850487343594347348237394,3922026173857911161597739408467,3971543775429326372593704377428,3892315612915062035000160427093,4050771931744475763144120212566,3931929687973079256753804287063,33102794100192273748222809993124952,31885849523972140216861078991051865,8564041564191484836883591034997231456145349722,1045417887567339584087673761923824240172123,1045404594313766638323340970448673308810332,127614975214273275823576868114226682973,1053660842088895054864968653201357962073222691227376734,1045417888541014099398050326985730058034271,1045415228705749342203498732358870035995744,8564041548904308061391455853815049676640099425,8564166793420803048093654938728425091928104034,8729669328988292655387088162016963122824259387315957406819,1017742977359196276095158683247372732075721683496016996,144702668009161952727261784434052576851353213508709,508976513012710443582168166,1350402615040284268275646059953129719438441,1350402613336522240233946066489203585358956,1045404594313687399278428258183578378345582,295009779797226828402891888,1901694739825431200318865022065,232140471368281353145556083,28558900526089675608294316799990901,8564177683784798918624673400602329491743906935,56377825827973983313016,24015492194255641885658020816919675,295005647258153567938288764,290170532059437489164950654,8631733317986614884040376320606225878517219363063309802627,3525799527258447132141183704196,3367337155829698736953710189702,2337458098053444064108645358727,2208736510122649265711853345929,70156806839923882990356292790821387282036249730186,70156628412184222288647626676436686762459057495179,8564041554221706822344680990775962739557997709,24015492194255642137883793501068430,1388479678179248478311899987806571508800658,1916702915783829464412121803398435084115092,2476109802223759500190706932891,32765309057824266591389,8564063334952294929775092476969784495879822495,229719372759788563813342374,229719372543494804548066472,253898125888145605391393394132514774186,2466273990020326920764349258923,664292329748109851069134687919590429301932,642511599809138600658772494793726065515693,748375075474545556986264200239547564708843798736673966,411052931922660649335397551,2416724952245188803124070227120,37635231474481663614131,4040782583748739252703300099253,268409573888093159636704443,150907894869629232363822154123395178905048761048264,3070215825937757376390993779914,513810151120622790387408075,134469257745065513670484296838644696275390972828878,274490611761449387114373338842778410194,20643184194658585952563981906734751869258045734026904667473997741032299329453746756819,1017742977359174497359061725482584700300035361186454742,85080734143412214383964900943617301722,19797890036955100939538758654631133,34535980265517109746910,1388479678179248478313523301285057949342957,276870284008211258962713840,308310915688428876219194613,31436620943808122166520,30587141479201287606885084151323899,2525629820613580088514552077564,85080734143412216745436372754591620351,3437807916227647356973619457994301213514048271393546789201573055471046,308310915688310128426196424,2416735828444918131146063748553,1388508925008278467346330362501498391305676,3763492480381300654490329718221,4708209471102550416735126259227589863053792081779395599842,100624014232474117053508110586463922253110002450130270166698885879533263836017821211831298702898044392,2816371211150981018218875408549315550560956614974868435000578856108704728311832063]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 31714195582064993382411949305463669983690917761914903466888682165010282756470302086907756103453293524551749078311392173832373240946625585925852870228556917028974317333045711660359215693534005752154162080577912166347954034586497657584367790652788457804737232333772171425829186380017987786056785387651661078972407285113857176514679523334657788643635314013934805504365932482329029899887980126954918371443874421923308658871080168949161127181471559345239625292100928571658362649382640125956400108546355146615554923850406108042806103282042626550859332402964136440146756261025762332642649942920186790473388599875696366453914249951895911600981803464123996121505398867971217525879465181324882471223665659943828319403559181619055288051545643543463801950169001052366588610912644369804569579213276793992721191199735182323132155882972780031433744990130763547230785968860959417161320231679905920088234592705587049194093374841015715368183054596399216332845251589738577498956932803257257421167621197882030697508850365135757493177334561045212743936571564906050018033932249894059121405789215593856589428642472408980757970800761154713173126352198352612438907027171141307662761539762941139221466277663327065253783674668036461616979557524187818878744326405592706439604623539573147523103321918132162922545509341841014340702006801960156007236819626050951729171805272067725835732699523576972548104050594976141616233159290550838906945803617727861711307631866195120872936709736810716263852273242840316244848115414061160794852183875771987655414007177700614946174440918855329161565128222421196164257268874265978026684220776983197914666999407888677811186138233307939632439735308771250790291192049664203251067395731413288411916585399714537747201331807006621109085181007041059502922232296760256110989025435102036917247555106776153388596372763074125262581534676069355352138610429383023360622046055839009110876346418879962213685304565034315605867609152252190378299044816453667599748709983193421333152615922121120857558765920982939813852163761031140352596940995880615866761251924154682422127090075596140697140567296905307700949533248839789739739738358660615058204216510790514080455180486251086413457811101962787639797350495903634839524510071762791752043500392534366885679860545024337035161320110481057790199984562925590329291293546133665984432200177336420785681996739627233894488638404740064623807526081927798605010479776398582038461157439665524500417862786645510500805738083594825635758141056564971061920356818170469242728084459819235517258371201399923129583937959786936328562461311823970245877970507157235722782499261425291660281534250792175647992776550381623364672931237972085682086306727942377261096690596973874343606630459002128772506666502471394187875469971358016946092386818048318959733186859567214421808342979052760172232786744117994695854491335781129254618306773921972075452853498428924476854497167131143282394110973610444573407053560065195694867939063503872304663623333999603751077271186735291792909294549471847528283097793074864138370363952545368879205103098755996705829431700105526392129505792712973175995969197149787986504116537758299628805282370013725711300516249947984231420807151968560587739381809607396232305667838371010279206979186834845196871397560560929812486968227694733048755931931019416598690164685)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [19797969280834683930516286376943209,232140471476325959002496619,3496097431895658515112118885997,295009336552918512686440048,315961986183655411831991147991732509683763528179264126610726657678,11374425522979302758621437750757338604854320783,422945898561475120610036291689765850128480776950408322661860941456,29856974723800044570442618959863441,28558900509164714169729298610036371,1355847134777367428912188948423260799770261,20689959498930699710053617974124183,29856974723800044570495393638948508,8631733317986614884040376320487336481326033401727458516638,20203696656335253334610537183452834,574754891850889430013222688624884016818076877348314820,21371203299781974807278098111295848326575362802369510165979476472557408027203855097552,10884048704678797860457273653831842323685711573,2608817502517147510895881109147496504302146391175186776259793560967176141623041750,28383418785919025941288689725141122961692068493643947077324463182005051337,1388508921519674303748374344792753769029582,70156806905270726241198992937456801862390194053071,788483117749808030588270533848034735209475187089814130339111916089352308985230654549687795032575902425056,9024387426292149115675112204876121785485342576423749033954,6106192650954706615492842439138025754930150185278417936356,4708209471101480019086526886140016498650202777024079273971,169496042893479980329859381842575106037,22343301055489275226210774986970185912145152344891817830276757428470987007333600600063]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1100148376737931353056486836314462609802907817476194886209726613227018214755128973858469828660470620731275771621836158286190907641621584685011823474621921019231548825338156870653449295359680415166394711540461745519386300406777420062151621801051494926958877761576447441830912822593784306401343162541343653408873398760703668901463140575932547953730354719833135789927783088982458937863890068785645972958817022187673899073567533797414557235735384545242178178275723001203389044539764481034775577370654481116194645102899080088553433520677277395085787922435698168820944180694294330186525867210645722136591968852710761860005541956108866902342769719228323086764294012610384276981727398742124395014582685415379952032178770209619368704367987439739460141248690176217461421329976093286548891250491295523311871888829967971041888489726325230997062223171716758109847057762018091937496210438372611002603882726739611217408059890310046104978925144821119958100194213104665431306733340355584621376348836972625871533869256923200379846243936956423773035172197245983763534328682540849639121237536027710715517362070585762757839516968368846246715779332924012194679494871726762603889605490981724767357183314588078864039126963644852709813569214449178220281481844233879946182242716667831539069730398425622636634832167258195249889514165614841287431765904686154106652327869148182572480180072540169921508313786373689309581224127806107063512583592401579720999391706256640389110772741314092854619918148042256120350359203239050189979831799828986779089212709943845100534657847058299641930611328642119456411071960996060301738904477575304330404137713367771836748053256819005717603203510588007020560954850651784104867860083897132529568844541701532738914312254512525128406299345632326274206459525890489235421074225005134409280671279193415588401111658959384605584371548742764416733433838194998601351411955613799165496935380958538430324664316129356089202557521610914260664154246007567396170641046224062428276494427672626514216238128726678843369553527472173505119298655605011179931499383815540824763292817032445854163033173761769821689134568985131155053244240385377743592559909622763069723776808197845009637523192344314544076553390371387385722998195281781949308217229163137453222298158087014476552302086564151917927279580094175094004066861445436267386560404442616831057561256242980986491575730398322931658050625918506145398810121477089037722667890030812267685262658709302946662104727061786046664300174107141861296018578306036197297834755919136370762581531175184540090094954315275565927886294925106365766137950936220589714204698674491692098535678921718601613026330550747248923394028007778484889166954913410277002794449397106986974832366199425374477226204251014058485231602091166345037219909091991105492041494543823279761921044810135882709916862749344104)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1388518894948849411665639794569073456586764,90989450219105611668418180277096484963632489177102,422945898561463146526942994075136228825033731663881862403144458670,487107918251196480882795312829464148236133204229016674813092241845,308312833789489383155114422,2812787174748600644567533789624,579274657343784501690655370805927760746330578144090486994442527166,4960946149344821951198343831640851385959633457227615577244056458305986,460776632242726119232105714733325327461847448583449356086278922696,20689959498928633422456391489888713,22068380863841420196011771655823820,38569578391562056856136532365671331851106380598927319252541901,29856945013239101721368796059967950,20689959490466152685153987266945488,127827554245533580074226373074019900972658880090664643435891525764187750555034111903179236,310731571484877532482773477,712375936884428654992574352132945015403793038185200931646786573965619748596387673808595130293253952522296284500804551735734359483813577715561409628632687103]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1262411844578760493703885538911962293465586400876619531312131437383076765439905780254235497541242354377992386770569550014998458134876065240080249371808352917103862818432988384161737965681940491926708907453231518526574563720538790574408269185996934346188283293559719928311469738906189454208332072375477180403722334102984180293404061846135941389045460182091468564672645363959729913120481838714902177353746203101372116728822566173114228710686040697176237638845659497033345181111664628290680493361039081823722520205630448699244712718723550717765098206585870604076191051365693618169496843979599383990591406590229610829637569715574568883313960783771885411408576769249865635900171616853929305373675638203197892838774584474579704014800918469643606425858395845560508862460878089153634563843617862449476318093439574243703259825273445208522719406746301075216226074309271623434354769255970841617410279854331353710114643476864835387079250946417699079496359836558959756652769644408189223868801875190583535622394215140543161495765528764421617674879510515865551540116122346502984216608127993051400393937039730514693328536482531762003334303754092152116711743883175567217115072629531036242705909782664220284288157879177688838434053418804616329660684346680681042550806609413556184747023883212634014337520013811280358618549418766073825036976929833490394788180926996429297370649017718991209907184728654108364460078277953350621669283608080066780857391003523792020384104475485698627835357226323781330563711624557518347404496665259221674883637139388126004152538883964817284894799493308882094255203358085695350249882513099581650550697318599931246114554030361910631679793883111000238318756681734806236558986455601898092958376247005025251225020891674688131584872125950000956901777889856159150705046173957997012357020366183259856881061562306882956694975441620394883217775574806606655733509586169192675621683425867022637066388434156671025991072907641438965938163355043380185102530364700893185348740914009712422627296942423864071848848988187850841409284583317214280209323678525063271335068953262667396721533760043908699836027127615181733640915158312016157895506068299850948517230817195400397947721363999773206060375800759018662884411438687267927922999285129187736047538307215393942048692461613441153745440454583388192596462417885035258512988984694950158307275131008047192723859705377348674450976093348856479905504193457092756449289496955283671932901878134076340247636172980091350535550786090807458307759220298467753021312304617457667496452381500966608007282682513684856725865704428997113525013541845426184564458317664817289059489079194689981024413505147159774814458555122115618127048027052772614130006538051090127892828198587360293444271315855841566254301811941517385671000032099229460685405298416680484694724509624133484537988657903579463973619872)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [162183098000440417124711200774919561787,3763488853161210035821440049724,504140220032987095787774527,102317246523476110492938757676778194543122105967170,3763492480381408787072150282819,22716853391917377047885653850890820,22717170333583424789534391629161029,257527913670236370182447686,3773381491076774974134491947593,1045473720985308705425324419182185467093582,475120244689819433395429967,299841940201654579430203985,162183098129191016913669207881129599573,7601752614930038711754403002675001098338434813252111999578,417996727211579594574145464856825177030699537045901758634773389952,11107099728096193977648654817502880219724259970,927965128758548607199779097153650015034580146392375984,127621060630484219685172311939134530424,508980056012558291800138703,17525982824085045970497349838447569,83085918386070918423489461105858225109,70156628368618773996630263210554365191454279803862,6302376028351860435156207082548136610742147622433723425752,473913090099949039000691673,162183098000445252827989659291618386906,20852832871399801869550632661984219,85080734143402544896157597950016791516,3525793483219698919139366249438,10385851600766894692003453246677988,30506011848044368562140501685609445,76737400464271795228628807885496793783394474402790,8564145017343892426934394942305363962061169639,85080734143368687593267697174912050153,4129921523083953612226680497130,259945322245334287285593067,85080734143368687593267697176254227436,30992789678531565876379096182629357,86239034538308701467591607020203508237276247237615,760343313363891992106192396237804159391348605891650546,4107749086650344436,1901675397012191247867096081397,24015472387221949565587707439227894,22717259500327315715018478143677431,1328622551581698674464409181591641358607352,2387033736476961006795447575545,3783299521305122723869572932603,10324126224499521857029019126663136767709385324173801038847]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 913532013537081005220964581393678485963367662805935766937026452801048283736361674206954682556464919481804204757094186554093815891703428440958145585536829843048835059549514397865093868874109584173204380386221473002941045303597793379784960509538421351121966911281754703308339008382117151232738878738112725618347161974316591746813667251068711881791992927579016137405414808632030580346105215682082473822483172587749716359987805537596624425508365290551533361353294834880643395203159504382953454352445286585799826681267566734376988200899012330802328240689280620455301704246487965806154839374794997898904282665388994322259929075951336537714336024675742071313320718945030767823693317644064160216157594467837237426135264814145471849199253377612312235379642849442465729911568145334871114428726308446005474556275309850749082414206528768561950388039705611384666445943287570392733035617490222723739663074035101728994094884896278977713416573963419271188290787886439377878486700435143811228939361317723090651223418889385256251041671826368452174367175642195500978411002713921441961595514075411272449122112406982259540068802785731708318221502898703210397609538034273146368762303087631192719707980228102241743056000096139429415000682528514576382263477568936523358701593208921994211538387516171821937573790014436804503540041574256080584416313236411769743536011771111821905098463966182870373974483555646360909797027437106354688442363617360720255828279288010991268617064282245344350502598813519460215444320733415854375996629953004002864524785966268384038516692521373468538193880004156496045093057832382271193689863033169615111446613766473323541389414832949102027901320688351945055239995645827005670032766852751329018266212320339666658447775940943709973236833368394841864710200127559058238707348351969518330232195447887271589193980840823654735452744621872848493099629749689697482118027786185923842357219973246340969227879758776729330092667951819314930379923694959815280680730310494919658459877954684937238497154686372877755335098230773450006645402793371330619709569421060432138187620393428607107679982176210384290637481037274011101064577285777872724249087189465600512722974126433391978154427259506040641157426740706166026651270761091942617538998189113649290541304903423602463473504319466819067570000272196032791669318888789049302335454158998063583124032730435906169808293567991314507589063600711420014910646692232011008171415606291291447585314026620787684667184417555312598990577079575182277327763173091809306181488088536218945265541963442496288526488384065950375640608214979254068224741620482037283435706727337713348386453548162083353572376275680721529605905449663911033785984069832766381536621105244556251405386850092567104810136575286212754844832738983299905816092275533417877137472120317265168434062730070465928843126583073225297107589890414285348823518577696616019243027665468721123031417327644389052836993534215504189164740952443205610273542660274807780317207575750879354429)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [287123632921345231827787419304745280516,8564145012689565923378682229689880355033719813,2416716485041508486718146388998,422945295763513157391724687009936504603547348978755253089573184525,10304702164988673883398495185708047,473914123135642561435083793,2466271567593498765285663089682,10304702164988673883365509836874771,307100217017585012958995476,295009337021345646195942421,12668108295968988088837211025885635939469501462,25151356648452781277227803432657944,85080896402656396549126187409244202011,459410260377588336681722908,38569627425430495962641915466280707138254328916454042684335138,16530282385046878004261,85080896432356078045114555475004662829,206045917960596388938194337033578914862,7601938225276440545330873007948026076234724813181925303535,10299076483595929992194182742428241751295347992998760293619,31436512846421143692595,25714123113271517981285350479157528467759876469970575212881317,51629064436232523599451736029077124949644181201947007388657131,6302376028351681789629186304034517964889806653179521050092,301058541182195853454616045,295012731564508998083388910,272037974948632716422620655,308310325320560923475387888,247857392611126455057884657,2416744296976890128236850357746,1372178694709917307612052948517188137330163,162184477422205975481192584299027637748,3070237586602492414321707230709,3525799527848742913905338263030,3723877190198438989235613902327,3109856503267827205044978918904,15416433952269241792575318232868345,10385831759876785952599403114964474,10304702164991035048625535794324987,11107099728096437515142091974957440664160183804,1045399276914926429127296552780604568118781,8276074915343749669611879468180990,10142413177600879592720896649569791]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 6575777968536516121495989947147902040056917331627156728515661263892540470889817588945066633063942805670949468044473640320729286314496738804201376054951056402424046763586013432481831665010847847689869408794271475108215986182561129799254184179772350041280809182875541100486945296281670101199547826918344578874156364675695172457790959773427827172585414793207520951052236156753202305279590893781391872880450771730534074919330999870725471514853375015129762213325999791816652296985036149440120931664681167116827410723447648534130701782240201468100313388473080195459157705962144786848284935067332812153422127093775034345535340157847967237145818394524312082466249367007472464659526694007133723363871229634993929102775312407416568650091116389099912938333975063166253250921326511313876777900895219184456658332416787784612539027369717382533319984877751567846047769743042032942006100399747416532111212139435290376613436709381396753519407249260918952371242144013861266544618810353781097393108592526084722959434083513756212750586122501280064706614302311357951701260224070969704262594123523456526220659959564254497777177733631303193936102745211283483245024666594380733893486555101648259674581607549623180841310715985598739474836227418258238094806489216271515311742311779896203311148712436654691282221677520145103038720303183594403438917593382077030635440267064273742042992363900448003601669800896290028449820612100882923398892511496676339563873553158472901324100544556527271902693338598253708237458605325171015650712891247693926494394440534315019809665833363939332111709384089177852327073709228941528554436654399429909782104084765596522964141254608572667435607423892081290316503332541219676441070530160404382551782540342264427929950218413311684785933122268010454858404985831217381786846594865470668669709997336481030076985234139603841529969368268821834258107624445510568612393815961527266272638000859727655831318192489530170982443040047294768454508485651812355141047559850484008973934165994556030516883834309876774533147208682634706160555827397124151151155905708389840120205041028616543603681627453088877295795857428167157773868884613977227923001333653236280742680953127150540766193927318427420521929798652362840585536866291267613427176870782124848055883460700536384769113510235915399372883180414387481005268173055914778763606153739170005033520463913076742385375215316396050928196963048791814853343068227616452311312960237310667338275260867392064869687204622057018202867239417247694772859265302640701113947857697990131338559412049217034424223786358510468298673172086785450078109898661140600118378546509045762889255562920725947275817461894523480016319984756208824927045371272988507063459520428693030136302399607796133883687730469894333291708136580587156737115635828416839348925771325690216192889919931234677920954921325881097617436825728244985459286352858540619659656673624340229060499955380085557731031473903433422487059725706104695512681597390761414881847545330604739203418534266224982307673132811492712294276082844697149)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [10142413177598518121249085675251200,1388479678098059412730778509784441472165377,1045415228786829446086997191256831389115906,35049241881443711800614141754648067,140908553385004486398664453036908520965,85080896432375420562882314982115386886,85080896432375420562882314983457564167,85080896313541645765621162123046725128,124236203214690940100156617822187967494631274522121,927948317252201991180957397785056097395277044061611531,128627310138182612593645093906624390137673543362060,150905709058991146362525255839478331828855159170573,4708200487251093713866946836251261727331164337696051242510,295011697790203145453446672,20203696709534335942368281015363090,1257898212762012445133373875732,4090226434055945436083524838934,1045471728198109266165301742839806918927896,1045415228137653678605411398568069415872026,7258473608660645498078991663895011946965130588118612911644,6866106871407123196603442947983853860703300787667429271070,11107099731419832023158040083943741470881621535,70156806905266073618586236421956387845857391879712,6228636631874741583281918190204686818334335718593438230067,2416720116099134412842527729204,26947599362108126462754105612556176476869594399709179626007780216598734441,2292226439699250246427524948498682838034030,379970292656891250878603510292495590274201667485762205348191621458263756547723,2831110276420100205753804890830665504506681294498812723745266083709269963350910618,232516635302571054216035208685861906557854181028832921567775460508965138114365,1904778086533587853782781356686623429288139398549466846612157574013337357930899364,1423023282831727880063030507025088826919322810050568911951820401537166382478174129,51024991288317883050240017997848095165723908242364520230070227,51629064424256978692545923149642422316581156140622342999943127,3181563350279920868634422471259004748704626980122154984579536154830812,297428516934256595875506141,2079890907517208277407187772702642121451486,9342475987411927788632487141574233685645392213968392955878,3289429468034866406523670356478674861753906091292790787958527878539242,36679171528065566073731473088283805042263063312607426796522756945953134809646549456743163225368982187350923225087]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 3077797900650956246893262401109556356532951452743368241243262558607513739823607060715367158918382012209361109871702070656145026835869713668785550497031208943256840472168092107094060596655484131818279378496137874221985139744859093116823151253274293346914983188948464906311341378574066124591121520820193390317796930506408110806395411120333003625225705460167508024030835136342669682303202356947213705520897713253994460501657197345551143552615041450251833511220206598573922956476435098874869752801225416698066618150164036069669320917880372634385748342766708271431788982651834080921147594249229733744784883538101502569434656806329316062458297951585274805130462879616550209871233209936279235127016962569714210202826478520541445822517151540358802323735476908371701198300380488901776509042733146199680453287105424810099349747753421442147315048137999592805106399320493810753262593721333186800635129983563167370096749449131869154063977802166647960452598900116961974488542414042840497121279054851487256078999425510956008618527302949513054194950383331851305057379596717879205688481192219000602798175889750207154626882102468975070999911899613215230632870224070054891507782746452868173124524430256051124117416719498804806234706858709082865956093364930552756515077342547756974786180830590014671837876605803454310950866418810636555172194977828927439101726350762734485410126092456550760743802880342668228864749186038769440338386489059640331427197058852484376303060815049094651902250281836662398003296989138151623490792505810072190750326438369358750903867658244042281838426225294299017595723396311684032855436303162810236871247907357181267227913264546109034504156779636646457496625189590199499548547070218381264590068474151375349798374093882978584476921193467389446437438414069668262795038480034484319025052116888946504978783959612949520178173946606519031724371249569796142220659333590135564944453630141847287158092557740321594083987577141960675533360807353861347704510396547058586703968118927921826340259102126657277643988194756546816235198178970057390229767832233470702216420656580427346926023808484833081755765644275555685226683156630552544046041297887246534063091161445817565710611583253334393404984745210712380205330841129378381611138644769495250128293706795116145646325869537204588155852907473401822230760718428470042276809626008513156089475432999972215913745900272157096775916781274069618083356012760697326891382483681299416560162641619486692646875840897213009188679599040459317511351528202235365470585344553442217177938758629007876103648364875591599848483202488183208715936245582590411292429972683277394664675596723430805230683454969356822329885684952172272281093526203732812233514749777096352817593891480211019039000810517608081634553398499332121818495206980463730785401831015575460186822880129689340674888672918658477440443161198123211990411736173282026583850120004716205375780658323288938)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [295005499630151183516182694,51629064424256977220642294202650771168383052585926523578395081,139587233524107021248928040063355519183711330740682,232516635302571054215961645903821362878092917636431121999064574874759455484390,352005816989779129890825828291461340284403082081461074025571541321901679459311420725495648924058560510139067992099658491370750207208457265520663339066409432502439062015]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1037207853782190286425052632299333885287408352388038761394183938795674755047145641603894466469551819248780606963991533831232075344070831184931047405582950430637764579124594838631520412276252435849658321724978246304175853112202767765989315813810385509153184417066321528559156249459804646737745233321119012685570115852990038273834590342540944746652098246300861726301254776917063436701025623145966568852980321357238634920702788184822837442862408800449616872445401024051171724879680525971555375009296443398418663199625254610810399340494298343271424629583901026955694384500436909280033408201012718021618160127709072397840658774901833852088855556754302896819809275128543944623492143050141541437326353196236948410339917993226259300468127124270678512448313020549605986241230281409192558313144463566894733042677581876315784663031997602518826101266273199358076282475096361691171329027873307411280370528876769489262030051674333665185007302593326994180281461314534259469583821252474405308910757841880940516125461369758112529392023655163995858577582916081196447814719541990434421187801849176345685071534280498808931106751562304355119753389837681826303757744821876224912136555958355029659794242358377010847884460290568712325104724906422154502438534161692223065666076366523762469338354017662367742209268698055809762337775336440437791515429620443678349915634754960481689956574368612474611793532505506212232360571228062708795407886665254743331908039220455773868738103271547090195835258574908778444312398806992652442735576986436134095805645739991975396216801006860307487864556348176003762177288465290860188518963297862016264712971416840275396995692914285834044049094886694697176785796640769576896952758885298359726424496364626284213974981902133203889414002063821167168415705144209110815839454471043821554925805442816949918828820397019828379399945002287904791159000662058709309064885225649957712256503789557260439858120549265774208110411606164890939807170788180808420970000890964198762954941851234373693779201385255254070308454444955307524758099128144242050221340275754132494146862502740664453315457059338364071488003755656208507874566185935494528745962566807591444888781062925011182251217752080452524114907478841109019399927870883072062341568612513580093121894267129909863512118409478061650833777481589904051647588944452751891265931691136182453847723478206192470678227583968109339641965070751077225802282350963549183589085303431265582160079171682458562865342073975758275621421751465058941947883403593140634929258816514764503460725953718912756750935139063154987609352082284213949150252915864508074867716334003369590684379693674016812277892620727627746451415201870155423291508035461000570923991777041367684056212746603519020318073206426369495248471022893245195618792)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [165508683008689931655800597485149039146,165508683008689931655818611883658521185,6302376028351681789629186304034517964890022825961634835045,3138931044100571780500984018766552178211934074235711269485,605616385507079265645241596007574638450954889426512021301208754819,9024387426292149115675112204876121785485342506050709400196,37192960029470453770886,70157119137484900790769870810821612426302574504583,1045472392893256610124430724168982758173324,11463966107086838174090522031710536336195496589,297428074212398826846366351,297428516988302005459692176,3070314967447254668917855267597,303466651949645713753877293,422945697694207596612730362981918877027490866098387280935563209676,28383378332834185214045731441336418426860367553210026046727948272778783698,4468072241212074964,30507200387757775583611032619199448,422945295763528123168267942553997928821988451201567461548309261287,422945295861616817249744590556461581999220447796039531417603845108,2525669720921750189604904676341,927986319194239708980189556444033536632325793905421310,286550102550648480237825023]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 223447302749954040735775173967499098374316895370943759733220822713935288882220325752536063948894006535535099067030161466030925166695465941331499223066221154581937805834628756096966188088768129398925478953366802685773856826739245845039126045655713961736859849862436390522898217531875747901914572408403563008778837032615234531294585481105561129422058859996453617293515425080605626073318354862181662469000708796532617518340871254393678454209687868301882686886114285740169943494757145614998678617750705434003852951752125514613971847209582314373449838591516963934381616625239704070203040122596122640573274003756080720006520088255572085114869378998172888461341003239756537984315073498269194220654100762896285729118812047970434281296725364054187290569171512466029388715873409443941586000457393250960861447762679396889274701721920912268403980000841820761020547216976090491419929988878921065951129752098651244394026317646663438626382163379985725002461418069553058033682598234308372351197453166226887454462030481762058731936361774699857057883871505457232750345101622045769390807106146606614427052074599070654227893511799080481102598134367884533044209004921739442863069754942682170091057165806244491492241332909965586570590335366715037436452862600048833270274106339090984076709010985592809569553616825525814130359450703256446173146252416396849689948247625783289396760476966894930148657893792087486329882585621404566708096282986338503377916426102442142319729385928834163410649298630136268145053750035097882251874323644869238375534328109004097429596979723026681785619350506770427411155051554741128462215412645946516001634659515134786135210444036902202885264088609892067157815588517501823519406640510489071128398332662504195989662433587580442424190712057722959391236509788202840494171678808368216106342969752939734493995382380548352496547081522555034097290962026806268208136527318075788307392273795146126228831168392035965333401209650261817948539569920154373022996405607502271509296335333287350970813892675046963700332888574744680213853900017074123688669357370356998215672612723138103218907637050369404751853907815842809638981026630573562380590635293750692922123681095782663014535899532308818513499332293279140827393370339539509312248488218002406344673360683425695027617487115310902798120381807270555145389181966821061793613645599799702073431006508235065043300423360181057831764668675508188132252280816517357932511745566464691144366095661649835726173987326865305010157055679354023026775639369850881664075100280807214929443894069244892721436493727564443029993563019064915819378249136738008164829656312561620593694250987571049768425029249373754252984002766201079029715522655430072825612348281194643834441083166514066303092148165507517575270379023923286125887760300784414347205556932582044732407762929824)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2476177510334555939558418132097,29856974723800044444341829394279554,308312391463996776758848767,2060145019782139935793348881723,290170533230540537913683275,25231872200905842596323598260546892,32321956572955123756387,270821816563978181950090627,270827720116710870238637444,290170533230544937033936261,460623023227973124811894151,232140618563709448882531745,11107099698849851438279556875300826427577118115,19797979183146072394007623774645700,6302376028349719269605871638674255976998874256963623890378,157532098346909046182716790773106355662,11330085402674631306508890423696655621287849428,264782796915679817874386389,8564101457212512303560775245461622608483266006,6302376028349719291384608384787970329198067456699360259543,696981374102704114470388257062384223170010,155536227854777360888154419647360282076,253902020209834387849921975551245954525,27585225991437814725583378894695902,121361502165623201123243972476371599392724066687751783076460723730947452616563121382534655]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1624268809747505698386598310585086129649505033110834740524834976623335020690183699261336953566241557580619441898659944048597930196948883146529018805475484268999075764354554260386933637828357513018317674269091722385246282008658275415101451088042617358850062062031536719798780693183550809430411053029801684440853346316689965422636106476658318885146434034973399507269716794773974716785122004752531770660569492641964190850591036130272603952700114053047503302228845654957774209810502090046415033134064968389714639788101668834719821351956530053437380473178310684475957390467190020515682767201798267262922166247237403182024111217124149255819154600847276691682058726731768053097603779023815904842976401599280555392480288464208095765263674066834850437876259894416172692437014824605729178248559728543401335490938662671556181552356205316750558748495205693026018992026976039405195314219224569498557703040278214979547990409362781678753107664545838908231340865302312823872471949401214648797171481322104357467228953272179857214591635015976234427290373173934301066907260468345487948882697827769576938568308992667399879594961926469495146703946667818488587378083922352092755642227846920908981911016752815752261435267603273281629023057081295395665306765918054188229436685779818115503876579852200049777542998114986953841154298945964616700462820834258790798689044353199323233791329446806567923090356075780579069499865820728845163491745748738076982675488144074849529730255478564718919775178763432304618949439905212413825954811128579032428762859150400271157131969587570941410110517337641890148809114360036271266703797497039161448649424259898133631801302549767968377542193268752729217307111921148714509916838588686321529122106549224916890882274313427166443949503795866301698921731056914089823038276400933550083634831725090757950469403397397083065416262072738128081277616948109906641919218507814006385879471033100761370566302144321329986104342196582682476714625692333412834636221745740843703722958864176241894075217029829202330643634795601450647461800665684541335982625974908474548480870562887412384192759877373534001999249990950462471388327149169253408265442238394224245385466624385979450250053989228979587692025031211063575518565717976363940387800063334099442679380124511579802488108702209649489912238135650352727211597815899649481236402340487460981202382654675808872004535694338182014856200557479725927037897180717346250186514230849302839979330899373893302130589877762712580334293298441673950216133514717063063244893830788229738537672114430141423691924152579319533021543971627543241372624881539925838861390669140418742716546123472281991562449865701684363616699739534099838613022391889247265518933704680221051190558816722668072764261245805132277513394766737166595123438836724526136605506124686069005397223533568173313570579743650263881607990183628896292341333717201608693721785167286122)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [304684728327155587584372368,33060384707474399080085,169496367451656182199325760813254979296,10520321574518044160742742027072053963873802529840810209023,85080409377227024261376313574648884999,295011108070930515604156168,93912721102680553042976135591778993129677306900233,1733309506597703723539610971915,3109852884902137712962876288780,2357267556681259363555492343565,37486918601672763354895,249914985616125770868377612486201552657,36749859820935689580308,87700268425097217133810131649858765921130615451413,11330085396690102637437031897407176458206752535,208709403989753979929376268988227956504,3723878398533872721526152507162,11107099725437737976175302757718468674631773981,180784176036588914836150370941794529060,2416735828444972180933292764966,162184396074659886682524567770393521963,10385851615281973592885236000534316,11240904201946482873911109962944863990878252857,304684285605361614123315002,168831428380554890646234972795497262907,3525793483662492838916586090315,336095397918854265183121229,20447016290455841378974566117945167,51026462657655471362402065709349482522113784379834165819125596,295005647204103772118822749,11107099725436439693977067502031256528483266403,295005056854223827994554213,51629064424257342596051626927244477403736107158966703181705191,6228762358285271203920420366513895917538060514447413227497,166173459780896683451999504693614686186,70455412472758985807693058785398697963,1045443145982651261389580850276241832226797,85080734004733915321735863648983724014,575683852361671061958100973775292893483384533261154977043612109812633943207070097403243252997058703831035,575684125767991287485353008276824482161689584335477628074733645764180925467295430528060803773523777368063]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 800279393445747089430139518000710000485038749102967355682087630885261416962166099267411030088027478576227304078060000570833963333201379459206041283095853829053712195946277540916257843247212446563595077818232313901763089364143579944681183813836938949732387214248462000810922188889511816556616376137754915114598196502532538459763402888927766194611656444511354605020632695301542431082295499019280820197005618139104878197256563129560483739809200707819500971062367476635628487100877778901041188044608347010102832553923045988677761413168230665889704993474932743148933885060804499018748968965893152452082237251143114276639289905835940145112104689786778424966863856660422383316661231311804282335973855825334349548610186262859496587781922814384841806239811549195820565379612143367526396516553844491532899312085313118116656928138028232888830871382999458896162096366369423305221245076882072787451573672226929225326651192062715188059975887253888591366896323947177668219910303253587738913504705934375323299175360883637727126144003655884000223583630710296876147272492504826236790806214361598982167261148767074872554736201665990346083593269073892836046901062078432368417037035412566886862343297503211332133762530487781221984275290994521877079505851208982225355134591097673659599220523488443647561450349158802934287279759914027605404788032371359968675407928202804098769438166296019814604892185393312125126965089344913917745175276956987669519342419765942710119586912443211390541385994154185831692643013797772687100297652100413664928394122625343607445731435724002563288486303497271236526592428331640056375490549862930407951030442547891947519697665683487954441126106676869011116959349461699274478865525656543926043826889733959077093093676628933050079806663467187079355276897686652118355015019433360512111743810405835142415298711290328706613218263861477050626815097245707803253887865985292567355309084850427241825175934973664839915531563817511112758734653487362025255947870714317418588895757849280602934450470210127262185718779241876028749915659019258132219204926292522449955913260975502356238245875968155305805512479738673202052143345344128758927037999729899110814681701401890410349328483656173015062531774160228554425345952562710339427843239581541469063104959535817714760305701045485716477129612409927001109108215594370927241181670638032817999263575143154412666601892657290086057763178919178510600803956534647846864460610777850414011822328801336342381720456684247463485919262193560813842293115382251881406124782376717697401319241706823683682237342279694275841651997290972614048994205124418979701502344213653017578982990761777034589266134066011875059646489683662520463127072828653503815016915920571525303772519105472080484403246040484748474775822550651719856421047667544534632968531309746712422819218015898753077375027287737640116919179901619964232632187591937188571260917035184599201481739416722252372804909920398546584664)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [718427444933294495371173667334943295648321167453761613,1633482982443027874407350541814872794902721,3367348036162021218834153353619,2069085621009077348776968584234575009329557,6302376028351726391119583365142148120573255264026210775446,92815524155766011252737735356400508105372667392410,92815524155784621742782723118336480182154258461083,1546370693509470987077466575958852003049884,1140483179039874647282862383534287843208089793624322464,93912587238344256810400216742538103971599723016611,85080734143396498348309954738367803812,33797804220431612359077,696981374102595161235098221051679571751335,11151728446399520882170229842072762619128721833,6106201633344081965125388058712662626759188372844426834351,1047162827238299886823606960378187488413203454765590897654275192645212492760857374247531491812,379621155166037741365801446,264781025523790604961165800,92815345749834998010410100305037259254060892041706,15603927256256956304196372171291994733730552429305779987248125926644604435811680563694,380830082102672624698438127,2074467659890801874198526896598601539760629,6302376028351369579199065412510972873699860502701419704823,15603942084883703945815060412602662418103101795564426937444125099352354902584008290815]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 129301718752729245440715651514059375112264758244682295261468349807339841809814648947265355769292554803450036045431756822192132456788710950475831824163244528238321455779099372415164089895846663842647426109125045436742449358142099265101883127847661419363324215032451157591601849319880696761353180798838597671011376301749121231198900792665199803812422167908625443243432362614369917659586252453247557532698280753666304160775063645296800468902399257523211652149989185163083628891597517979969825417727459858518960305632904706447627471630672568343840532074891388838333615210818927673163575816933838336853071911346574798002154247248875102056658211648492063637138284650799253890099805431543530482309329376856242043822323192843235594263181170039562669632443769304278360703646811757149111871712145333620549398302745870396584014279450732057807660495178965128360117998574038913015951271529903994323586827764870809956333538128263337751282291102993298559498750217183168412756598594332087455154865836925462551311656165783769352381690091512699942059190950834451600623372676653182312484190436141842582690813004455399960778974009874519913773851393223160837408906362138477617264746425471393345253809832054418756056149484033161175291758655140749746320292721412619182278319028290030691975967127034808153910545122318196073470013556949695822008698995279564202526219400101569914919347285206819113681756481339483973491245818186287331149757011235528113830580615365541153072624146649059996738306148331913734994791809235846410530125133858442612346385531743328449927131581119089778341466044612746264097783528894452820882650888636881805381820671342079439820206613909381207086801839434048133118046319104923654677851351425037276078794283557222124256013451704995308910647135876647071724830141747834378057178333002236041573853728728278017613913733324485838412596223388621555328580046059397382416089191009525825455204874994642320933356676497816324500691354905098607819157508778629295837706749059463647508926914592981509346240161674920092785471279763784350862579700012924900910204511912418343233720098301763917564199232864668607562173566723660280116329441749750460336034773430465519507744648817364698259330554095019223801529593152983543133061330273824304092205125493353016365548026374684385083138498549881868597900006586980805180200212759029310050654368952903870415060291277982008542498706902038756363604036082050988686034893126412957661676229667613022949423316859157416193927932036990519580220638165760737879263863531558905807703664171262966904747208502825679337072861162123461854169140981730211195848524447691753379332313257265222139309373706005659018368552249883407570353362529093308711810609516030864374842891042883770376207907093577656246689060551482594292531669362897824676256814391359973763587140581668245199445634995555076249514497245459345565802319945)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [165508683008697186391436011189112418867,50021930202604708736117229154088614173157052360875303925461577,307102579389785554091520706,760349158389154083798788191783417378767474258846069537,273244834823031467629720354,51629113488062450758389936886305374995169742498335389423416099,28383378332824542359753812887484221798544406178508300026357647889769870221,3464767862893620890531480008988037117286481160254082649653703888253873,575684125768015736393403227168406296939460559112430570968674483456411115982736900124236956233476856525823]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 94415621329497067023472087347416330595048466783404471460015619000895150920858958856553034290905295492874834241287109138023185836229694943563045334374841243105450275462938032792882916582880057495569529257269054362693505894632718496250247753027398001434038721708400036792832090995808594037148814763201144603187874464231108236727129973091702859200696121354606141833104095756582160920855225646861464086715379760107699430437237974033546702595176312168578865562319960171934872709492026398153895192958829990492711107142782740442768616303533624900530399680707108357270375319670711837896897073716317544901623071047926348936857978994058579913417300451931138360528996744552906755970687709069745682826747343205345122365282411704728144616130707647011936196521491470070849399195512733455881080698007420875817298300228266962487891258724309378092805222472356249690641543537107430326739893660464690939402936020932839079023071871515745316847561321821340521133690961355822840067739186396956087820150442779805268326524405375695526484606898865586711797190790158021289024091854124136678560436717787867308159261421501656158966555295797026023108866013383869647021903535163817159728596299502860651977614082578673653044195670370697848199703167530671935526268160091223542543486240382562292595418570898359817520998790127607072293402757310797696623264600943509064991906328726206064089963836877700804477920108874567015642864285195113216881966436173721621778239305202051683178983036913950186548716789919279670558394984949177445554231780929197715872575849118327051090521762279686677488740772743579143992258237177040714626091389821741912624879990721339191798166864193851902103430992560474380333225050466430507376101264679449805990156018707566755307559738829893997998786197143243866070788071364136325966519245837697832409871670598641398175709229307849931384530746510093168140445131037010550273852396053767888619737728834037500612656133995096485022576859589779011001281584058514755631192685265445543157357046439811787038595691076011539279978155577769880916788929069154634491392187993784883049954871886775769251338569055453556127357562838226411169037222768816452163636068258609706120644229459995811817515932668216653659381225666203263045525263614595945671826232811511836974358733166247587186756651200336984279007526318353991173109290472504735056811844533698008243066749077132070717320161212803553173380929463159593726750009592345531316728272068195022329366822642731682738845204397547385318600236026530330194338664515051380926036617993587915127025954144944428918237228447448820978487235472146956987059004477164478443468022914417463326565205885094502049671019470590054657180571252188310609869710063780463298809614874815315905764721589931933424624973579848889579793565757277462782175594346120020894666721730734871536)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [85080734054267234994841383487504135192,24340010752750362258767647353648154,3525891407391751382429267538971,83085918475215905487503445102160294943,2416716485631858346869450257440,2416716485631858346870792434721,8563976214690183759764965606263517004880294947,680636519618447659082907559281480765584420,12668151857429515127943855762287288967924462629,290170532059437488628085798,2416716485041508486719488570407,2074446388429281079634323474256231677080621,1257898212318335824243342095406,10883809126617787055816977593880102532655625264,2228543553112470649139099874354,2416730996874286876269943764020,70156806839923882990356278285335117566760517252149,2416739461273719729719708136502,29856974723800339592255804840260663,3783299521305122776650426037305,24339961177118580614634365438309434,93912721102680553042976118666373139327043796644923,4169530767309587714796204373052,23041778061239888141703923252999230,2387028896198043255503705388096,295012731564476007899640897,19797741476890780271250157168899138,299849024472097779043284035,308310177638429583765124165,167503093424890599681239890301616796742,83086567591557429484193321367006262343,307100218206544119268914248,10385831803403281015463050269537356,20690494353107233696700559842620493,291386249307569485645395023,76738991254134389039796247067680256345210323833075318873896031,1045431181551297169957852066296357021234272,287752387272158597237552225,2386991415808124235677608490082,14006555826428095419675884380261923514299495523,2139382854588404916955612623972,618748283204760743944977408462853621325039173721366730402313745510,75530796289643645501057758778377270235680738477715705429177448,25074475166564713890495160468450252592634865051591457015212952159472162894560296186991,252573928345834637301749856926650250352,3723878398533872699523302995057,2297547567103655815853655084944098036073379815704537548942987690220658583457772664,7699832329545455500675385763673504009347192718197770040446,11374741344233143026665970424520516869722551425,10142403245062212829662548412052610,10304702164991035066639934303810691,2377115707429276911183899669636,24339961226686310160317237124543760,10304702164989264179208858186855726,422945295763480232682615883517868985410255923422281325631157220825,24340010744287881575528233358898651,232139436386788674066757084,2386959981227660713737542972895,29856974723799011120373950611502560,3763492480381246631096749012449,2466271562870555819464691693026,1328619227943643260343851763732818035750372,10081096652292089602940288734330007389080663525,167502525319324692124102191981284439538,42187652779289163265034638450394579714703425556278861983843260398754870777,3464767864301089488809722937351880301717477976606727735823596863370751]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1663621783043318314965552731054674469525305525293491635320603071550002381479342619263487522276913881549757857521444885399776933221374944568813979228303269053419008749530018353517610435551328804445183007348012652706164589391239218612224459048145770987450870454940147673307917023610811954366329222190571671723344828743823429687904254270310296710664721342101404440188468861819727650017586021422541844680324294317111647221520461172676598429183615310587382089217447224692844663691907388694437645205137519148975330446521258617683912747470500210985433772178196229747948797735411239580640275997331751959711870971880965935514089887790539053186682567062541023153061332251949685494208069541727703556174907738645262595698725353366782430092329663453907751831822418419742786305806275788487815909307428565196549974488350698341191480703861275733024954073670666281563053754214187847337280469747335110453982866784884261303157894025689108060140804229300172089668107373651664168347568640762855102917050466096628682241408673575959737847981440693475879272723672441705486845223766016870751450168472987864095494544527676527723204811616600245968989765136289142069493535626510427581152598713233460838045178541675250002420249085775657046961207868939892981585333777297331250115701504121114742693947380234765334048369511143918249466010593582063938129593012455446587329486140251023754410938342505298054610246262711769141941925469876175448015774421968385722614575223559193164107655583996127325817569284705191472498422971942135638592951896668107020688625796443602167416864146629969420011647103467461850545550463905794478210098483049315350847148948962126289150567383222956600073023462938857678884356691926165493062229276674222817855928689274132194914297696217343190210437717068099440177768562820092412044494406145867180318897480386608768365515188128734650418564335546750353008118501097775062847269525255469134792760073660124093240882887453211357062604388785066665815980755117943237791583430567249546764342906569009498590553496638838011418086033291071190723143159842383095036342240590179279673448024434445378213208136471495580976553337497198983174744196525124606705260811125241979322228025005414626031241104706066727433791304482027448090309188398162133846730283404957084756150511550239223633465391619148954648949894569480180657888164565208964237175705310316208701390971998738005664061148865561870722092954729868651061816274314143572628673517587125284258646579430509841557301350204653162987538721371660810201006511357535527914383541875395076338853067785542578997205484681997776494858392112246660376930584108356561508901993628061638398450941925708836223676160209185161207106382115508339653332563191760815626710824142041403097264809969200985322146680860972508583088956616691505347125709991424876501651059863433592107508359525810565389699088082977952017102583278562803907979722251963905346367307959098190732888040247794630469980318122434409084657183695883996679659521313080621072141932140062202007627521223285926346782108294237009925348277262311167277640956548741313093222024028)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [51629064445211987696720003498471914376721124870850167173985877,6302376030909666466884766052059559860439590438335127926359,1230602618687999219108479152696937492264536,2416735833905857015479290967642,304677644092602646525294172,10385831803403870842890248682518120,11240904201946239534567874542024647284098217579,19797969280834093634738913020622444,175075022477890157152207682214109750803112428757698315454404615467280131424634416952817264,7356864657108652269365480748969000631875487073963955336819,3525789855851890149130914543221,29856974723799896996555999982040695,29856974723799454148540266781783673,232137075798055372184139386,1361291649078012085359843089529713775883900,31140950614475461441149,20284846164661863190820626042631808,92085665562964318677784267165377891238166251091592,252571494337839955330280902384207967881,1045430516937328992898775567413175307908748,1219710258334838891068355997659837873010319,28558900509164714061609924083758738,22717170333585490824870647099405972,2971186667128732985183248463510,1822467786679834455706182006427,286549955481134224069637789,15254224195458713541794656292779679,308303831273901293109589665,3109856503562993133414639056547,1238086328017407707915699926695,2228560484715800073144789153448,574731504746846249011958333582715149456487254818993836,25232436770474742363320628578236077,91354959443803881235151217673148041576384122861236,1017791214406333026447228085247235521181757004785006264,2416716484598732565962380064441,696981373615817339209939120385329359107779,1267801728500530170732697532101,22717259503954093588206726867990214,3070159005391055660314035697353,1388518230497209830032462206716756895020748,696982703574049205384822085774369082193619,528174730681709599561269216942865997510361,1238086333625290016693999679195,85080409565408413800796561580231374558,2693854246192123169167184017122,10385851610442138153620638331090659,93912721102680553042976118666373139298456494323428,2525629821499131894841713506021,277154422952923298767151708064971568872,459410260233473144847775465,286549217377184074394121962,276872350151616285113726699,232141652212138812049340140,232140471296223737095272173,232140471224095774313166574,19148496369050663838468216095913711,19148496369051549390322921769416432,19148496369051549390270145211283185,19067366733056565541563028217411314,304677644146914148392285939,30107896884559181428468,15578752650219602876309153001125621,37192960029470448072438,290170534095339431124186871,275659882268902548737275640,34535439787401395222265,34535655960183509006074,290170534095326230542202619,291379459914890260707161852,232140471224161745010833149,232138700336730668893878014,276872349935443502999942911,291386101679608872731817728,291379459914943037265295105,232139881108455788981401346,232139881108508565539534595,291379459914956231404828420,286543756420250165801531141,291386101247263308504250118,291386101787695263788709639,232141356848038860350174984,232141356775963674126202633,232138995484587469735081738,247858129832294062021293835,19148496367843361548555433010411278,167502525477800362327216208232658155279,475136182460442759760328469,484807589017359793157977878,489643292295818309856802583,494478995574276826555627288,479971885738901276459153177,37192960029468032153370,167503093424890599386037849565607409435,156864482245372817805982499910983235357,11330139817942382129306217776968309190312736542,11240925980015937226386773318741196815335339808,19067366730638566166198817048114978,304684728561435151879812900,19797899911457358106510806322919205,124236203290917514171772300201095304208462119581478,1372180684819442497272825114500898470934312,162184396074659886977672723640276629289,16633477576990554415985973850945322,19797533476369583633666135802918699,4050771934844069234673156011821,18580588888059896830336919777195822,19797533475160657814053705651468080,20447154959093090745365942255400755,19797741476888418943878138688878388,232135009168210983774369591,167502525477800362327216087286110664504,3763492480381300654498920675129,2466273990020272877568820819770,24339485793635942417332294083852092,15577900838654786720336648629008189,1128489725652601117975966919561497952188908812475807551,127614488228432588200351466005399156544,493270070439323704448005953,473927257325489637652707138,479971886423562783526238019,489643292980479816923887429,484807589702021300225062727,478762960676014545556223816,484807589774087691429754697,475136183217170658032105290,3892315615719255397562290452299,1045415230003843352996321075293932646807372,15577940457572337426774320805459789,127612865457386421971531758788262639438,127614488228418078286394785477276645199,15700770051611886245980391699095934060528154449,15577940472081513693895267054532434,15577900837447484358381668963333972,127616029879760787607634872989960812373,127614163808926223946007111551636617047,3882412094814658515212719929176,17663899903462152412705524966457129198620161881,127614488228443470303939665923268065114,1851263690213724078240344193877598519572316,127614163670260012812925781173921724253,73923858245385020244096872681988051324480975205861269779560286,127614163670250338012240014369685288799,127614163452362010765636554326209247072,127616192158830149749253019072460207970,127615705321573701272928588130626451300,127614975214273275823504801724095739749,127614487970920505485937615154801194854,9220067906450640319957992560607993920520423635627527288680,1125496570611650429681804161941666457480579656724166506,280462349499957985333698130486340092294113747034185875472833987156967907145579,127613190015554162245758587489891792748,127615056294389252417695153436982523757,9342667549354536019291272486007612200623694487225797228419,1125496570611650429681560683874184970613378456862111621,127613190015554160474871156413774837639,114736442708156339671885584737364972617303595300745,127616111167880917784398394734172125066,127612865378147377058819493693332174731,304677641894839427003234188,1383075042016412920180415109650096919066513,487120978031501229378127489328134929194563348341041224722345277333,2495977296375096620244014643094,407436336562023525976782743,2080011867345974132076659447647800379881369,754365042254696018383667387512190742294460996917835676,307104351142046298202453917,24015492190628864552934718363154334,4090275999424091673941211461535,127614163769315770942289491918337095584,3922026174891271129682211682210,3109834742898240070094595471268,10385851581423638838244436716861353,274490611761449387114373332245171976109,574732601452948074177169780344109969943006784928069574,127614163759412248561610741918252283847,20203716526247846804941794423125960,83085512609118574784933910580807907273,10142294260395147136065585011701708,4543804501660824444815410620577743,1045417888541014099397164667038026862868432,588069079395411783856680324378734598076369,127614488228438632829233309186500212690,310730685608816438249797587,4576211425201862614,232140616978440181561407447,5575850607916872055610277130079607643531950040,76740609760987851803560341701909681418725053524543965073192926,160191284247727034374196792072160557024,443704111907190299489744865,270827720638989863851309027,30992789678531565426005931521193956,10304702158944044785323150825928677,20203696656334219812319323355494376,50624654586793069726978406147980787774603438242693007576840172,291380788044465580995557357,160190148521926957338064145251939825649,1047162827238336943916077198624206884337270292025738678031628783200117140799655237406239111167]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 45776823341429831478842372341489419109179204516079198434505508442701874231572002826117469163922670307937411350430474267795126890829208254176223028552316600930484851016630622004976481255659976451450855235832789382746470674645653340671737392561079691808918823624614523080975088338491765113615432462799283943065677116146134018623438292092009176881024839626131838518463905802845319665161445185361752103028381529631729951731261973190747808178648792414113990912189981140068846843450966709783225862172393479029937195594624068008710540834119362419623647068141138766263331115126602027430418622753025408833066327485608075303833409506326256794982300529276615070572689008761566483687852184870586245672846414248766972309499686743530870050472535068705520625930375744996065595406074030546652920083104041075751016526763039573836074433144277999717898832946978673627085529930364727030250164742927391611693347672587833175377538116016133418425224746633879521406101730401893977194581989691259488893427351600957755730592606976395900414783761483350831235443611213085987532199624261264224207071095349973019814307187048359231190470490237854553922480910378306636794883514768815945114386847142860819268844512919888416828422054045051228831824145367376817643239591459868007172335940880113906862996109001107017709949122633856914627917032596344377748147346372931784773609578912748271683625629335234697139989181250083107782962904960063015157018600409329609996358397122557451563501987532565525612282830630966636461935963713100327360781901757906746502635352613374113066081930703995586320202590026095579942802858770585919451413500836787340491972586783707870856981019397070613327240459939570184257533205170655719031941744427495717421258206182124388694050583451012683942212479884011011474547639414183823510679953029551029092340894042749713841145118682910532827955452236748999251190733619755576273664278185035953574653902800219605068410347655264055472574393788459469693806354443932264052845051487125463011454985327525548904256302453475797049406578787018766799463137171154491825256568227909177406381841689745423901883531962291815096230312227591906108737056072831298238310008212866527634221665494343466533902319986549336589934515889525442563336224301739530974936794225414152595675327451264390480247565114913818012355649856401716920108767344038329091023585761076858029162833720944381930062318512932401022503972466466029819914601386454226110991402584113291604126671176369821392726280773249275912782044346000645981646494467373744949693849691538243396064956357754697639335597979918844365453687157446354819465319476624016105813836268069414481614838577016659511773949376883729789702930308277624126543935571518653684760683020415008010409186070618678805847231214352967091959854897847271531289638262484463019448930689701188247432225998714435241498983087655747163782284962616994605389820055951116196593318422938026271679144916939792128453553558374972591132607260066255061018792389741010298063063426968714707814922272577475812027341932266636282750177404585251061807697969338315866699323857240398705935134679334913326298229272904155338803194311733079424831278075182067830302848979169433424610160044278936729482312004917825011121122553665892332410967875153492262092887763116086508291359878476584209788456084086666625407049615871913054522436107054140173825762856212124623608044922440493296839102030863484271575916636597996554806210997548937179436965380603221134330748395709435391997233298807369350457300372237905100276241903100925049364064018380913787727343514824460481284831878652135361968434415873691891974716009878293955081623580249407991811907040687786544842763350262172549963270687612985726632770978952017227453268258636)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [3060849019356044176085835018121368724686873175243097780177362324082248167214299150,51629064439226775436012134581124098081097743176373298571163713,7258473613045596479436136833826240030511427617258768316485,165508683494020462136343461355526830151,3783299521305050683868794796104,24339891873029890508270741239019594,19797771156020980372297468034070876,2317687327707719158852453022045,297431321127621364546648529,301058540389441356652198355,19797533476369583633666135802919380,2436561008569273250905637698006,6302376030178915915004013328962954431862514506730935597566,25151356648453666738968737533442559]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 107383316038095084979245348453312303729591108189870655184952076669087351064277396278948696930344331124542522212451465953024999007870513340620700741466901287634624435401462997313331557858897775789664863193631430800550036461161341082798934577464590143823213359149736682934043637399829171320915580532086565892566460023404823522158034267852032394876671441272656956077114771692158979578676470316625588511691991799184882424509938301133086784386324026109786231109601068023911309641410356538925877535288736424364093153591359448496855479895033771549552777428445397276214138042066871264795777257078697053481485798033102986297178652618300732100004716687828285870484687388098285750590188115262887715162794045818680449559912310869798029788463822758249796323519610353640849858334935090079774517795892372798135374182971646528019580400468520776395892832228585190658744138814945899144771728461724086007517432526382987850808871954834584395761705974403996887666329402155584376744294268881556993760318852815084500351355616371506763573409544869288926034328668394860855443921097984197882927681523260288858636223939353916708452533988163617545690369578631868670280448411517318144231244027057888407863352342476470849580753750481674961397115857824587371662759234878186479484646854007392018664632197630575860503356537469490299930116936470275247657689805427816870370347591175562444025826571945806323975744042588700961523990377187746807398781751825134571804710074455947558163733456004177844052662776332747028866802433000908110278992687834894185330918990355342212528695029880979055673247015615430002604672728147147507284563674634355918990919436337076029585216626239585513828652886183409045518579271455948579437136510050017581850618922567337536441674671628770251446222037936109055942216604607475464414520618434416639703368972902742542083481857141146964489215855102394763787617926283813093794103512778495712033742756489677701586396733534587611292713107238694189156453367564598878452205186222521962565199490364070966483901179141948157828207060417422823742636529017552647069917046797037307139142788831990104798812460676050016648670315523626539229213039545409134871128375976825381638321734630597635627842885848070090289498205439950694721084477024377545219908624127622747477444970513439906449173378643089267187632427503051973182535235382145122345105828101835611044828842218677855640686128049747131142232398048162980417161412977300139009973361341403209126550473157829048023055346660044849199947414577010816979794410642480307030907396674678595297325473180163244902007064302022009254832594294940014902646376366573205646285878923893548785978535844327800559322519135407722403889588734364748415830912022599402823799956553903066042796511098966657520181628303332811127781487432750551136906888946781318073207374486445418429431681159851017676)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [3070215825937757376390993590784,24339961177118580614623372737952257,696982703330590918345087158075689385376259,18821509669713148942281523145144010051617524163987757443533534480514868562162871089727,33945864616762796948035,2525689065358411654156267829828,51629064424252958091139634218489866383087881277133949808589381,15578128664358026624839021598554694,1238086333625758402057611098695,3070233959382329738054484146760,1862087913304042560185091045961,30831778362528642248748757804825162,33507134947786305012396238086388300,3464771155511095906671142694450114270694986983411634414713423453403725,8564166795415375366983967782589738703681141327,64474454428919628852693996208845961808,11240904201946239534567874542024647281946835537,21371462704820575824244101832777069189833060151086220148242750911533219168045388053074,304677642777650522117651027,301056917940763960295832149,291380788206617160766241366,99061643863,153552027870888401300798040,127616273427145655672845688442488142453,605584246746197078994593355944921733836165854824985728014264449659,2387036148129485328607315802748,109625290238385477457649492281969434623558860061312,3070244839714706269717056502401,3070159005391055660314035796610,127614163670274521694351237299176618628,499301269460948690666633861,84575241884386138639855696992425690012784971163094594630761096,3783299521305122719464814525066,19797741455132477205904000393689742,85080734004733910303086432145050843792,19554580340197813196761967642098324,19311171596153290128352622249687703,1328619227943672996296959893883611592538779,2416739461273485542542307080861,33945864616762796948128,298640689542953398819928788,249914985616125778837641376060657122005,2446464529326170044689982733017,270827720044578493034314458,11330085396690103172306927418455754995567737603,10884054157173983929105442677552309715316259590,7356553321449363684415541616944503482122546263335631403784,1904778086533587860372030978834059239551871713383141778485596690265101911815273241,850126277130914881896612023194734628237969880559205148,361497155416667617337948957,15603927256252980763486076121412009497851327385243219620959983629929076254106993998648,189495756999384963641964122616846202355650218123398337714711072830520594558047360845134662,51629064433239366685145884949375561048691884794050325091629920,276872350151616307126090594,1306842482686674560739539740471879649377125,180778902095102863249432230046055283559,36750364191117461699433,256944842139579890513477907164969128754063107885975688992141782783878030867310,164179455012915898329297010299433401200,232140471296223759107636081,2446464529326170044689982208882,81091264709727376477944521111415110518,127616111039120646293735596204761299831,282920816586847323932343161,422945295837096896269621453024521306426898377956240162430577982330,1328622551013761502254774802631643683797884,127617814662461921284809495135828818815,253907698650631608804507435111357594497,2416750342048872217334233086859,23041778044314926414897535674629014,57422857576380110752263989514656475259858727877408017553221264185552278825152442516203766403071329203606755294106,3070233959825051595821902576540,2466271569954862256273999838111,422945697694216595080898355689895292669478782868153341036838271947,1556449671726761660021141437927763336966030370592192027707225033111100738448882393580735052765,1904778086533641791787111057438636227804899198026728597383571840107817655390190567,15603927259877557924794463295070631247037102142511612638563302803573845421439574785023]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 95424095745294153094723206378699670028970480031234898301988187757007298387747730071451027838077111441106094457617368452692457795507542176127317390581982104602009781311380624242231755842566993359672050311726972426866949163080269125378686077444128823057428407773821104511112520083629346406208733673344677357666944092467350631036157401137657425327139405960819803686877204466925460648867237324842296907738424626487696648391907051189375270204498439234769993309912919777859148396959167985024031145239168331882797984810734006911531060777967253093191561403280277230214009234476206175377057675327644259877629597880468270113202547839888343927775733532091479289760653344923486444961498925496317744744807237535313237709639234012112940430466809553561513902145856330118035205012739690157612056023268840811739274896381410314735098167496731755261881985668021902634503039237836220659691040717587578036857502660140032913471427850585644398009486539841559901159262905464531063890620580444313472528751972959120581945644410110939474239841553676112474414701250999113431307571992584355507115434419491759667819163757174529950203024367608601366799558538465685973894853626604975273146345608713059881882174510937633717197462808932261504743017729493024429026163201401520439733952715568455732619699046069069464644934953308237761542116507684814103263251841015703405598531001389797824934793514803071913484638709179070085566819776703037045556558237512997866617365132966366265851166616280026795061214544442276029716411007356697726811484152289025826458675881552696886900940889295743022544247326263325265887103034995838421864158915385104888020294097843568703358899530322949833530194257196780600584410749057835325224406992023378004498422191782648505633412407415885401481595108487892256062496881076581046606871343653636735264407742546090316111167063650511207509769646713779846037805312765329841665697393847001282998002519829710565805533162994561813293223816642125571175712991805651393500737408586666441693858607482051846054524195353755387440266064723789245790188523489742710881888041859149178955734356158081457844858255685978596723728444667417128916703702054258282708506377599944535236417074169052863081914999053768899475399675271350114892466059625542482687073404348732992234747074232619006331479835479364289600220232907757987283118981638478436179589437562480365762961914916733462311705533626263489072220099576986668036841194128985419549961920414555463095959296875793770237499950013693697700671121618614595803204437281871474648606643826368788282182816039872865531886891400926882672614831489817316486626241965181535147976462663269196690190192334822214950286681686226109212374355971373254432140152408882930992624388597187547726537299880294071133148244698362172082078080183053763498328302578888747447248585376282940088709181024973609437147294898747351305560168615360995169001752743627417210015611172072705768851116187727581382565349201616885065647673422150076734625478186243612373108930658743340490759778858265126577860288270837511019639169577502092214001716642853562171361853006451100036406826262562413977729961864361719674619102621292623546739256647238420)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [51629113488063549203949881555785064284430123760364996671585339,20852832867764610695612968948743229,1556451664237289712627877739443825472649164507871743771872305305238395734866946957318153878680,51629113488063549204145890845352851283457266312208225141702023,93912721102680553042976118666373139335839889669512,8564477174141454544058284523454543496356478347,1904776276398068940855233509211703781301855891401342060370443755485653454161755569,422945697694219589332556243338837207453912096099171048020683570687]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1336646160669593150809283495603075175862872434917835471632719277730857480083803739731753570478469826400897291845101515959613466554691568383486057093616665924549165512988352698193685938940880692772236923604748671057943720845627571426784290046119155977217013201750438001885376446863131516282101167450937377460303145771916225763570601359998344118512205594461767269867710101071460498125662049306001306509574511006851726855674883863977382696442719031735696959045417320766607219144094512158917560993793461992423432105412555866668433243799208503080566363440448468836208398953968722986290162808232755681843032605759487856939868669526187594926232221591414678490808690990407122843562980896482284738960877017186981237974389175360543101661580921125438612199015577283128025006720218499143404191607947241747810126787933435227115292662725177093289503617464926530868526365133382325637447466500019653020510907341947132158453051892442330493386614189736698487562203932945514991974921998977107931159077654072981619066823706340861122587385044011405317565804341122897644210417977789366733229052753226526718084040948949501194195966625442929641730679055259673578213152727374807375985287565800835705057879257269029587194619223537218424387007953443569652548357029750960176367574243688161786264068116043255134019678937899184793488741379802120029054109302448500815371584299621041570447203998565578910439175507620284155775524467446486342978973550429667423963780027426920249709674395377500748523431819289358564480853596945244446441376444183330170702973380003924582515090890180265540750094378376630072024379652990519013704016028373999398316488089710609804743113204509516407751987048439199736152406405249392110811389478188501633956704489033665174211455814900673389947112399627098512841678606712520712845316257949119419388075923360089716528865377819199379829637019866706988349813963511079977089761683168542890061821727982946443585938414078216887334440986681044645333253576667710533731090641331801728021720952333493575229575527684616996114705291853769097613550472805989037537060015117996530731998898081229076192693860510919041226009840780507928568328813307842612546144064316320171341467743093343779267656930796571479042527167038732505418911563802075105914157351784838713868662703450182369838811352435423470577096775337182462113715726736479134977726684142911481304006223587141096322444032357180458358233288497419681076631536493663425607685182858252465486705086855531870478638590770599968605877725950379107307560039815989280738898205933284707768350457648346367780605937563191320843876760840438425992297652600427133592581394904447802664092931631151372896615103788462210541369748269626772087837998072864371305694383491359068431747680651701360015394024613316607834302732888918459488693223910541933859052)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [165508683375174590849780539293373054469,1017742977760587900297166145249757442881297972988395015,6302382017585882471185288275852668980032974091841430273666,104176394117519553402417274860120112355752428573463315491282240069654385867160115496679624741009276547,2588363884236639939532600448763585185827443867781717259747497702211216,34536232493511633550993,2466254643222392087803586428562,2416730997464690779610332053139,232140471224124361615490709,166173459780896683451999504693614788247,1045415228786770024964078385263516754460312,291386101481450489127517850,2278081712621916259063003365019,1344958098549119567596820428321615413001884,20284846164660239679069400882593437,2317700629729882789383269007006,2971186667128732985179490139807,2466254644403037800105506782881,127613189946229520045777292095541132963,3644650234838872560057064111783,1101551327785593688363608201790915076227874109570956970,34805427035030336991898036299480747,301056475002731210129555117,19797899911457358160626569618800302,15577940457572337426820509152198321,232140618005263095088594610,696981374102783342633197795423546388790963,1355847134209301477087365042791175130463929,930941472650160633876117349025065711074173858134408898,37635807906655520177859,1328614574915491267409345690714395243462342,295013469470373315278421704,89162350121431196292600107611692528535012961697488,162185370066125327062785836501350498004,8564498919646283382766630910420094710625779413,28337477783860356857558,11151728446399520941594979980969392207455862494,2466271571725911845522662112992,3070233958939589835101693492962,2525689059306906763283541835491,422945295886136745903598812280889889109073538241806306683829272470,25557103902333738253865460967063454,51629064424240900256611291159179858351837964546873913571721122,127614163769315770942235457518901411767,34677838414138686088950771944319041677244658232244910644345850918253543407,28383378332833783405974880732204775165702397670460714619507190249164816377,28383378339417005808925963761764800185303160736826258391384354703721545727]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 2046171492434084454556784058747713575996520845400195236209423155555089428672079401153651995596522592962902970981733795121271489882130951579400834750208854368390696024572960421760186457189118001331939781108243150841890821184621554935455763752431554845570263666157473366733821642317801810974636545423959642752374070778533207863017938162321763640397438846244083054201762656237387617313277808323962037128225544788865350817590383422473712921197768794349785785337328139891770341715624306078180610237541799362850743806708407904307220532189746126784500669061011987575538158562128529523013924112360511952163506663416778854870804694477235054118375596149416409557447612532257955841586010737313689941442767617288232490254249067764921282634282646721083648265918277760382765867510318065359480435822550652039978382067466767607355929245255755825647757776547525031672711614275416789062615943005888119350076079938288532864329509477295805720468534673386587575926365126437801157189103974118262983369181899957285603929993653193945001165787651676081707993034024523436696960771796842385394232848322778375928905210954943805210590115316160004188630220428870003028512400916880595863617931636512467387719850683217684256555452102239606037155363508919768630904383714571080424154626088533160705599538434365322621908560001586662338412132494852583572648385799621252224607166411682089171586502148891627551041937217153567116030157289004226131819215477575415029854559823297341244142939246066961421844566519665808992038522130124272228444715886975645531417126236516419446357769200470163274885075000613847453340530461093804464722815777137920720181172705465338524511355532138692268466054053654920464903698768414910537388710903906018518607104098994092796436761063393011885277519269678620036601281498074953811299498621349316927324617729486931924345511200003760098439394536600279657692942401931936559411489101086354589115310589879115743625885902862413730187096864255947791195445147267011103886658135955342424384208510767365572407487649041244739901001439841416302646441677443151605775768355446229397061362259435976939643308928330377628133170417881005674224166553538353273705074791889127770137588590354077544917142804790419495325065170823258263172270231515003218062211075096632194219443465482307230053130983327676775489003895140355090419407681583689252378184789762523468807332329440905351429593941410862131152898185854069229034097155036551856850215572696977248323229290517039153514319043872453950841824217144117772947258356581829034838073025333919335859957478374959998902256388382338152056643649995938235330502426045796879311233127757419587273078488690971935370857960850052137330348993101422535528947742189846841791226241719627157862773437385526037852680718249476802748382992011959842671677297502213403905131799270025013647170341668142808770705749107056093268480057114728233384578173623527339939391195390356628048591550424573049579937457877962816766852558464744222957)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [165508683355353040012019744403374489642,1361294976367129029654307263721905242259592,422945295763381454902159697176001480747895026520442868702685085868,301056917940763960295833774,267797589739626533891578716973254228391484735440974357612920931308512455082163,1901694740268315196471377936565,28383378332834185238565663018238543535387063861225309470581421684315570358,15701080448952187659111925347912136609642758330,301056475002685020172206267,277154422952948692408208216586257219774,127616111029211080317120609160298709183,93181836479575151071495873584170143083759627419845,3783299521304600310704133357766,7356553321449363542847442666971148205112353204852163494090,60264884809313187302666780052942301495111488135149669784830155,36011954022607177498833,162185370026511246986083097235909132498,4708347156248041986338362677350208760436209381671340851424,236613050211150799668782724491414487265,1355847135183045349683742731937850528383207,19797533475160657814014123232870632,83083889986636094340876362341111611627,295010074909019641142427886,270832296386564773354946799,31141382964436661780720,304685909207006681147392242,291386101679666081696858367,162183098188616975388143654111007883523,642511601512920429697062198036067888283909,83084620153357647284619331858663784712,1219687657563895478095173837044208116744458,9456506967462469570472675858800742197036499213,127614488327484718076012353224356020494,24015492190628864679039905976959247,162184071793820941010116706114607104273,6302367049616729882406757532205212172652418784450305868055,19797899936845538314360953184993563,301056475146855194298433820,162184964378319172772461361541666586910,278086146560290307428073759,1128489725964915008559613955684826823866084353456783664,1143455502731183456435861761287048111644763196685435203,15416493386689754228425211498807620,167502525477797944032098395521333772613,2317695794469416295812518920518,20203696656335105760633734359826762,19797533475160657814029516395659596,2545509406827522804463423209806,165508683375158871714712225966865793360,23042055352555132662802367977931089,1355847135183015624615099445338780528034142,32026826679974988857768,166172485690398457189837073250744975807,422945295886136759422934977954852522968974449356258247432869954027,23042055352555133149195526585762285,310722272109935036528083440,3525793483219644803374728200689,2139948092096218569611110345890239391646196,85080734083962072817891212690069275125,162184477570773288781391506868415775223,89162127092199144363103207160990610260553107522044,127614163670260012812997849763612901885,78950149571843963343178553471134909209783765702623234609824255]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 4415747387182379869192986291227477184360227604532015403784684189612515044872554765009067585555975793173707437825245781026460337067764275155643169362635617834597116560217327686603301375690679982233638932152210572975687807665063589980675875428180749477394856485003894893398771882444884163746293530653609016280337412175688517921472732379851645941763907053191016702442144580296034460455435751570802456515212863464300905659715169329276518038327655763198829237734137486664330965992105696003859926418482635027339142071736504052007527794495819120957502424235764373038127219625521109506180456813039474926096722982715742047760573779814917830478628850450018159562935842834932819168028095607005482130786999547093485908847729585086864610843762644537795920900873532870251759140619034649107188690239542880348967248468031004599408396389848034285104987259556819701909950761176129705587584348477533834695860429379864941658708297133575745807979843697699356901226568379236025461611259461000699935571030616225470717264146452924445918349249145898751046168502321967515642663334067915558214321844290737485094623929430874108504017404477353486553023120620371927834059845782591303192628094348023605258199073594362078844055054883522298238970357245265320595837520001552977039435890308760090044223864488677327381834444130930966511478093016430645939797434028522497184999868418789690531851689297837664000522986735222122294242505506881288448652340234021098500300192925167159243909837892190760603111680620440703321836427321277396056683685637078722527724228955501360863435803970953045990441223747124489922318701464940826376082273729957151775214900714399672057226420214709517778746778841162858263166647443515954800285344679739047408162035173247306686886850780387176152905754438151986261877779973389953491074232237177493369401783519209145485178555032474826852792066313599381617961362146765136580369409833969357854955117108724162608542015622242468405587567925487156647602731701911901370149263666699154260546424627464747011900433066555116450434453857039595866518959928205603764406522064730851226185568045037031231407970483047321696107148864269499864781817823260495330471564947437914314305977712899754208156666677553659540731132878872688678253604298653213077488787376470268336899487434972651059574437616221275466413834681945134454184228747347459975233170148874082747429590423475571575070463565791680831311144432186476451639893763937786666360925878175845929881869736692657648356121285671568314635604713696373978489951421209255810309391091767111750936522609022417426274429527344640757525140235032452467778929387917370566448325787669005117624891523010996530139658807477289257593865439318089346308853484935616422245660132806552075267113485496849657005838240156200926352744733277696656219799037562778466473280260507839017571992630621632226784350729527593106143647110264349307503139128001465943380476814229630027778708390517039603811849400862917833333685573228295103712211090276853300630302490499958735503293014734928098497105511518708262997092045300335172497)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [16949611783395188794495026658153098056706212355,459410703171459715525689863,6302376030178915648215991441779191990685890169876855570952,2292225108767660804200202050021423756132876,281713513864487812422713869,5709671394050609829240537422749369347101999639,10385792183277394244725372342649368,2416739461568921667099473134105,19797899911457505734579183186625052,165508683375167337294862851518324818462,165508683375175800808833994832396435999,19797899945311118176718737043898914,422945295935191587989825145388580271041361551237678563136103170598,27720770246914103046356303192565953261027005602312619180292971439301378605,280462349499966223301827226487719812639141900372251088518670948991979630674479,769333742381089168845860385235921506351547261102506544,25475914766627096899858909533487674,1045471064151890058146764542398777581683262,680643165433878291637018535608583059194434,315962388212480461368368790680750067383738548601570707459157934662,76535132567302225687770124190040975130814080684187919107768917,3763492480381408793662777606743,15577900838656557824017485021889112,25151356591633120091309050243629658,1219692976910381904526365135290474091561564,83085512609118574784699723400453341789,10304702158945668765415752420278878,696982703574187849833224090367023396143713,1238086333625290016694536684131,257529537037775644066333284,2069087617286188334804001841926152723022438,310731571484877536777749095,307095495732091390424760938,85080896432379053391773967959612080749,1388515571878800519791148287559465268494959,422945295886142751215700036359645886908090106002548701109657977460,1267801728500530117955602399861,85080734083962077393206224299293131384,33832327020623619624570008632214148,8564509849893042432369527083070680216254628489,85080896432389933723465926091082089099,162184964348589266507362880291885564565,162184639830051322787620959093286912662,2317695794469326177630551032475,1901694739825431200318865031836,310731423965038532850401950,299847992139132936864187039,304684285785520988621423264,37192905966452840252065,232139881090491981160170146,281713662087026933195391651,310728914865500546450604709,310731128745075759459648167,232139880982352813545145000,232139880567951265929511593,286549217142820971910415018,232139881000296830157079211,232139881108383221213971116,301056917940715560309375661,308311357635548745169912494,308311358410205264472982191,310731571052531972550181553,310730685608816434491703987,272039155828466208938672820,167502525418376822147102688461461045941,37192905946661630952118,167503093424880927536002419434557194935,156199868277198174367297362387844219576,11240925961405122593558182291650970326756410041,307100218206544116047692474,304684285785505571028779707,275663423106890615898817212,20203696699860567391509100359107261,1219707599878847303101099402192805789975230,156864482255269082794244136127687967424,307095494705145344212091585,37192905966481296638658,232130434375680703805571779,11240904197958393258210020288417544820120535749,2218655755032849429157904401094,307104350277216626987254471,158193710241150478647634503799429022408,754365042254652460246615996019052315536574943866569418,2495973667679122206547114377931,1285044472783718498385906597838991338259148,162184639830051325887412729750126346957,11330020038548739052325535355869743740246868686,304685908342177009932190415,167502525418376822147102688461461045969,286549217611371267902948053,2545509406826657974792208007894,1355847134452848878883639580292643165323991,167502525398566148541980957292096832216,422945295763381456729081465122716439277019694681055161789801480921,1904778991159352433354700015816774241161085501520829433426079281945482815748358874,3464767863899232333200356669022498896052755750013114611247594322445019,11240817081016917921086887577441036410641859292,162184639830041654480621563963454276317,232516635302552953665831112632973153305078785502839256378849671599741597434595,281713514260855157166195429,308308849310788272138175206,232135010050949497161695975,1328614574590972718588245591897030254412526,162184639830041651381370361614226703122,6302385010741101811512916158560048860390853891675791475631,11151712112845908795969853706225105007651341233,24340129601038615233457583826256823,15166140162147820811601068781915054640019456955,23131806274338984819588862799492054181656430967584591160161637494311559059714178204615,1904776276398068954019471374532199445274540120054985168099795459038853035742643146,605616389332385689380669077388556503867588136072672991882597155795,2265164022562703782776309435332247061054420,1350368047972203151947778730975510608004054,574749408855603632810673774358149869100310740128285658,11240931427193643156829908776711808319977440220,72022436120758452278448424666744628919315724697086339780836721620074121833540208578654104738118935278400756341500525072570946386996097138873303613359084,173702270331174871010747894645166598993870679966582890881129339061462947906558,196734181740043683186037380152937923583]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 40793371533999734028501636871388958797945332794362428775869975374620206119250651751566859599075518638013233020490163107812553282495906666697473021071264994526296590977290806452916827694170301196528591003009824936172599178184773868887243998772050065558518142406803909724581337936232400878665617103156802171219663014175252799647046171197958956117344304546093445779910138303189857487861210272373260335377313075395342930663880714387799228310576697026559222260251087391888026366808041802827288892318146487782174135723262274380918965124329913967408622753739978129336842235018323292167204187236247072830313875747086036917122482110714918610058587745602527583391702410492466048303323915928803310901151879320351650998715229239323864042834873044458427673244673171160779975578882423899366876075481411038965263278203714425363491767862611805995581783972334097867116188558392211140798535796729120860026203185319098200619738080628897492960121939892923466349069552790583004542889814634403977771786582335810633990276965072177897432623559342478344572828449266297908954185407555552780741090283363725907807468181909076490941406791191992160485326580956453739268158487287502744467668346858282750557775046909678578509102096332623628318568038215757878066854218691282370945176696847516395320661265975851920926996987498781763088618803787107419285032191837580788113203137394440441964740649945026952836653095300082657477210785197683391255299887424270906417144377273052448851056965237358271280017737072484162847003513408640653255095724018384933651142448501030619900098172457643968411496681292588972561799740509185107012157956075259707529609847348288662746940203535209041271957388299368552713786070940930790607146182266290332879899989968295962787161398938921632571406965771391421804104687845251080241943492986133432682657784794714367510156809155290435935207481401753729915067502598506329697846076787104655376850107055243393701668786364718170881742210363359923132649494238992497618043051183317418826328169327091075244918104045191563002586584658851869799969315142885739449036445070267299565831850822982410243287814289850934017161380159097896664308224311386679341818076319653583629258834533598756530942611664545302080686979252723057019634268202599270690213733843963288553315972506903475137063086865301933234322962253395651287396752461407298728943268806104153424382012780586077521556212148307178020748386831530383943868905894588756098015740143560233127869562552215054456662665146439510169738799281376162155431140867314340131825243634359258321911372143408260100891896284038477762736175785011519070641877006416455435070996445131506447219691686105329714624663358124126415480240570008113987729350520238741815265723828466971750789044028707618850116169558148333385781540161336323233646779195653874927592429777271594826448978277053161977529514975507342270081165432207990580124133678193328102257297627040444159722312554355326633669978629377570887983662395397150793404884465216045961391124054130866306313213162390563261374970468554311087920980319711311758582933073620365179463534624512192443427547916031780354710376825535032535912481072791255117328673351367894683689710379977594381673148569425034962469145246508868860951494382838231945502008948127102524213214179998000409558409350962800435395584051883789286762802135784758896104027157825108)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [227993286028271625193886859015030502819401460529886885874931352527885759038808,162184964348592895055781237046336570714,769334107756482133457238534388807555314163046897599923,93912854950742447931791813279883734671802604897717,3525793483219680904740319937975,162184964378319172034213272031303058874,162183098000440417124458964003361670589,91354825628435678941967628132772725174660111549887,295011108070923909943051712,1328619228187190665770298213200332681397699,1361292982525135342608057955099587144336837,478750268451299541000472006,489629125502706849055000007,2466273990020326947151823029704,165508926912646267194763944445656188363,2773092081736095763897082103245,2931567749578026538715784070607,24340010744287881575528233089517008,271408912770748737635974336311756975280841047743426852162220078415980406523349,315962589128784828688865958105891157945859572721214317575535379946,22717140643576434645281518821983724,422945295886079883259840905164302934770426444250726396278210348530,121360955730709903695233654113549285452076376045971623534409553574144699290473646730659327]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 9419383159638752227818738022535402456619726367024720626614993107536403572898033829949573106095613037586892983430899010730963539013066654493243625503183861093449508358901707332639866138417930122912071942124497871673317034530251825328288760228281285239265230020895320846631742465351550522657226275413942964230201809739125508594703233598503566154656908859797269314528187024147623157334169623066327263971867518346318595489108690254801716032245660646257937324674930522740840861271060173664757208691999460069726956762056604205740855269460068052741855639472724742971467291311180616507409632182943344064644150558649209718018536216349021293115422213452669501546881242796350080900933105959268037418527798317443742985897354235088943520297012454070834206397961814043106796729274408184021236215104820275203030593049548303344877453616716789966267674506051660768111529522558061560489046874860104352508143272390375370456667765597670735650253417804704109489589474549900264946087610934687204499176069387911505374579744619737213924320734326708414177277178812747756881798890095563866232819520277260186737464248510407960679136594699684947102223816253139195577030289298246182250645375261095921148799847195697230702375459708865965601735367816272187922486713398217342465539072619660724364391681975609162276668680851409978803248982377416981347104234937384462888445167818922387790761141695480425844858096772087280044972369113046862677897177063429186616029412629596468534751437110909818796967534470198461942874020192061490522998286671717932283907427650636167777354146850588828877580323191780552799547329160504112930215921373825507237197529772032743292020712804494879632677952893244714070985977167830714051329615723180094581877921042310381044023800688239908458374382241567581623898847265396666971726491944252076253636330548269984298759541251765426314993455719468598956968308259583534009162426457374266305784068894827223133539743469384048154427850296979610757976625092543658926979290274843073611344555508975564756845439270748453276017321076377954704185647717460132727256396475272275619851109842453520257156300545724169121507514011910109681053223633362912067170894754293200439212059125253734802224541530262967970375056746317597443399615082393480928488360640604258388092726173408242974079831974700045153436394807262278516482385365266049143551524862927131056860941247860097765339007624153322140957511196390603542423745254547238299714604121840182598994634788362975127040697030402004599292642222606166636264116684314144591428638864033737387567083536900932363710195490777402620554273737069856362163523724918200100688989307035165968268756207509727266940422956766985085056499962668432496760013472027535228788348313364727569893689494663330900362247140372529556703814469614360658578863309321282052232391996146723902365373030764641)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [499305107032317927720142747,6302376030178915827891727397202684802069527278353881417712,33832327020623619624602995055183857,45802442470853056332777869166583789163377956319877551990228991]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 2407483524210718975936630551977256098338867638821213795754094846007105774551263751983692031159583634809667782386455102691102759178625476186648493407837839326456527563736878316725481629564775426291532208369934980972861095589485771981818483491701257880487099933967255458288691354066148834902580305453079166973796450118738299281316883734211744627629025094053909609186818637404667340355802976376802005282229909414569411247228068695085348574365019451246379716597548861462446302228603991419256371507942292907372048204536742273537745266155418412740408843803277035435142319453394170638640498444993537007114558157979787881822391433361278901493852860988138931029660814761000261014613781647754456831738555078476553901238043747711330499515664750131165730501911824725514032196412656646437465291964618199637973525557565361954867417323580894670709558816194995416799871486022404278528849954832587534122145396961851768425344850710761254384022284518677773664098254355078658578536252510013228172425210868125836864401260701993245484271915254731974419518765270051510357781323120034883985348148718366772275172521442268777344186625479229518020292797185667038124206901028208749243638234453448311008154966417633213033274419478229564835229849403615586428105797519483626287663014366680045917866093709154084463043239722921136379877037641257171303393547405549197832758041045279303986439647487479735601178708170931612903681469388857686987277131693523577486249641384128630535460728169598087028481955699658829507975580323798002326013495681429603522754257728846267202835187518807250445313042061851878816599048091732247990875058318326715067821677618846141812227195304128715292684031294005887296369286737363015234623931174629827611838954216680991699962375557979880793611023829719761400261050918501623458208135428884446087449181757002267737685027698097038255290113573006978246077511357432064659859600354193952966867706391922351731790292448778435665022403591990785782507502449862467690035935012716898020922942744504793600950239160760310930728792290118575411717308200932788424042815669666916617809143312195095214478307745280157369203732132407142845342405040666543212843783655679334376388580555917456559947887321113119255076847129264708917074330188994661021657408633113824473259218417974799540280283310662603146256126977991471454224886341957593264365727023311613432587694279206820878541864561995085494142723593136974765644876925274208788871720218913495946722439613151963287088622394878171200574526969607225280037404538425213058884637993336134456329587204260091172252231583948610406977411402641646180334737804388835616335788549981136772980762234245470571034414974256181488242941546059268970876353955326982616363253153104082097070158225372437436606221757682051374002232125225835872807260181891780)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [3464767862894430137983045102758283112685214751210049671341374794811598,1339513580597145970206311195424099762456783,51629064424250400463301528394135604277568059775933424690186454,75109819798906501370605069948630649126,93912721129937705813225021916667890579539850348976,277154422952952320513886767148967283121,33832327020620519869034866662001074,11240719056433511276602381581641053605067147700,50021979260426065693304784183902845642553547310227478034794960,89893234750010361666028666680383597734814069836249,7258473613045596479436136833826240030216261693282859502042,3464767863899232333199991293613166169673672434239385334966286277200354,15603927260781852135890675993398087828778630151950789074099613363530978520846838974975]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 121559482396411561159322017407254526927951721383744211712354607024972907623935077964626730364269769828582900725546489578629260408090233526409030343953615715097182431033555580937377754283635357549292510567872240381440433973038801659980918525143644085911337614797449746182039530983613079108097777349133143356936817588156513704100459848533577425519142246029411692451723435891938615945987274451547309976598317473024402601181959396738108705789887993693666379080651998711499163811899497707497944463923942585505700562279568378547671504554069387615562464855162509411942170247452140828946195102918066105122442690388101786974426708563067017563453103895728348980071260384010136969292971186800081533161987629114719338206147647401851185066408677752453174849923251024799891537049784355446486647569461381546316903348270871316247010014007834079261085320899240565263270369741015243825571869368178038103164944822072110470432803009173660037095086720720316511855195309781101157497363105724872041242369267981687773587868519127977217398630188408392829204794982471071895377540118972158860418439573291854788499778058856947830438884898272523198891873411341494328191217127938326996462647983324769173809170071436464676434060215010596850378819179381499120756484715338598371396721478806209783876000175103640924252914711097741831939300470096031175370469442134459319902881599820273151110720725183122836100622940112648621195415703152295455996129267639905170905434085347462372562525709795566275617819702941372987142136380967247317145965019444376004593548817393656499551376446797622985638104374480047086083158212567599989528144871683384907413904685468982396155432149935074832502453244751268475108755472413601794840237399163788011070093977457065393132405364574341019689953400606660025858108156954635864336261955354558592550515921855032215845585797832093794661881585513587013644089615824704550271575660520529530375181650837276307259697234907371300824755212504613593465399227105121798191145957628027758537774393591292124933900928588740396649293372568175788473392317050541114701570071717030825184059918629526680706592174807944265274618705863154456017135002958803791253709419475363388228762415081869980086881234766144806704828807119230103224470191728906307149961892989662045838740553366857170072796046495701694727380302052676092252403416777480492639994446440406573184871317448171782800407894768190330541486452703501030179562308377943107597271455083611309439176457111891394718733259971194144920306343121932425060021187949746188857526931088037224505540535511570083744644074612979805817126101422295606931464560466884770458635646252726649689379126481020374736112337562026663444228646260536781756266813768453586210872763962672334416784265238926129228920365082709537862712477662469895406825059538055398493873937231887805852746722175275773109495990522)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [6866154746179134665927277275594937763164925948435664292489,93912721129937703135847917818887738391896305617798,769333742381100057881601855266751890842508172748311431,3464772801015628713953841401401652614821136708372016427268263627377563,127617571531085359794215081585618635676,38633507703124390097019753507522384267074710959943269279406270014616708766455533462360546824489609286096912305151]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 192252763261501198543749848829081049123844168889364361355403351964367567573988290101190871962897740648454070182188794790710508362234011688204601467996209991692688473493822236262621497953860738251133450570906362629881564375846315982110617062367600795709668234881255495895587755405543611935468242714840350100923537009864729827977928786408806417785051788076170729193383166622877558673862340983351931440388880721501359284411671342315736025851467341627186586158236917791818032659739908348397779931516468635332494761559093021152765055278224489488363282252719524617101713710733173175152294039271086392576212214375857710959080351146353972593039446592635687935073239233522783544318445943238451623726691754909447126393754414913190786210848910527182222591851074092966779319931766501187690253233309940623589946771853350946823363671068574802106999578962116561906593552677710773706326987261179861725472235505072573691287339187085408282349944574672568323941395883171851082474667222194346146867554851857885609728222440355662358599556763281988568423855038178926984426060875352642783482691534717116135776850606156522854369952295581764147949850755787913253521005328748835112692707328388326603651548693852106166884705617640189142777371099340927661827328880374692424495737669444970205043892253378431296422607759778760351243868847508843828205157736787589601959394423162047098968670727063688139170960179705594613985168257626842418497329891411647431536754615917275422520915385997029596709645848671805692221223270718778242584439747247417932407153129519135816676368654628559689010292408643776078590925852921770739229583498660452807737070495936242544392132213048115920703647475745512961231303881835777225578851969867596597645637760094111291938276228971983583408127602729121245693064565269841292052623970764223239531891572484569365719286923321093575303804666370074371263057464480654057344644402089495737466055525625215156332919023290486144238621574716177320396604553661300261559367602463010286753434456347234087093470451569386850226792557198196613130108147418774278267970019716008654716981794772029203806428182684061585873163048141957325162661602928501865124704338936776289689149832008324280754902960223357502092839639235729846439653755973047939471113104489581672822425061164285315977115700788303035207014466419764528842736097884390942292333907302833948609388652727125016618338906689939298747342107636705493536822236254936834287149191942082298310281072076615192131313143492636091522991629630765654778624859393354819488845673855922574916375906162436753175419708108173592796279312180649075690992678416996974838995407218741195285203954730144031249170654227904402517376951441378816252246234933663143578561738703688979923953338508046537631516700231250716580891671428295032322962097917)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [232140471170096582067506258,6302376030178915648219314755226924389976406308185829199220,51629064439225677882269657670011563233650457803099643789102455,769333742381100057881601855266751890842508172748311928,19797899911457358106326082999995769,422945295886136759057559595845382140294852854906642155447761423830,3464767863899232333204011404403064056547542379891324995483523728985569,28383378341062511003867092683499059417388996816721321699077047029265780197,75295726820502931121090989227122975753966906181551036279734154683904171075632517712761761668223358802503759309661880525475636542763965809045924339207679]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 6425348018785553120822232168699687184877083525568885074561680090996671361286407050175502340369900763186135241241666634150229911855020563979569497402203657029824160407103628547618865014872223603571908257162397908568952724844359240552742284647537624248123271851315064580867050323560311962951565953329584576929371730657377824025340647829552894473060138707689759552630005360265594594367827414168287708521626424684497514365947655820383858009783744619001507888493123969864354642758852291197711573753953967146988648543362828442853551725025085034234148949283301454840727746915818924103608624355815730390842600876987092754730255033731088910425909475866439762593632254216675791952298875518730741356664977007874962251832441870361605843054630762313154884933553460286300556892524488996149305297625459420038162849623161814484587621430936090782672296488455979282989306276647199786519047003622358805660822526614499562102417132818491893974840213982823828484795371363299548028951889487241712803109393183216899279258248428441280224181283035605131106825694957723504163650704121811058166782443873303678589050701637086009136666662255457910054793144472031448979935757625151879203046631888156963111409186200560339414958224459059502238405890017736448063953192551802323780221181238154157070545227336152684761301253253894281511450357284251075606897159089338794602280224131276973691455408782560288028746539173358992615638665364567051139894817290104648362464749574782277172141162135132660675402115154529537566825742913793027462701799466270502693531181207086701568995645002118198120815712533979907574020992561630393640492179833160151421916584456793765870328410439226691373044070966270830521812693075674125599983495572902851030500833521593605363281848929907239442099361388633985461756994869602582857456859746335342148907493179185270232931152416408296661248155739924869434795667126940032839514265480832050795524988093529542574547966194809233393237097377301246665291340054568860369276832041854664019072015492939938237278441162427484880957932394980135618452107884461536007263617401186636313255451534479690938510994027657766462110118894051905276493973455841167259562792759180413531960130708360013974309655174099011434813408974896801189757552659687779367813388846752441929150917082331819770445341294173601244079735277936446124484189607684714720967827959907662105040977629300214675103136687400025164063912856681290888968759454988433231889017595932211413760692019572755815951701701332652689393649607340747157897711341411696510229482704621065113395263012108188141100339375434563356563525384216178272892862627996027791609186344227957325041108948616805683625606094176463971387830489309626328161957053880870250078119678749485932991691255313223376206576760050894501533663526207089476436156684979564968188762738147340)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [11463955216056848527325185280625944627917016995,104508518465452480920612734015632680148686273728422,4248712981639218249496684777384,11240817057755103466392471987203005883161661357,1328617898715766343064653407192881602908084,23041728536384761556603573106823094,45200453894043723525482106853141207348980047735728656205467579,162184396074659886534896756705021284284,19797533475160214785915977588953022,162184396332182851500184553888617091007,5122794709896850564105124128869085238308979437046631645955539806375888,15603927256257398514779179197679796723149413230667727480620183033077348241486944063466,33650320221073265676267,93912721102704479958206561415278918573884995194868,344690000922311139370447721108028124965977851274300059859415060110486030536703]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 15650218718545368891888047766481336518230764161675193167533753295966054996705869488566955639420423117798258787846394699305953698709372844489844161922941519200024588753526716106145749124084197040646026308365050633962191458729270922056884056194343147235115320328945325114107731754665940716276599667682024759652471126656047455087978357083907260529708995005402322913698508962674683542922521944823536307899132432840830220899926402455842275331364552311286985346307482472056857062935958683189402269253197974685407855056188696973241990126483909020862709458417678272413047355686864502349688994100909569838357556510979196542258924288959603267500743624736169974450333550545004489494627736935204290583005065717914809989547362197146783168353688189501702143606548186473715161307396814938973863663045692884857023080593997599662804522651653682333429690255090215871660488104059062341537356575144912887415588733280277923408247468123058958509339575068402670124409846324479581961197139349752327513807281638498447382949054794818439782519399520411344371982007337982098435426230789767573705880310755092848385675173446598099170165932734499506710431102279547772805890506379983397314540836713271268450303471917844150272833399830694479632121815574827336308931407868508090297141108271449351391933085892153124178793564039116052078522017887038701168743262068502847389262013783944839094134041538978279590476441508096483548189117443413968287115930094601733769290618861451094616430600825943892263454931332319932554707256720134935038056650471615006562585553757313639566241641756512484748272973989232089600323415636133630630086249541931479852933444152734393502554589914027350154912675603692017952368818325090007591980981059477300816187320855461727937983368945222764308424612595812411327197097053188283338410717905382604899734731835905779167721276360433000244351617687187373687036661931203769309975828166885448298442170981979196486885396040427377263626226294141065039331295810919157486068175434520020688628604375069801272861202049297316776870103305570868937678923324117998681052739140075801526828101965527423619903381726652326179286667163948350061140391139431572143068291422023840005157888155690155351219088970121735145563641615842807320221615042313831549606279778840686060008897091115081827587146366076830137736708525710058223699933979298038547261930537127847612880573758331713869763577152053831654709267478376603138061823691123546871023873727895097843542055249536220237985604513147389984044380010657267963837293917584343940081613917247656502983581472499151774596064543774275368110929370865011125170920813559867334919569646709240081401385990555797233807345215268783036604005378389703075073186792950444769592506073218094250943437214416802543402690385048529857345225937604630589068977335423159199913164088298980188)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [295011698492808666714132618,11463955212729559697628920292270876239592345740,153541411651711153813376285402579030157,152212184270029132565012031057438331091,3723874771756359779454902063317,62275151591065686717489914343932090946783063189706690874233047,1901701996184650253465426481368,232516635302557890179503076249271358329194417703861732803433427672613973184766,51629064424254054217367632395435090578708947000798017080971540,75532071649232427530670786448960449170429531791327425862586648,93912721102680553042976136800261856699356829110554,769333011273300654638920800956183837464511578888917275,93912721102680553042976115037826216204955567444252,769333011273159090528060334388663143498577871754940701,93912721102701821502214991583088731726752850563358,422945295763381457825475334734371390800673196763849622095934705951,51629064424240900435022711886803532059861430103522970771968288,11463955212729559697628920291262019342573687073,422945295763492217362800112365140763485763311381518005396344590640,156864482255276337972475302389176750385,93912721102693181520242389629916496341705073545523,1372146124567043428439913637485483140731188,10142403264408716156993687331852597,33832327020623619678736363153412406,628634369961124949003454839026070959138200328619950478577529442617,37044521275773773959482,36454928037952054382907,36454639807575902671164,232141947360030813906293053,310727143239333995910025534,288961608239590436782494016,288967954225796567529443649,20284846157406093997267266570309954,769333011273159096509667692684685949160658776313745731,310731128745075759460110660,295011993694783429874471238,51629064424240900479624202285406528766785544089631730296607047,2069044407152732944269426957560816620163401,769333011273159090528060334293146491503502111020077388,769333011273159090528060334293146491575559705058005325,769333011273159090528060334369308965857309118964879694,769333011273159090528060334293145310659640227762262352,93912721102680553042976115026018786737725901754705,769333011273159090528060334369313541154262348408475986,93912721102680553042976115030888817245178844598611,93912721102680553042976115026018462460960544706900,93912721102680553042976115026018462460960544969045,769333011273159090528060334333045766565823473167290710,769333011273159090528060334333045766493765879129362775,769333011273159090528060334330623339233275836432634200,769333011273159090528060334330623339233267038728737113,93912721102680553042976115030003373529639712313690,579269233241488767738805763549350443968880986516135756469931790683,63078620613193718034291617994649736010442756517296797501018460,422945295763381454902159680823173819175418825885349431419081773405,7700026930321498783482863524737520229614691372116994871646,510158041833998113968297057881940910859057623206769934848167432543,3464767862893620878558492105308884444150117844995163109430476904780128,62275151591064222896520636948478768471888807613874087626985825,510158041833998113968297057881936529838776193817230128462487671138,460792905114361932703647982405217961820423109037149496104255639907,422945295763381454902159680823838595432573605925203208402906173796,51629064424240900256611289163066214943450275539253982848274789,232516635302498650006742362740247604181421075039127041199948782587532937187686,28383378332824542237151167326690359588406282446131460391103937060931260776,628634369961124949003454839026070959138200325225749584408134734185,62275151591064222896520636948478580295331281961074294449197418,3464767862893620878558492105308884444150117844994867961505503121133932,1904776276398068940855233877010632491962988927735648674385658915015140254132654445,3464767862893620878558492105308881785694126275162383959842871654895982,51629064424240900256611289162822786428632308197373369157341551,28383378332824542237151167326556538765051321005593456041397110188245045616,28383378332824542237151167326690381366477765653626857487456493474824507761,3464767862893620878558492105303439926279491808202185585119200457707890,232516635302498650006742362740247693406181268574392136619215559709876636537203,4179214678704112549628289498168859941757400049309859306276187437584756,10127499867053066735122485215743612398303378484987889111413,86178354999416703245207323072053581991447057886283772572848502,17364508000544514908907907718115276960555298971766143657052679589942571339112266813815,127827372083254274927610676600575851556449693326472808262687754966029090967369024378163576,2297588280119033076365229548534685220690638547505128779059080295340867306085994873,23192907448511744439916930167790692056383233902075903242534379943043704882291340890490,510158041833998113968297057881941154247980120729396721375093838203,2079964684944896032555393696042649680335229,1143455505362932753971148763396576541855549369045373310,20642761756174769447460137993435420566641762846175195053323909502157516077937094447490,1361291652080036498548589014460705500320140,18256298154056833310127556474720653,166173297392877715749373352952719233422,51629064424247842835436199314028866671351627062838732516151700,19797899936848342291511135482958230,298638623057210979913847191,33833248051641396510072037813932441,51629064424240900256611289162822786447975121311207435952640411,85080409416856818012370565215232905634,4708209471102550520180966046581798000182547807752701268397,85080896432399606900910289593222615475,28383378332824542237151167326690392261496980384342590836626854732136108522,76335540650408372445012630743020586065225230589382482472129008,232516635302498650006742362749016747842550773131149796253989848582885733224947,1552349241338961622154970092472261951717842147310290812927790856635560868402661757605420913151]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 44530933706658152427092422062738626968406212444462060804465465252246198577838258080488635624499669252198235067564207925438629290356792388213627927173513971582426306959320753522515771260292315652417031608863059355321967853834496686173461973001361280640515448571128411877928700910302621327628801098125126633803509408746044443208542454822741359991171740241562930211345055287250571487761987754147775310814347521002539504768203284650029596422384941069224409317344076813956987278242132794670584424178791925108282740643200007597214501578495078097440182500967084525406896629163278374395888668652000269948384459803844589106505341398638462616707539310577368399120784562110043822913319172481121972314702978299261317886680304946030592174641766328810763302350579175347504995150554221523226018022411335035531244316716299783750518813581362144311518242910757370593599566804606287278843794450128195164756989581617655886713539282872392297760443948067477490868310429989717744105709273921632768808240372175229428789117255455713584778776346838551288289856601604515874420559301993871822850286333625040124101423894769997754327183927873425214724749888259701331422762665385680193350161664153713332228844758689554165477130195067247245669454709384844997019096153855552345601776504009567295949602891844250906930801137149566932947319130315924199596241872615305305764422398191245526583106002903039208877092263253693460367243261483442147642271687492920767077588989644968777871040160065024062049093699779560680462661734501967890243594164780200172202958172018072207706106898079024317795312547664290649952898038348826949085791992279409164785402909751664053038760042470875074045587857879131077052411591249917061104004075813988696793525640689387092042315606164782977741921877533135379396655568519555275627000748618100524365500527612217239026497702493755131259438336311815278876575505404296823758151525094149272780467408436543797152191078959952821085650241540651717641325541565800848529381717410433772886863917595880429339233333892155490940686387888238162076349129328972346883895661158920242900529620521489819246108336417616480852070981772785985880403301398173984804820475918871315483380289739760089282308853694064320653109996333091042697335255120632315534091015119901286436616022968725949292677967034504411998491523530802710581930916567512663520334025142823524957325607096549252808957363455844685999118287697509054095495422483669407360171625872826117906686661288577461248625332049793563028115071360744409516788634436829278234849004270153157122621959415319100236232954114156310965444471177991791372062138431516863747737796642367945621691062278626303658636142657352067578367100877788672629100978228189809503489317889373640128499380182439051308321684429510577445689263344062676455241255400884884465979429121391956875312751598401548022348474605858864648925191898490493264516038372367462529453561880509251905674619983991442725809023621111309643349975558945235490790481749836412854361979120160021258028714407803506918382963960327554132063297974522356283212106736925553040560390980217829589778346976435121056642466102797030189686509267080877319142882121253127860144281686703477029490276928641097176847351133537794106696823640415422744986201019576506714833632)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [422945295763492217362800112365140763485747594755567204858367758877,89161636372334344318027206968328911909324411818528,3828735372031154232297618302037589459149874755099095430268011623895674,70273840976777250581101659790434164648817545093517578704040618578267278432615313709547260961060999818,6302376028349719269605870259143533561151149814358060487311,422945295763381454902159680823838108298190998200293812607828939413,51629064424240900524225692682711163979613223177684598771339929,1904776276398068950729466620705332430686472550222354650716874526074312803893433012,422945295763381454902159680821844266304513625424207991515485360822,15603927256256625020368435817717322050486474147228009297767675217815991744567941452508,3464767862894430066137816239546322129116239176465016035370002474259245,3464767862893620878558492105270746230275969208326819823708393806877487,5397411973904166317150921485489856187315901235,769333011273159090528060334369317967886442482851828618,6302376028351369579199730026508861698365977966160135508956,51629064424240900479624202285406528749860582993373271014953960,51629064424240900256611301128389569198814575895907252613075951,15603927256252980763486072304100372032368802376354342942367479537689571793361267774463]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 1678779423197355160024335321713468436485848260564689683666422524617967232251037690441607908565983516038201951358238187906907327770988912371219729069585518457847271045279711997682157780557414200582632949828613202681958256364921109137879340136120880316099921168874471970034944605764732912273253598082809461143026594374889543536645817196606323500810902324761586837539132208872798951069935166137681728338320735819644408322953329989007709910735351475836579548907750570985661502354574856295119342994660404266365303711928768289431178498578344404725802982443386525499355116739367218932799705233623597016259687405413558340973772373101168612562907276950629977571328764833575523491192625184005139210090905238099327352283433364624106424831740155581075986423652479381990765636830693886450290442098701616878447114877005472929681584754593954519916579637737857361081393030955554679829900787200145743788971674121052726667390151837020055233107811451479239260648439448881309930936588191530186006077218245863189713983238539774526262832369252295601498300317673677209237013565112878790723496132795639994781666720018731625963962945870535925252281560120945159976455076467120706687401804821299704084970815014390949314513758473803182248329167773650177713295002886649992874549268095900027374559126306226824134733286996511156499609567814742305132929066156000117659578314556392011061614268197116467239240310288615089288243145279679893578780902813247984660789278430627298478448043633113010108767500722844948066229269514922934633434611487262351856415006755267239947601026710918493057913680441824640116878131630473513939613849943303826630933551026477686844837417759707548051462696132956441605953070690248580090131945722286763524275095324233738565375480772425411480184893581501306673634390701331606426708317372645833574258132899338438988890109186750348625493430643330311529213717952941132563054885278105382906866718573640433360234696332992330715081520128275056297036673331335776188492685558242610789837159477259097426508922583440977879857113630773041570969437355292166299993181051620933668212467918278030867418046396317606365631129954928465045246766633917987814998805113703631712994815263088600198344454280005064490462285542060836699093987053646828747685192506525876787346091890013807102131428897309080196986271714880681293771631611694894123158820348515675656062358083401858486726359854299395961519994217792301426050771679393007711331135848325366726008297302608587090033319005780789441719702929961584107743669773303958611535746119137461568280454042456319009221165407929681004439483005661542736593135061432724536338833368219136882522242381615601747060533586044585036401327614208538873682929909898363754266760750435560873261258672780011018779009020382212634689457866207072512619451544416558372168317120374672903688342989109962466164747288880290882219971842400649465557094713281)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [769333011273159090528060334369317967886409497502995608,93912721102680553042976115033102804886972372276430,769333011273333321746145211048671892731055665451029713,93912721102680553042976138009187117867632209876332,28383378332824542384273741541784442100034474489603836670158071596573447534,91354736343782463162360658358485079471419916572079,93912721102680553042976115033102426542822231299506,93912721102680553367504602441483045380762471683543,38633452650197258532417960094552873426585526005505750553555676081887411775948424088995108639422039558389261489663]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 1243285953002944598573078593732797171089587892426152705477430176688378277329288872636477453956042087816080221155713506156784625842862025539406513052142953256333423451232308136462278230721321840925061046134841417918599285979514358685134931451235136300583792562660355337295418822768147656074147104666339183264068757875014808237730107413004264371237015651048684270797575807449469438565663245256620553114486772785832275793139291975294819999448412609389103507237507246877113256473628307871968730638100144399976354889755343140318705158728631271141045342738129485924760866526214120342747352488172002489007998080975308730652626917366623197939724046939562222704177829610807106600725289989375381885137302125019589018654363940533547369922785313631219958691613093917789230219827855701185422424510658166843174942765412666227150322401922046930878345711142533501688111579205673938291567747221997290651684955997514794667579423884550137254391833643567967043582608165267241905289716307682028839964630396303507199451412119263438477989001760024105923853393368189635150197089399958932729904208143992845845758820797338465276489292703165965992610789911750284261147771336602956719634046241686364361721607118114024481562965886196178233473439656342253480961257893232304816767732516447099344881498332199502624171504931171877027313567821371692761187057992930785799287148302838988772918703270030594195166272227733562240252617562467327822782892816806506634042711331527498613144628606674219105389699702394580938521442545441735203792454625051016093444794903233128039433015360064531227448462958342626418071901516087211912925969291899481846750098893800850592043937606246158002411358519976766747492246178559316454069408896090884830325186029554968974322514560353397828037040093701277849105715661850057860231516415499520716084642689850932212421990823306196015624619055431457097078102260732988840275790052212329370837560656632611233639808115556603512949670855044933444045723647710178133604049093189516185611192379382062406562906965844352359758082340465692882928445126397338119656764642825132541779047184089787174513943697638883785782412701791068236934664854772745396846877423186977916008493359723055340836171952296745597726796951623481214152131726693405981293248043752993116692418815418979933882729198979136140306219024618844537572938974066701161066399034771803825427455789370225333621062997569419508758384820207297984904018420672459446058889727715609155476617100516182822793234097465856964036137098439806492534943711836107296345660844649363703045832998179716538924201770417581284256414732143203388757668187974632347660286265822587707851852572772771686249695000759460980112859913259627532286325849269377250010820216634812027526587062649631709286364238031408332148355998004048135795936117306960055914541620636894104796569200245673559060)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [11463955212729559697628920292126761051516491311,11463955212731263519072042791233857518056691682,11463955212729559697628920291262054529898567651,93912721102680553042976115039006537609695336519657,11463955212729559737244214165219992753790703594,422945295763381456729081465109420345919089421691502520813937940474,41967201489575473431897663720110671937593204596826066628170089903659046911]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 528145076395765941671566136944656730960929908784576506528157005596470265450337844358109492153424623349333702338345958836282109056436246753214191072529339133905232612060575407766871122828340513468321983458381988213007768264527286080501928655112104574820633289655085356534478573928857271518760232757754179496359992368939069254475600432806211638976720564920610609339532346719616675563839520792155287355029001998566099502246063117025991369748011102666828607667847827432586958309345628406996282960259461835694477937475020907464551933815591277523931690914437525800410509470407326899602889469579578316055428912474162772723315266209121784347394432002581616799823160680826671886817694345425121822239899450785211602128709771391400070903097095588908053815128786655712429767994877914918190170260522525586108189857099742645409831469053718097465696533281233335229458957196263695444574719861551972743259501658154715498394929429212323544984277438784767417202594626637930434757831112832239414284915003620756088498012624514454335283272923262467331558310361367462743669237846420368911506585860913694701789021609847067359973253911463973229585727324229162752371908969817045815929336546639688453917969599162336626006480392062336001122209041598682237341558173984980149152652213232493189346019076545389991486481718892053418621856238886411208611455990446907014799064734831420311867706466196720352445689719052719019982825598510714250071026005020818010799346179898409987169595708594166447695622105467328473663072626693500090578220118516179965314660513620749482654291303889282317543434295752374642058880486243374404617143447929462708084780973188867545252097887732153723850648925682741854337726278001809129605893126470905875367858092173698729082571596836367238322983203926228837550978574580303424953975910818022271507229930332361341171918418591919603802360271123286767472872527484410962002834250783052645534088864268304995150793447408202670116473538369783206467613076210835947918965915168666507564220504174035216606102953648632935453100677486663506851707201751331156373241217471058314681127637600019928924885878764844570839361755061743915194120495743179956512879231555615776624503699884666067329277697773274085959967513629447087533824743520291964644664773375164330555580931056055745408597850315384271287769752332133528968661019719725786059180144640835514220340007038948232873018301888444693736536496291115807622326478145685488311523046187683315069141754412111616519045398207925590166764414133111708353944129956967629954465613680883050549267789466862669809674078887037272047347463822289748694751550760964706970075475002032372921380184668786693069588882218600999748172838276872212368042502930402294572653926068332758548547803341507671980044552915430374544584868813553480947584241252201198609776550408352509900604498409929067595670693975713742171616832949918597977117118234493565096468025120)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [1399408595303901330276967808991945720518700]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 45 s36 22528 (Replay.Compact.unpack 45 22528 12738397480285800410243669002007342941561268032597277596637872243041206422420753312070703021427993678369783495198286610181748519152070361204688680497160002769552171738573832228956532579080850950569389516050366765089829339120890073986391797)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 238849453605001107216674786049153916592941704052991971807978495029740413386752 := by
  have h := step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))) 22572
  rw [show get s37 22572 = 238849453605001107216674786049153916592941704052991971807978495029740413386752 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have bit2 : assign z 90 = true := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 32 = false := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 122 = false := by
    have eq : assign z 122 = true ↔ Seen z 57 1 := cell (x:=57) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 126 = false := by
    have eq : assign z 126 = true ↔ Seen z 61 1 := cell (x:=61) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (238849453605001107216674786049153916592941704052991971807978495029740413386752 : Nat).testBit i → i=29 ∨ i=41 ∨ i=64 ∨ i=156 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=244 ∨ i=252 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (238849453605001107216674786049153916592941704052991971807978495029740413386752 : Nat) < 2^k := lt_of_lt_of_le (show (238849453605001107216674786049153916592941704052991971807978495029740413386752 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (238849453605001107216674786049153916592941704052991971807978495029740413386752 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=64 ∨ i.val=156 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=244 ∨ i.val=252 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
