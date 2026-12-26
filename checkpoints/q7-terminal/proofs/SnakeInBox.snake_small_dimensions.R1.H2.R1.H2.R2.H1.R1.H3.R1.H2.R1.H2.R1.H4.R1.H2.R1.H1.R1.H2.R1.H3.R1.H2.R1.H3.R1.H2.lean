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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (leaf 2348851203))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 7147429601283)))))) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 78582687194285503361908741) (leaf 81922811273347)))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 7231862348606289805445)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (.fork (leaf 1122313) (leaf 22541129293829)) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057)))))) (.fork (.fork (.fork (.fork (leaf 79791760533807327459983364) (leaf 84122371432581)) (.fork (leaf 92918464454789) (leaf 92919001325701))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932)))) (.fork (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41234571812867) (leaf 111609893707907))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 24740957921293)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 42334217707533) (leaf 24740957888517)) (.fork (leaf 42333143932933) (leaf 42334217805837))) (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 112711552868493) (leaf 112711552835717)))) (.fork (.fork (.fork (leaf 7526974222789667537028) (leaf 7527046286980775231620)) (.fork (leaf 1171471) (leaf 81605370651179753903570950))) (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)) (.fork (leaf 96217938927759) (.fork (leaf 1187857) (leaf 82209907429028706310520840)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (leaf 114908697059469))) (.fork (.fork (leaf 114908697059465) (leaf 114910844559497)) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)))) (.fork (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))) (.fork (.fork (leaf 1204243) (leaf 12645793161219)) (.fork (leaf 14844950634499) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 116008477155459)) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 15944596496403)))) (.fork (.fork (.fork (leaf 46731190509587) (leaf 15944596496389)) (.fork (leaf 46731190542357) (leaf 46731190509573))) (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (.fork (leaf 99516071190661) (leaf 117108257235077)))))) (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 7822122132367603810436) (leaf 1237015))) (.fork (.fork (leaf 30238247673875) (leaf 30238650343447)) (.fork (leaf 47832447000599) (.fork (leaf 30238650327059) (leaf 47832447049751))))) (.fork (.fork (.fork (leaf 84023517438318590189256710) (leaf 87421443301523)) (.fork (leaf 118207768879251) (leaf 118208171548823))) (.fork (.fork (leaf 6715326495144419672198) (leaf 7896026205551422750854)) (.fork (leaf 1253401) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 101715094462613) (leaf 119307280507017))) (.fork (.fork (leaf 119309428007063) (leaf 101715631349909)) (.fork (leaf 119309428072601) (leaf 119309428007049)))) (.fork (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (.fork (leaf 17044376608787) (leaf 32437673631771)))))) (.fork (.fork (.fork (.fork (leaf 50029859676187) (leaf 32437539397651)) (.fork (leaf 50031738724379) (leaf 32437673615379))) (.fork (.fork (leaf 50031738740763) (leaf 102815008776339)) (.fork (leaf 120407194820755) (leaf 120409073901723)))) (.fork (.fork (.fork (leaf 120409073868947) (leaf 6862900449933387776138)) (.fork (leaf 8043492070650799079562) (leaf 8043618172539944263818))) (.fork (.fork (leaf 8043618171440365453450) (leaf 51129505521691)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 51129237069837)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 51131384569883) (leaf 33537319477269)) (.fork (leaf 51129237020685) (leaf 51131384569877))) (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127537679366701088780)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663780156267462668)))) (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 1302559)) (.fork (leaf 34636831121435) (leaf 34636831121431))) (.fork (.fork (leaf 52228882915351) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615247) (leaf 105014166282395)))))) (.fork (.fork (.fork (.fork (leaf 122606352326811) (leaf 105014166282383)) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (.fork (leaf 122608365592727) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104910)))) (.fork (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (leaf 18144022470681))) (.fork (.fork (leaf 53328528793629) (leaf 53328528793625)) (.fork (leaf 18143888220177) (.fork (leaf 53328528777241) (leaf 53328528777233)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53328528744465) (leaf 88521357598865)) (.fork (leaf 123705863954585) (leaf 123705863954577))) (.fork (.fork (leaf 123705863905425) (leaf 7084274890716363292816)) (.fork (leaf 8265006124671624773776) (leaf 1335331)))) (.fork (.fork (.fork (leaf 21442960056323) (leaf 23642117529603)) (.fork (leaf 94019318472835) (leaf 124805644050563))) (.fork (.fork (leaf 98417499201667) (leaf 124805778268291)) (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 24741763391523)))))) (.fork (.fork (.fork (.fork (leaf 55528088969251) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 55528088969221))) (.fork (.fork (leaf 99517145063587) (leaf 125905424130211)) (.fork (leaf 99517413499043) (leaf 125906229436579)))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 99517145063557)) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 8412490009117514285188)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 30239321546787)) (.fork (leaf 56627600613411) (leaf 30239724216359))) (.fork (.fork (leaf 56628540153895) (leaf 56628540203047)) (.fork (leaf 96218610196643) (leaf 127005338427555)))) (.fork (.fork (.fork (leaf 8486322021408760414342) (leaf 1384489)) (.fork (leaf 26940786663461) (leaf 31338833174565))) (.fork (.fork (leaf 26940786663433) (leaf 57727649128487)) (.fork (leaf 57728185999399) (.fork (leaf 57728185999397) (leaf 89462576903014139050622984)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 6789194545579406164104)) (.fork (leaf 8560081976655523119240) (.fork (leaf 8560118009301034107016) (leaf 1400875))))) (.fork (.fork (.fork (leaf 32438747504683) (leaf 32438613270563)) (.fork (leaf 58827831877675) (leaf 58827831894059))) (.fork (.fork (leaf 90068884478223274941366282) (leaf 90068884532267569981440010)) (.fork (leaf 96218878664867) (.fork (leaf 102816082665643) (leaf 129204361732267)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102815948431523) (leaf 129205167038635)) (.fork (leaf 102816082649251) (leaf 129204361715875))) (.fork (.fork (leaf 129205167055019) (leaf 8633859947400709554314)) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)))) (.fork (.fork (.fork (leaf 1417261) (leaf 26941055131685)) (.fork (leaf 33538393350187) (leaf 59926672416811))) (.fork (.fork (leaf 24741897609229) (leaf 59926403964965)) (.fork (leaf 59927477723179) (.fork (leaf 59926403964941) (leaf 33538393350181)))))) (.fork (.fork (.fork (.fork (leaf 59927477755949) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 95119232770189) (leaf 130303739125925)))) (.fork (.fork (.fork (leaf 130303739125901) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (leaf 8707709976289488486540))) (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (.fork (leaf 61026049810471) (leaf 91276186993368266130636814)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 105015240155307) (leaf 105015240155303))) (.fork (.fork (leaf 131404458762415) (leaf 131404458746027)) (.fork (leaf 131404458745999) (leaf 7010555477762724118670)))) (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 26941189365801) (.fork (leaf 26941189365777) (leaf 62125695688749)))))) (.fork (.fork (.fork (.fork (leaf 62125695688745) (leaf 62125695688721)) (.fork (leaf 26941055115281) (leaf 62125695672361))) (.fork (.fork (leaf 62125695672337) (leaf 62125695639569)) (.fork (leaf 97318524526761) (leaf 97318524526737)))) (.fork (.fork (.fork (leaf 132503030849709) (leaf 97318524493969)) (.fork (leaf 132503030849705) (leaf 132503030849681))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833297)) (.fork (leaf 132503030800529) (.fork (leaf 7084346957107568115856) (leaf 8855301943827497287824)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8855301943827363070096) (leaf 1466419)) (.fork (leaf 63225878470707) (leaf 63225610002467))) (.fork (.fork (leaf 63225610002451) (leaf 63225878437923)) (.fork (leaf 63225878437907) (leaf 133603213615283)))) (.fork (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133603213598883) (leaf 133603213598867))) (.fork (.fork (leaf 101716973740181) (leaf 103915996995749)) (.fork (leaf 103916265447589) (.fork (leaf 103916265447573) (leaf 101716973625493)))))) (.fork (.fork (.fork (.fork (leaf 103915996881045) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028))) (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))) (.fork (.fork (leaf 1515577) (leaf 31339772715033)) (.fork (leaf 66524279136297) (.fork (leaf 66524279136281) (leaf 66524279021593)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101716973658265) (leaf 136901614280857)) (.fork (leaf 9150449853405433495704) (leaf 1531963))) (.fork (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)))) (.fork (.fork (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)) (.fork (leaf 103916399583387) (leaf 105015911211163))) (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)))))) (.fork (.fork (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 33539064438813) (leaf 103916399665325))) (.fork (.fork (leaf 139100906021045) (leaf 139100906021037)) (.fork (leaf 139100905971885) (.fork (leaf 1564735) (leaf 34638576148527))))) (.fork (.fork (.fork (leaf 34638576148511) (leaf 69823216705591)) (.fork (leaf 34638576082975) (leaf 69823216705583))) (.fork (.fork (leaf 69823216705567) (leaf 34638307647519)) (.fork (leaf 69823216672815) (.fork (leaf 69823216672799) (leaf 69823216607263)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96114251527134608856825886) (leaf 105015911243935)) (.fork (leaf 140200551866543) (leaf 140200551866527))) (.fork (.fork (leaf 140200551768223) (leaf 7084410014100092207262)) (.fork (leaf 9371810785588751548574) (leaf 9371810785588483047582)))) (.fork (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (.fork (leaf 55531042054213) (leaf 55530236715013)) (.fork (leaf 55531042086981) (.fork (leaf 55530505150469) (leaf 55531042021381)))))) (.fork (.fork (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)) (.fork (leaf 125907840344261) (leaf 125908377215173))) (.fork (.fork (leaf 117111478853765) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 125907840311429)))) (.fork (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 70))) (.fork (.fork (leaf 198) (leaf 5839069255)) (.fork (leaf 6912811079) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15503794375) (leaf 15503909063)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 1646665) (leaf 44535120453701)) (.fork (leaf 57729259987013) (leaf 40136939708425)))) (.fork (.fork (.fork (leaf 48933703852103) (leaf 44535120453641)) (.fork (leaf 57730333745223) (leaf 48933166964745))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 114912455614661)) (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385)))))) (.fork (.fork (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 114912455614601) (leaf 128107668906183))) (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (.fork (leaf 74) (leaf 202))))) (.fork (.fork (.fork (leaf 7181279307) (leaf 817072465783336024931681452042)) (.fork (leaf 14698520779) (leaf 15772262603))) (.fork (.fork (leaf 13758980235) (leaf 15772377291)) (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 51132727140427) (leaf 59928820162635))) (.fork (.fork (leaf 59928551710789) (leaf 42336231399437)) (.fork (leaf 59929625469003) (leaf 100344827939109294114897932)))) (.fork (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 130306155323595) (leaf 121509793849541))) (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 121509793849485) (.fork (leaf 44535523139655) (leaf 52232104534087)))))) (.fork (.fork (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 1712209) (leaf 62128917192781))) (.fork (.fork (leaf 62127843418129) (leaf 62128917192777)) (.fork (leaf 53331750363153) (leaf 62128917192721)))) (.fork (.fork (.fork (leaf 101553310987325458780586000) (leaf 101553901283135817486237712)) (.fork (leaf 123709085556881) (leaf 123709085524113))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 8855446076609906966728) (.fork (leaf 8265082710607389065360) (leaf 1728595)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (leaf 133605092909203)))) (.fork (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 1744981) (leaf 46734814781461))) (.fork (.fork (leaf 51133264076821) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 119311307530437)) (.fork (leaf 119311307530389) (leaf 121510330785989))) (.fork (.fork (leaf 117112149942421) (leaf 121510599237829)) (.fork (leaf 119311307415701) (.fork (leaf 121510330671253) (leaf 9003002018649834406084))))) (.fork (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 48934106488855) (.fork (leaf 52232641372183) (leaf 103367511432038939215151126)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 135804250415303) (leaf 119311441649815))) (.fork (.fork (leaf 122609976631495) (leaf 135804653068487)) (.fork (leaf 9076798002144061571222) (leaf 1777753)))) (.fork (.fork (.fork (leaf 53332287348821) (leaf 66526426882133)) (.fork (leaf 66526963769431) (leaf 53332287348761))) (.fork (.fork (leaf 66526426882073) (leaf 53332287332425)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865737)))))) (.fork (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 123709622509781) (leaf 136903762043093)))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 136903762043033)) (.fork (leaf 123709622493385) (leaf 123709622493337))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 123709622395033) (leaf 136904298930329)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136903761928345) (leaf 9150593986187843240136)) (.fork (leaf 9150593986187843141784) (leaf 1794139))) (.fork (.fork (leaf 52233044189259) (leaf 52232909840411)) (.fork (leaf 104576584825608357357961242) (leaf 121510733373595)))) (.fork (.fork (.fork (leaf 122610245066955) (leaf 122610245001371)) (.fork (leaf 120410684874907) (leaf 138003407790235))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 53332555816989) (.fork (leaf 51133398294557) (leaf 53332555767837)))))) (.fork (.fork (.fork (.fork (leaf 53332555702301) (leaf 51132995575837)) (.fork (leaf 105181121531399715726983244) (leaf 123709890978005))) (.fork (.fork (leaf 139103322218715) (leaf 139103053766869)) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (.fork (leaf 139103322218701) (leaf 139103053717709)) (.fork (leaf 8265136760400524181660) (leaf 1826911))) (.fork (.fork (leaf 69825498701915) (leaf 69825498701911)) (.fork (leaf 69825498701855) (.fork (leaf 52232909938719) (leaf 69825364451359)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)) (.fork (leaf 105785658223678075989245982) (leaf 123710025195679))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699612375) (leaf 122610245099679)))) (.fork (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766))) (.fork (.fork (leaf 9371954918371161129118) (leaf 9371954918370892693662)) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051153)))))) (.fork (.fork (.fork (.fork (leaf 53332690051105) (leaf 53332690018337)) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929469984315408416)) (.fork (leaf 141302345490653) (leaf 123710025179345)))) (.fork (.fork (.fork (leaf 141302345474265) (leaf 141302345474257)) (.fork (leaf 141302345474209) (leaf 8302034753247350751392))) (.fork (.fork (leaf 1859683) (leaf 63228831637603)) (.fork (leaf 63229100073059) (.fork (leaf 63228697403427) (leaf 133606166798563)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606435250403) (leaf 133606166782115))) (.fork (.fork (leaf 133606435217571) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (leaf 59930162520133)))) (.fork (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 125909316706469) (leaf 130307766132933)))))) (.fork (.fork (.fork (.fork (leaf 130307766132901) (leaf 128108474179749)) (.fork (leaf 130307497435301) (leaf 9003074085041039229124))) (.fork (.fork (leaf 9003074085041039229092) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 1892455))))) (.fork (.fork (.fork (leaf 61029942616135) (leaf 57731273252903)) (.fork (leaf 61029808365639) (leaf 61029808136231))) (.fork (.fork (leaf 108203214782563847118798886) (leaf 128108608643271)) (.fork (leaf 131407277777095) (.fork (leaf 135805324288199) (leaf 128108608413863)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 127008828350631)) (.fork (leaf 135805726941383) (leaf 131407143297191))) (.fork (.fork (leaf 135805189808295) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 66527500755045)))) (.fork (.fork (.fork (leaf 57731273498665) (leaf 66528037642343)) (.fork (leaf 62129454243881) (leaf 66527500754985))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 66527500738633) (leaf 66527500738601)))))) (.fork (.fork (.fork (.fork (leaf 57731139051561) (leaf 66528037642313)) (.fork (leaf 66528037642281) (leaf 62129453998121))) (.fork (.fork (leaf 66527500509225) (leaf 132506789404901)) (.fork (leaf 136904835916005) (leaf 128108608659625)))) (.fork (.fork (.fork (leaf 132506789388489) (leaf 136904835899593)) (.fork (leaf 128108474212521) (leaf 9150666052579048063144))) (.fork (.fork (leaf 8855486620552901755048) (leaf 9150666052579047833768)) (.fork (leaf 9150666052578913616040) (.fork (leaf 1925227) (leaf 61030211084363)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 59930564976683) (leaf 61030076801099)) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002))) (.fork (.fork (leaf 131407546245323) (leaf 131407411962059)) (.fork (leaf 138004750229707) (leaf 131407411765419)))) (.fork (.fork (.fork (leaf 129207851638955) (leaf 138004481532075)) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (.fork (leaf 62129722712165) (leaf 62129722712109)) (.fork (leaf 59930565189677) (.fork (leaf 62129722662989) (leaf 62129722662957)))))) (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 110016824881924623630630988)) (.fork (leaf 132507057873125) (leaf 139104396091627))) (.fork (.fork (leaf 139104127639781) (leaf 139104127639725)) (.fork (leaf 139104396091621) (leaf 132507057823949)))) (.fork (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 139104127590605) (leaf 139104127590573))) (.fork (.fork (leaf 139104127393965) (leaf 8855504637150434525356)) (.fork (leaf 1957999) (.fork (leaf 62129856929895) (leaf 69826572574827)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 62129856897071) (leaf 69826572574767))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 110620845065368920025317422) (leaf 110621361574202983892762670)))) (.fork (.fork (.fork (leaf 132507192090855) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 132507192058031))) (.fork (.fork (leaf 140203907735727) (leaf 140203773485231)) (.fork (leaf 140203773452463) (.fork (leaf 9372026984762366017742) (leaf 9372026984762365821102)))))) (.fork (.fork (.fork (.fork (leaf 9372026984762097385646) (leaf 1974385)) (.fork (leaf 70926084202605) (leaf 62129856946257))) (.fork (.fork (leaf 62129856946225) (leaf 62129856716849)) (.fork (leaf 62129722695761) (leaf 62129722499121)))) (.fork (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 141303419363565)) (.fork (leaf 141303419347177) (.fork (leaf 141303419314385) (leaf 141303419314353)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8892402629997261095088) (leaf 114)) (.fork (leaf 242) (leaf 7986913395))) (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679251) (leaf 7852679219)))) (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (.fork (leaf 7718330451) (leaf 7718330419)))))) (.fork (.fork (.fork (.fork (leaf 7718199347) (leaf 916112505662633731795905560626)) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (.fork (leaf 16846315731) (leaf 16846315699))))) (.fork (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 64329148571733) (.fork (leaf 2023543) (leaf 69827109511283)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 66528440377399) (leaf 69826975260775))) (.fork (.fork (leaf 69826975260759) (leaf 69826975260727)) (.fork (leaf 65428660215863) (leaf 65428660084791)))) (.fork (.fork (.fork (leaf 140204444672243) (leaf 136905775538407)) (.fork (leaf 136905775538391) (leaf 140204310421735))) (.fork (.fork (leaf 140204310421719) (leaf 9372063017957162926262)) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 141303956299993) (leaf 141303956299961)) (.fork (leaf 141303956185305) (leaf 141303956185273)))) (.fork (.fork (.fork (leaf 141303956054201) (leaf 136904835801273)) (.fork (leaf 9187586568371679461560) (leaf 2056315))) (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 69827243696187) (.fork (leaf 67627683504187) (leaf 67627683373115)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (leaf 139105067229371))) (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 138005018665147)))) (.fork (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 141304224768189) (leaf 141304224653533))) (.fork (.fork (leaf 141304224653501) (leaf 141304224522429)) (.fork (leaf 139104127525053) (.fork (leaf 9335178535360133824700) (leaf 2089087)))))) (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)))) (.fork (.fork (.fork (leaf 141304358985967) (leaf 141304358953199)) (.fork (leaf 141304358953183) (leaf 141304358887647))) (.fork (.fork (leaf 141304358887615) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (.fork (leaf 70927023808625) (leaf 70927023808609)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023743073) (leaf 70926621089889)) (.fork (leaf 141304359002361) (leaf 141304359002353))) (.fork (.fork (leaf 141304359002337) (leaf 141304224751857)) (.fork (leaf 141304224751841) (leaf 141304224686305)))) (.fork (.fork (.fork (leaf 9482770504547611443392) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3219847))) (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (.fork (leaf 3285391) (leaf 3326211)))))) (.fork (.fork (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023))) (.fork (.fork (leaf 3490053) (leaf 3514795)) (.fork (leaf 3522821) (leaf 3547567)))) (.fork (.fork (.fork (leaf 3383707) (leaf 3211529)) (.fork (leaf 3326217) (leaf 3211535))) (.fork (.fork (leaf 3244303) (leaf 3326223)) (.fork (leaf 3375377) (.fork (leaf 3440913) (leaf 3457297)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3358995) (leaf 3490067)) (.fork (leaf 3211543) (leaf 3277079))) (.fork (.fork (leaf 3326231) (leaf 3408153)) (.fork (leaf 3424537) (leaf 3490073)))) (.fork (.fork (.fork (leaf 3522841) (leaf 3375389)) (.fork (leaf 3391773) (leaf 3440925))) (.fork (.fork (leaf 3490077) (leaf 3440927)) (.fork (leaf 3490079) (.fork (leaf 3375401) (leaf 3408169)))))) (.fork (.fork (.fork (.fork (leaf 3424553) (leaf 3457321)) (.fork (leaf 3506473) (leaf 3522857))) (.fork (.fork (leaf 3244331) (leaf 3326251)) (.fork (leaf 3375405) (.fork (leaf 3391789) (leaf 3440941))))) (.fork (.fork (.fork (leaf 3457325) (leaf 3506477)) (.fork (leaf 3522861) (leaf 3457327))) (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3424567) (.fork (leaf 3473719) (leaf 3506487)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3522871) (leaf 3359035)) (.fork (leaf 3391803) (leaf 3440955))) (.fork (.fork (leaf 3473723) (leaf 3506491)) (.fork (leaf 3522875) (leaf 3326271)))) (.fork (.fork (.fork (leaf 3350935) (leaf 3547567)) (.fork (leaf 3195205) (leaf 3227973))) (.fork (.fork (leaf 3342661) (leaf 3162439)) (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3260743)))))) (.fork (.fork (.fork (.fork (leaf 3342663) (leaf 3457353)) (.fork (leaf 3490121) (leaf 3539273))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3260747)))) (.fork (.fork (.fork (leaf 3342667) (leaf 3539277)) (.fork (leaf 3178833) (leaf 3244369))) (.fork (.fork (leaf 3375445) (leaf 3391829)) (.fork (leaf 3424597) (.fork (leaf 3539285) (leaf 3359063)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3178841) (leaf 3359067)) (.fork (leaf 3490139) (leaf 3539291))) (.fork (.fork (leaf 3277149) (leaf 3211615)) (.fork (leaf 3244383) (leaf 3277151)))) (.fork (.fork (.fork (leaf 3375457) (leaf 3408225)) (.fork (leaf 3440993) (leaf 3473761))) (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3375461) (.fork (leaf 3391845) (leaf 3424613)))))) (.fork (.fork (.fork (.fork (leaf 3457381) (leaf 3539301)) (.fork (leaf 3457383) (leaf 3391851))) (.fork (.fork (leaf 3457387) (leaf 3178861)) (.fork (leaf 3211631) (.fork (leaf 3244399) (leaf 3260783))))) (.fork (.fork (.fork (leaf 3285391) (leaf 3342703)) (.fork (leaf 3375473) (leaf 3408241))) (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (.fork (leaf 3539313) (leaf 3359091)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391859) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249))) (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3506553)))) (.fork (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3416479))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (.fork (leaf 3441023) (leaf 3473791)))))) (.fork (.fork (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 1138823) (leaf 11678048302)) (.fork (leaf 12885426183) (leaf 12886007872)))) (.fork (.fork (.fork (leaf 16107233392) (leaf 16644104312)) (.fork (leaf 17046757502) (leaf 11678081070))) (.fork (.fork (leaf 12483387450) (leaf 12885426187)) (.fork (leaf 12886040640) (.fork (leaf 16107266160) (leaf 16644137080)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 17046790270) (leaf 105562780467216)) (.fork (leaf 123154966773776) (leaf 105563317338136))) (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 131951596797976) (leaf 100066161770526)))) (.fork (.fork (.fork (leaf 105563719991326) (leaf 116558836432926)) (.fork (leaf 131951999451166) (leaf 136350046027806))) (.fork (.fork (leaf 105564659515436) (leaf 100067235512366)) (.fork (leaf 102266258800686) (.fork (leaf 105564793733166) (leaf 105565330604086)))))) (.fork (.fork (.fork (.fork (leaf 131953610063926) (leaf 139650191573046)) (.fork (leaf 105565599039546) (leaf 136351925076026))) (.fork (.fork (leaf 139650460008506) (leaf 12885549120)) (.fork (leaf 13893107776) (.fork (leaf 116561118134336) (leaf 123158187999296))))) (.fork (.fork (.fork (leaf 125357211287616) (leaf 131954281152576)) (.fork (leaf 136352327729216) (leaf 139650862661696))) (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 131956697071716) (.fork (leaf 136354743648356) (leaf 136355548954736)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 8] (by decide)),(m.upC 0 0 [1, 16] (by decide))⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [1, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 19, 35] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 35] (by decide)),⟨(m.upC 3 0 [7, 19, 35] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 37] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.sepC 6 (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 5, 39] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [6, 3, 39] (by decide)),(m.upC 7 1 [3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 26, 42] (by decide)),⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)),(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 27] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 27, 43] (by decide)),(m.upC 11 1 [9, 15, 27] (by decide))⟩,⟨(m.upC 11 1 [15, 27, 43] (by decide)),(m.upC 11 1 [3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),⟨(m.upC 12 0 [13, 14, 8] (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 15, 45] (by decide))⟩,⟨(m.upC 13 0 [12, 9, 29] (by decide)),⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.upC 13 0 [12, 5, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 13 0 [12, 29, 45] (by decide)),(m.upC 13 0 [15, 9, 29] (by decide))⟩,⟨(m.upC 13 0 [9, 5, 45] (by decide)),(m.upC 13 0 [9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [15, 12, 30] (by decide)),(m.upC 14 0 [15, 10, 30] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),⟨(m.upC 14 1 [15, 12, 6] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [15, 6, 30] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 30] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 7] (by decide)),⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 1, 49] (by decide)),⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 0 [19, 16, 50] (by decide)),(m.upC 18 0 [19, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.upC 19 0 [18, 17, 23] (by decide)),(m.upC 19 0 [18, 17, 27] (by decide))⟩⟩,⟨⟨(m.upC 19 0 [18, 23, 3] (by decide)),(m.upC 19 0 [18, 23, 51] (by decide))⟩,⟨(m.upC 19 0 [18, 27, 51] (by decide)),⟨(m.upC 19 0 [17, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 17] (by decide))⟩,⟨(m.upC 21 0 [20, 23, 29] (by decide)),(m.upC 21 0 [20, 23, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [20, 17, 5] (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 0 [20, 29, 53] (by decide)),⟨(m.upC 21 0 [20, 5, 53] (by decide)),(m.upC 21 0 [23, 17, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 0 [23, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 30] (by decide)),(m.upC 22 1 [23, 18, 30] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 30, 54] (by decide)),(m.upC 22 1 [20, 30, 54] (by decide))⟩,⟨(m.upC 22 1 [30, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 19] (by decide)),⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 7, 55] (by decide)),⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)),(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [24, 27, 9] (by decide)),(m.upC 25 1 [24, 29, 17] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 17] (by decide)),⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 19, 11] (by decide))⟩,⟨(m.upC 27 0 [26, 19, 59] (by decide)),⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [26, 22, 62] (by decide)),⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 30 0 [31, 28, 22, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)),(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 37, 41] (by decide))⟩,⟨(m.upC 33 0 [35, 37, 49] (by decide)),(m.upC 33 0 [35, 37, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),⟨(m.upC 33 0 [37, 49, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 42] (by decide))⟩,⟨(m.upC 34 0 [35, 50] (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩⟩,⟨⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 0 [37, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 53] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.sepC 40 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),(m.upC 41 0 [40, 33, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 33] (by decide))⟩,⟨(m.upC 41 1 [40, 43, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [43, 33, 9] (by decide)),⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 34, 10] (by decide)),⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [46, 34, 58] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩,⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 13] (by decide)),⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.upC 46 0 [44, 42, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 63] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [45, 43, 63] (by decide)),(m.upC 47 1 [45, 39, 63] (by decide))⟩,⟨(m.upC 47 1 [45, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩,⟨⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.upC 49 0 [48, 53, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 17] (by decide)),⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [51, 53, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 49 1 [51, 53, 17] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [48, 54, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 49, 19] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 19] (by decide)),⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 52, 50] (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 53, 63] (by decide)),(m.upC 55 0 [54, 53, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 39, 23] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 39] (by decide)),(m.upC 55 0 [53, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 63] (by decide)),⟨(m.upC 55 1 [51, 63, 39] (by decide)),(m.upC 55 1 [51, 63, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [58, 63, 43] (by decide)),(m.upC 59 1 [58, 63, 27] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [63, 43, 27] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.upC 61 1 [60, 63, 29] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩,⟨(m.upC 61 1 [53, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 62 0 [60, 54, 46] (by decide)),(m.upC 62 0 [60, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 62 1 [63, 60, 54] (by decide)),(m.upC 62 1 [63, 58, 54] (by decide))⟩,⟨(m.upC 62 1 [63, 58, 46] (by decide)),(m.upC 62 1 [63, 54, 46] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [63, 54, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.sepC 63 (by decide)),⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 61, 47] (by decide)),(m.upC 63 1 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 47] (by decide)),(m.upC 63 1 [61, 55, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.bitC 1 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 1 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 6 (by decide)),(m.bitC 3 1 (by decide))⟩,⟨(m.bitC 3 5 (by decide)),(m.bitC 6 1 (by decide))⟩⟩,⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 6 5 (by decide))⟩,⟨(m.bitC 7 0 (by decide)),⟨(m.bitC 7 2 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 8 0 (by decide)),(m.bitC 8 4 (by decide))⟩,⟨(m.bitC 10 1 (by decide)),(m.bitC 10 3 (by decide))⟩⟩,⟨⟨(m.bitC 10 5 (by decide)),(m.bitC 11 1 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 11 5 (by decide)),(m.bitC 13 0 (by decide))⟩,⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩⟩,⟨⟨(m.bitC 13 4 (by decide)),(m.bitC 14 2 (by decide))⟩,⟨(m.bitC 14 4 (by decide)),⟨(m.bitC 19 0 (by decide)),(m.bitC 19 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 19 4 (by decide)),(m.bitC 19 5 (by decide))⟩⟩,⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 21 0 (by decide)),⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 21 4 (by decide))⟩,⟨(m.bitC 21 5 (by decide)),(m.bitC 22 3 (by decide))⟩⟩,⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),⟨(m.bitC 26 3 (by decide)),(m.bitC 26 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 26 5 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩,⟨⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),(m.bitC 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩⟩,⟨⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 35 3 (by decide))⟩,⟨(m.bitC 35 4 (by decide)),(m.bitC 35 5 (by decide))⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 37 5 (by decide))⟩,⟨(m.bitC 39 0 (by decide)),(m.bitC 39 2 (by decide))⟩⟩,⟨⟨(m.bitC 41 0 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 41 5 (by decide)),(m.bitC 42 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 43 0 (by decide)),(m.bitC 44 0 (by decide))⟩,⟨(m.bitC 44 4 (by decide)),(m.bitC 44 5 (by decide))⟩⟩,⟨⟨(m.bitC 45 3 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 2 (by decide)),(m.bitC 47 3 (by decide))⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 49 0 (by decide)),⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩,⟨(m.bitC 50 3 (by decide)),(m.bitC 52 1 (by decide))⟩⟩,⟨⟨(m.bitC 52 3 (by decide)),(m.bitC 53 0 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),⟨(m.bitC 54 2 (by decide)),(m.bitC 54 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 54 5 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩,⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.bitC 55 5 (by decide)),(m.bitC 56 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.bitC 56 1 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩,⟨(m.pairC 4 1 31 0 (by decide)),⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 31 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩,⟨(m.pairC 22 0 28 0 (by decide)),⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 26 0 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 26 0 55 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩,⟨(m.pairC 28 0 31 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩,⟨(m.pairC 31 0 38 1 (by decide)),⟨(m.pairC 31 0 41 0 (by decide)),(m.pairC 31 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 55 0 (by decide))⟩,⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,9395408897,36243148802,37316890627,39464374276,43759341573,39464439814,43759407111,39464570888,43759538185,43759800330,28589718409228,46181904453645,81366276542478,151735020720143,46182978195472,151736094461969,81369497767954,327691245096979,362875617185812,433244361363477,327692318838806,362876690927639,433245435105304,362878838411289,433247582588954,433251877556251,50583172648990,59379802542111,332092513292320,340888606314529,464033908625442,340889143185443,393666775060516,464035519238181,94568470122535,376077273894952,499222576205865,393669996810282,499223113076779,23356280876,27651248173,57720213551,62015180848,62015639601,62013018162,178140481753140,230917039886389,160547220000822,195734815412279,178140479787064,230921334984761,195732665831482,459649822396475,477242008440892,512426380529725,442056560644158,477244156055615,512428528144448,459649820430401,512430675628098,477242006474819,512426378563652,28725121093,398961164933269543421546567,58794086472,63089053769,55033827402,63089512523,63086891084,34536232497912903700558,178141555494991,204530908565584,239715280654417,239714206650450,169343313154131,239718501879892,459650896138325,486040249208918,521224621297751,486039175204952,521223547293785,450852653797466,486039173369947,21745864797,25503961183,29798928481,21206896739,32174977212080062009444,208931102888037,195736424386662,208930563919975,477245766996072,490440443531369,543217001664618,477245765029995,490439906529388,543218612277357,208932176760942,208931637792879,486042931925104,490440980271217,490440978436210,481642737930355,552013629591668,34536448719079703908469,244119770468470,230925091967095,244119233466488,244119231500409,512434434576506,525629111111803,543221297156220,512434432610429,525628574109822,508035312357503,543222907768960,525628572143745,543220758188162,244120844341379,239722258862212,244120307208325,244120305373318,525630184984711,525629647851656,552019000922249,525629646016650,516831405510795,552017925083276,31947657357,33021399182,31410196623,31409672336,31408623761,33021464722,31947067539,31946543252,31945494677,33020809366,33020285079,33019236504,26577834137,26576785562,22281818267,3664450022650534889795930886300,67385397405,66311000222,66310475935,66309427360,67384742049,67384217762,67383169187,60941766820,60940718245,56645750950,302267762492004626020765863,266113224183976,266113223659689,257312835670186,279308438048939,266113761120428,266113760596141,266113759547566,279307900653743,279307900129456,279307899080881,261711418069170,261707123101875,560817778692276,547623101763765,547623101239478,560817241297079,560817240772792,279308974526649,279308974002362,279308972953787,270508584964284,270504289996989,560818852565182,556420268658879,556420268134592,556420267086017,560818315169986,560818314645699,560818313597124,552017925607621,552013630640326,4107749085576597704,30507002302834934255472677865918665,379611858025047785011482827,3723878398533908715133967536333,35421856170492501987535,295012731564574974149791953,24015403061363887770891570612670674,2525699939344351588941450088660,295005647204103767823323351,251482546378130106297258201,30506011840789485172599468301488346,311907879299243541086212316,23909610725211147210973,2416152799,4026765537,6174249186,10469216483,36780085477,38390698215,40538181865,44833149163,3490025709,4026896623,11543089393,37853958387,38390829301,41612054775,45907022073,129757137703162,120959970414843,120959969890556,129756063437053,129756062912766,411265941475583,398071264547072,398071264022785,411265404080386,411265403556099,391704363136410020340699396,391706724319651455163306245,31289353326164871090438,33650536567599693697287,394124871286943072905269512,33945864629959086248201,191337842970890,200133935993099,186939257491724,472847183614221,481643276636430,468448598135055,481643813507344,472846644646161,481642737668370,226526510551315,235322603573524,222127925072149,508035851194646,516831944216855,503637265715480,516832481087769,508035312226586,516831405248795,2525699939344351588937154498844,2476167837747515523381427867933,2525699946428766109927489311006,110874169631,26714110299565811962145,2476177510334501902959153615138,2476177510334501902959958921507,37635807919851809476901,305892768649057683332469031,257527913381994995692802345,2079954478262363281442927644970,2079965361398734984301899256107,3842715805273699079909148070188,276870726549865660946780462,310730390442951855835975984,111947911473,102821105970,110876397875,114094936372,461828554846805744978694454,473913975381508598435877175,2476177510334555939557612818744,494455678061052546466844986,2693894148418088044185013129534,2367220645020199975997378335039,2060145022143449308805405741376,2476177510334592010144664064321,102822875458,305893211515041635553841476,301056917940763964056211785,2416744296976998214624686018891,291385511383846930658562382,36750364204313750999376,461828554846805749273661778,295010370147117758516138324,278084965896596592349352278,31288614639056880046424,126291426936989628764777006963582243165,84567363936,116242747745,113023684962,110874038627,101210362212,113021522277,478750269027835068952154470,484784271504135513069195624,3070237586602510439716137668969,101211738475,2198811231504886504404969623916,162185370026511246986551563982979010925,113022505326,3783299521305122794240196153712,2466236504464184582819367489906,470287788290532664729211252,3367337156862788469287586763126,67797605706495997883648211980384342394,84567036284,664302963572076130396118206641637491347838,3070244840157428127491185906047,2416744297419774144189433155968,24015571433298488652639064568369537,85080896402656397139494066357909393797,302266581756288517379789190,105505788295,3723877189608053071708579172745,111948763530,301056475002715806500065676,83493163409,3783299521305122734857978089875,284130628156466261864092052,25151445801896717317554086385226133,3525797111177821447951515521430,114095002007,102820712857,2941500292524776632087035253148,102820975006,3080149578991026791500423827871,284125610047548079492993441,295012731672674566863458722,3723878399419406515654096589219,1881880445346907620353327534500,3733767407458171298338079642022,1733320387077744279796490441128,297430878405763610013012393,10304078169458791172989369094705578,114094805419,101209903532,3367343204000643734258936058285,302266581756288516842918318,3733781915305984538622387294639,691534197451538212190534726467527252087218,30992779768966474831232562157818292,555392668548685884668290331002590109766070,16815420743458435572145318164672261282710884798,75729922594317519256485578309858745209281148339661022053994954,36602664210315653419468,25475914766626949163754738743677390,101212262863,3070237586602492414317411733970,696982703330798953933988280747377105998295,28558900509164714133691706571788761,25151356598886822673028006196384218,308312391481982579375968731,99062551004,2466273990020326947152628322781,70456386216624323759461067773664432609,23041728506159402222755218484400610,111946928611,115170382308,461828554846790351815905766,30992789678531565930422283925426664,3783298311641415349487571767785,116242420202,101210493419,479948568225676996370371053,70452816175774495827795735522111001072,479958604479581744309408242,70457359891139638563532955323616924149,268405146651481279625531894,115168023031,4248716608564269051576838656504,696982703006230821012279327862065770959353,24015403004544226530929624579445243,25475914766627096899847914417197564,3733752895034952956850417570301,30992789678531565876414271964287487]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 258977729387539186894461808603799665626796983391261928847628052569684892140628660138178378513544317641986865405341978033593039381740437349527392035239295462151291850990592946986703611452676591062140155989654059418361995469840289519149189449822556833979516890970223905543278206427422570477214120261978682139059638938127839753739489020748459383144942426766699146132822359622068945648812841161125989109785000333688640907458119132930918925871825961094776976304001691176258180349822774416537528101718958158180921661773244792619329401027594273796090778481316205700394885932314826523335522365548757656946529347312849150050684174276411380473428298695873436730825842047725690628226326248693473265953731806019260479141427184645350082270643633536759020436772912660438394019562639508334756378834026324972522634699608771278484147816244220514482155054288825453413721927310431882003706052377201153727097690256528195518903739517312755453457983348782828445573328417426685610140221550206716630708809984526691982947092639149514391622823040274703086093059038686243565410327683610591356216466475890365561656447253413195253455559466917097146129486844752183558693300628204725896843406313333662443827746765451977412830452240991794144935587308516863229124987536657739492672129120089474506552160206741474637303933908755048457056932613481975040594016642772593291779457617514995889117212376788993033088389534758589320193342665419832093330601895845656333401374422925757342684246796318988971034601026053701699504117621934996130108025637921299521375915977054550861641350585893633555423511170123980833771408237652587397299358057552919398095749452155570772477076890420615603400316074961252265248750671359134191933145024804111892058968656471773576525326874110132361175356835766994705708105344923481175708243810210158324066281899911517846560710757032205740137019194195933068815537634346022107310288060710251819485511543780196697266992318831761523133474053020166411794318993905464150013956514856884433056493438074582374317212996603117376003787573054359978102306385796601236107053043702192413101946557389232123445830762212297444802463743371015407034703898071712757889752307559044534304098573017281492537372583503934858909364943522708461329112279334863624250652225301645733268506648786575090743821266071910963866184972042934291446234126140598063988318782205041642410736033007633221594648787586221444081904145733643299782460281450520751113205893188547121377173944469477768086254524058469103470893584178490409204548768156983163641252499477981383487295482343517472271693982806939470781698955337198020249048813474265553689821272473277048182055008950854710111860019033761516837637426046862611314510188069839539065150644072058994467194148917851921817022575325988531261307955211169974216149161195092611753246306393282874668918882765285501586961756680278100441858231935557289926709473440632451245219850489573240423281788632408924411766560867288358273675088346778327582240110483908494526870184719456716190179662403646398668381400082414157027214453341554707490862064278136911197911721814781756543333822771562144011829079856025952190571533526108641147317904758902478165083947611146567527793607923079487158273895009958756139859911539308131602004720942738239318030937709988230701274994241553223724230562816476410736835735720606264068647850571507569992410238158233497950369435275569954126151680117674274736188823269699036927337890072770966195807301921451298029490079929076657359821649641550576667430797156275737922351179619989176383601422801880255003127872255841167460086845377504077209099955475313732844350846969134674069328896272395751753284249205109001572989646969953182458666107650302650761584146832303138153610699358297137386116522975113512399999860702380507823692198409360177615636978539463086579662557496360260284289732877794397723663713428506047532145178612203661904371287627271716533558093154622930573697300234300097466391005857346922415935672343819428093814032616740672561143188228495127123165505747652895582290011810105645784398520181860513905043692554600247007507480418354767829001132619292719018622305448238724545000472183893208919047253392322814327053002481651359775943279874360792012288637606103766187039960464566657438942651810825285328275764359250188312320210514408122885453460072458625835296309096181019487255955000057869494277261237770684877582626617259834386180734978)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [461828407164757958756635138,3733752895034952956850416652803,22717170333583424789525594194350596,3783299521304960605267365433862,25151445798269497118827035401425416,2416735828444972180940004954633,114097164810,115168154123,3119720129029576518541408604685,2416686261896018090199500362256,5709649635920062280498360496188272608982209042,3723877189608053071699988222483,101209379348,276870283918123871910334997,3723878398533908723922275439127,3723878398533908688737902826009,116242879004,25475914766626949163759140548284957,3080101211478870072072065389086,84566512160,4129898543899848922489097163298,3783299521305122734856098255396,3783299521305122776637540635175,3783299521305122741453168022056,25475914764209097614608468057952810,24015403004544226548948421135438379,30506011840789780536692826153062956,37635645825446913348142,30506011840789780536677421714018864,375985080566203897487364657,3367345621852282965716307153458,2337458098053444064108645585460,295012141268764605510226485,31289353326164871647799,3109780340941191465814249509432,22717170333585490824875045145940537,111947452986,162184964378319173067663356096038965819,113021063740,374776154674522877107835454,3070166259093691429063660081727,19797969280835569374297795133608513,127895220370994013727906730510039206600894300590660,170826001155071223708195055819544990280,257527470516024240295744073,4209121870120538982411681272394,2476177510334501825987165655627,3723878398533818651929728488014,114094019151,113020539472,302259497341767517918794322,251480184924657298249781843,461828554846790343225610836,30506011840789780320504639868670549,2416716485041508486718147039830,4169536812676645655884194386520,29856974723799011120428926998319706,37339633152170875228764,24015571418791378817272311907095134,24015403004543193405155310282773087,3723878399419406482655862362720,3109852876785534289526578057826,29856974723800044570495402229895779,20852832872608580061195873502106212,4209129124560900398920001327717,3793181271361012626553895588454,116241764967,30506011840787714231125196656087656,295005647150034184015811177,163514598081719703039442622885966910060,2505885652983098064117668385389,111949288046,1328619227943772039965092543113991909184113,374784861591768861665694323,3070233959382329738058779628148,3624823851101936661010415194741,297428516934256594264887927,374784271350003903954096761,3793201823100090208032274453115,658865096222756314780510634852445407810176,3466348180898822679940456747650,3783299521305122770042350178947,70456386216624325530816945786311742087,232141207274246138462376584,454574999821002989960434315,29856974723800339718409370964759180,379620269776376397172642445,3783299521304906568672933286542,446112519191800172544725668,696978714916565614411619260651752140182226,299849025120563342383289044,114096771797,232140618113349487755760366,769333376648824322239935787211996485682048722466542381,28337117550869238256435,302267467254038449236808501,4576057476125528887,295011108088938300936131384,29856974733472189105270564448539449,127895220419994674564521869248765150071068923040570,168166733312460863403999149590789296955,35420667275173707649853,36601258895891119215423,92451130262398102425998433911483164395489767035715,166172485690399667443894345174160053062,2270441056083287990353557031297974744519499,2416716485631858346868913836887,3654553752791684163433583874906,23909772878986988360545,32321614270791040504675,232139437269527187454071660,37339597123373855249263,3109852876342722328979213030266,418008982958817061434751785196199596909343008670806681031144379269,3793203037191682791817545257864,37486702611429177889674,470287197922664710911759244,162183666145628865762756640558666683278,3464771155711914122363381593093991762666513184557257603540259154334708,276872350151616307126080502,92813918469469865155341807223707205568917668795391]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2719773165681169091216500899285919027943110158855664243063199643361269636288864300019812535710051540313430104049122703205862931801948648213461798406252251666067628142814950047955815541211751447862455604029865674163054635279854244183426423436268941735633725554119439725688227562395360119837280994007408623129087730459393297998099759553553889455585669179903077397227069184100544500716146629042361728490434508915455543133838223102660873754117717842906661066961331285265814791204731186393698612754317433287914432270658063200256630984237512918760960841203937329274511116674152354470146608769067584023021065218377136236160062399881526966379380293267120303979771688499470997204475415561076116095817944870056081672717032672638816274254072418220526562275649716483988941582577971516228804352463589765708214473408246978856451042296371846880149913010382700034498723173567101334550006967903944719567477274367271096893800075004174736584273125897460193515574766457908738588237119548465367287285388374996047146585938708078276702805379097953582071757854725183269251221942284017869817466807662197249468482924110699800660725055958156995884900082292185880302679708164692583066453051221857542748395009830164813473256685915076521107349442582601032590247662851652595686195032942266574871258050615202710536605149387641650799065661634928452611757653828508920376947862427284017505608225326653541504085436752438747427506576442449660370616980294280205919482340141738013546267338768297837006467809750509701963024604890744419166449146103130192051516606565096445649503744534259169519302605704715977426203541913548068570751246792501264669530894673338721539682443503093589037771312275410275041563664300675186482128818514361082003718098763451504558317046870722861264427565060317202166296881013678673790091574389257983731714983998281527385422637938189198468367498599644134669318936031038801157651738376328171782659472967613044846209661799768833067884758254116942698969945051757076350866277925926575902322806356067629057744610073510809198329964289428188944595847346988527048385147253523038435519615643220858438823012579310072748014623202076339920844353846167589638742793297869763222323961361503749081696767595297162725186899178148005278272563659890506782569990968919804530196557404865681020261852878931203824631417458027674060799134934442767893183094071190367514468583367378775798825187262462666239412250873459098439102323984043098764683913574073359735202839844457749956823341441730448593111781040843930028554082547433587853093267386116673884604971488455692582823126577603099487725419824814227276850517536438487801836061114206624311500283328361647170280187532002564927162200783186705165488261354692963147501299050795069966305348243203359273022348268165726771377310735580562343023493435958361529987984811312117362602027639117461402524288091120766276956629981863319884134063616213285058204349519290238038917531016845630475933153763495013617039873289963952918594332632881545066257082624518475586642125344543757849746762911068945658468801134334545500984872132583206656225579077828253559008448202037608200181994701057528902767611194551136570075614118708682195946076776719598670437195403658410593246499447931433439212460696895805309602657446314562282356897765987540435340173085594427865543122844681333813393399756755855703370693715944663433964)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [696978715322154376894088127588318923494407,10385851581424081578169382155883532,22717170333583424789525594193957901,30506011840789780536690616122512398,30507259758095331026126583596061713,232141208409159846461412399,51629113491055608207968120569771386066395663575893522300965966,374785156793719442012574800,2466254643221995685269370573905,468280382616925646485327670351186534470739,2515764992124333326563903804501,2515764992124405384157941732438,2515784337298990773607721866327,2515784337298918632445968389208,301058983453634264909747289,308312538371322039957984346,278084522940520851268703323,2377115705658155273135950140508,2466258271770738362762127217758,2515764992124405432545580160095,2278072040624667082946726859873,391706724409732243803739234,3644650234838908650420291540068,32174472690159777059941,30108185147923100734566,32173968282603196322919,32174472685761461818472,27451601799733551109225,34535439789602838221931,34535655962384952005740,29517817271173190390893,29517817253581004346478,30107896891158669956207,31584104822205691008112,26861305980577678693489,33945288085635041662066,295009336624982708357534835,406215605132538870822868084,442485446296811935570007157,360275538129070279925765238,442483380261475680100226167,336094069753274360757032056,319167042135229309839873145,423138205676134613663028347,253902021312832249476519037,406213243949297436000261246,411052636774753270960886911,162185370026511245363111953920644093065,3070244848864345375677988148362,1257819624170995367112986006667,3723878398533872686328894493836,3723878398533908730530352501901,84415795567524424396280674722102875278,67796956609947007405797159546214552719,493256788495342665231176848,4278446517043463291804777190545,493257378863210619048629394,4278451353337037569476274820243,4278468278593876283036271449236,4090253029095270880087980479638,4090296556919147956344774661272,4090301392622498481251604567194,4090301396164705704361229620380,4209121874843481996410426234014,4209138803052015969734732485792,115168220323,4248692427096181505826641581221,4248709354123799555275068380327,4248735956100614165207198209193,4248757717651027156438692467883,4129915476241102157048018441389,4129915477421837873158001595567,4288306508353313674623413556402,475112864947218479671547060,475123491568991181428036790,106579530935,107654649016,484794307758040261008233658,484794898125908214825686204,109800559805,109798790335,109798986944,109799904449,282920816586847326348252354,282920816586847324200768707,282920816586847320442672324,282920816586847328495736005,282920816586847322590155974,282920816586847323127026887,282920816586847330643219656,282920816586847320979543241,2317687329479453339226283119818,2317687329479453365614562579659,34536232493511633540300,30255578934535570724045,34682797512225863111886,4863988760683451601,4863953572553266388,4863988756925355223,295010370147117766032331993,423138205676125801732084954,1267804147680352996499180033244,2505892906980683546669371757789,2505892906980683557664488035550,2505885652097600298778958632159,295012731564541987458782432,1901686277344567759719668061413,2198793095403964970727503336678,295012731618624756815860967,3723878398533530386369204688104,3070237586602510439716138194153,232140618563834795087664363,302264663006639271734514926,2476148492572930182314990343410,2416735833167861145145346495731,2525695107773648276458404779252,2416739461273719756116578145525,2476144861072528324441068770551,162184964378319168934655794120283395323,2317670402747001198388252251388,2525699944067294602927847085310,249913038346299138246847887147439756545,34683139858365310702851,26861594155954623845639,696973397598874853089400212353379520746764,664272391165903886098524722651838063973646,3070244848421623515705372251408,279812878904908069674180437794372588820,696978715322273227600782983254887592301846,2545499734240176183113789084952,2476164203885642158507327034651,2525624985795799388758018594078,2476109802223759500195002422559,308312391481982578569745696,3070273862641348312204681221409,3733896767834234999804323108133,305895276973859946664826151,2337456890013122228009368130857,162184964348604980624268238839980660011,264782796933714012697236781,166172485977601756558102564550025909552,308303831273901288814613809,2238410805652345438235759318323,295012731564508993519981876,3109912123005168592740819735861,411048357058066173695497527,504135645168392620147873080,166173297343346817027320409715485775161,166172485670591416561234960056685761852,10081102089498557185378438078499934931316118846,2228558066273847025726294824255,101211870528,27585226001110549700297291700278594,3367337156862788462685952021827,25151386309447765522154606459917636,25232525848965277569521101042521415,3723878398533656513547049145672,24015571418791378763220315990955338,2416745504574418062178744145227,2416730997464582686614689027404,3842681951956134581177951196493,284123838835811646958572878,29856974723800044570495395517994319,2971262829455368706821523379536,30586903770529177222913835043853650,122302606976214152304122268360259016020,1377619889186025468462363982244016740635991,3109858921414632362678089487704,470287197976725500236961114,287759176754973586400646492,4107742508908418397,295011108088942715088803166,696982703249649489134464017534816590239071,303476393019612087006139744,295012731672674566862411106,19797860331229861278675539924784484,2416724951802412882353000191333,19797969280834683930478898686629222,295010370201160965587342695,2416735833905839001066553906537,1328615238961551985241418645183443440244074,164844069486232948137899918192171685228,15578742729772703643040896451089776,2387033729982698209565729756529,298640689741153570307315058,295012731618624760842425715,295010370201167567220512116,208699099416401250836962598248718177653,295010370129103360006690167,34481294777909059709349235788092793,193451598171349688572155258,28042438110221288936831,696978715159984189434856885181354175927682,295009779797246610753623429,3733781917667420008022474757511,67797605706495997293460516603259196809,2218641245414040686809516610954,206045917742718942024021449646495733131,2416720116099134423836301366668,1328615239529489181629569740785372501120397,2416735833167915194936870966670,461828554846816746537981328,155534929721124678267786860399553811857,169496692059368127202193871770322343314,34481304692310739782954165007095188,30506001937269466199600823354561941,29856964820279730287453196325000599,301058541308287839143499161,28883300220580402643788181124978074,2505892906980791652855664481691,454574999820996384031806877,206039913258080851337445453150632973726,273244834714925284021343647,2218658173032098639815028774304,168167626293139806569753700024512583073,1377629194593401295419422310638198220527010,2080011867345974132072969990744461946951076,37634727000958949561766,80427868191265314913304215336900892075,32617194547928806299052,305892768649057679571948974,305892768721132865795921328,257529537037775644066321842,2416735832577565334785567102387,1355849129268398212393925739957937076442551,30992779768966032109407788947412409,85080571794990405781694210867874371006,5620305079047159135321445132250311042361595332,23204334450932379557535878146889158,74445774203715787254945616538280203719,25475914804104092455817591959492042,3783433726238289540885537297868,23909772878988867474893,696982703330798934589699265315005591983566,374785156793719442013099472,3070240004454149668973682398673,67798741600669224645452894423341995475,1383073708244919693518825412260563230987734,24339485793635942417321298967958999,24339485792427016597706669793252824,30506011840789780536712614946051545,9817280530721006149050889617053146,36602664199287515420124,232139437269527187453941213,577178715886279451109385750502753301632479,19797493857452180447155474391045603,85080896402679367025142574303210149351,295012141268764590743918056,631635859755516942799583184777927449515499,137394981068106678619767303245672743531321668965868,3119763660248158914107237438957,32617194543530491057646,3070233959825051595825124316655,422248705955314,1901671769201714720458137409012,2060145022143431281212756727285,295005647150023188899534327,74445774203701278374186715142471095800,2416735833167915194939288622585,305895130138592277502957050,2476167837747515529981718926843,1355848464654430051048671629087049395475964,19554233678300153756698561294374397,232137076338487335522637310,3070244839271966386558696986111]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 57658146104846469801256902682402370101344245578654341411922182629487669678372925891488834514613786486324939896394505455523077320302646631847915151244025546545615192641861827833413701868207468414478187108277101085206744687943556353650314712565497453435253853108988958416981767876129155256534288348244490179043270846385631879802404949603825152114776658661867399655031523726264334381952335165194624627620676577524525605165464983244575722482120092173169277127655958810558879878352390220305237203574268415968410955068571986069061310396148074183792322255803813841971310605292543977854575552364887151480686130667360517395870793473158538071064588506324285316047847285536489429103070648463244974410622531868306496895846031627686289907184415556994068564869220002875355246414407802228207300446259156135751136979662810797915653741398438634916058728050214813290692605257545950338714829822955408483110311253463687488696345548566839840221795405049247010149920081481918509131369116613634661926065407575090148743190013168506487071099034263114930894585475684024027735760760191184506095596824295053744644225564881457613462508146519800408857446977252439545908430482384073971633093852894274697232167491007897507937440595682056126134205464511052250648421050381784732741988603324064464733310025511271625594000214155153466822325033802148033746524866884948258836895701051970734676469878955213904539346969161072701576735339494414023461965003413117369997893578331393211749929801200815444611855925625052370721400003574990275626040091358685424079442870793650937239137694311051637016454230645296721543425035338368122933160674252702518147026644321516757844456535695779005897685062144495549399185561734729636822895135515790268899699373989981659721864517282153167630447859099029424810066757404869380783377576569247645108362831782797339168889670181459249398361743560566020498355327198513706676656712956804972229277993960458603912819318454381364048568345462402896357602186597505508559542285414764256052423765451491220730494211416862204020889073498483145657057612645874541532778621816468035271538218880761348406252361845892483659597943934177523419284729235512573887002771228791463849508891731721163745835674538099399571885973657151811907484282864719095383337679213047319116344644303408413601496350821005426674699832312335150375285036234223295406026780357353661155779768116010562897363586517234720756032394965085548847013625536420216893182236049054701831898902840757028771560426443514426683226583630569243325916604247352234169996054480974087294618648675971265186438209125891948730964116989128311804431289782794681559470557847428588534236899883584485884675233976582901834936936274419727450406893753270691761511942608707078073026946460390406484897461563879233744275210031927485201219363019725990459638109947441977736341126978997385115294361552845208759429456853791956756040537000551839528189649338842978175037715231207563804608956767615965301062783537693026669304806455727239789992966623617947531411914182454251041839063447085000316753817608619016229739179336389575079952717337264985541128266786365212980413224029125835415554018265865164007484578305162665725419237703280094714012779412447712019659478164014973284597742722493605311467236415123188338979721925389920243394675616684021298104892901510080012433195558260374975195429260645448543571933538008198985450208164491969685286494875078302079256679879959859157501856266080308138198965393978802065932968478216971045570611427377548368738482402954531342181029192593871092727739150775162344597883620822328902856169062061912906457713659710231592854666499084900578606464969505897447543047213973017493306066032641834991717643598091233955267888508928854338092074552419992663848903848365685410615743269031149806215523117541658558271404916815437519492372686901897140187700807806798494369400949617429829085042053357914903151895017799491478551774540471429810184950077057499428617175440291064857430568139675402534304008100902470013)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [23041778062448813709110373809427968,232139585672315835429426689,1208810588607133381217317584812089359111684,479958309151519384916858373,2476149696628070683185024570887,302264220284781517201020426,305893211515041631793321486,307102579966384845933778453,91545703958,302267762492004611255801368,285334093019179959473772059,3070166259093691409269766526493,374785747035484401603122718,295005647204103770776639007,295010370201167567222085152,74445774203715786664649797383481398820,2505882017350193135371082405414,301058540515579529613907495,550804898609266247932789832295062168526313796029453870,2416730997464582618444968105519,3723878398533872664338930374193,34805427028982903952681496392341042,67797524626382444011397843746247808564,3367337155682124784364033807926,2505882025615091126907235735096,3070196483124643542324197758522,24015373314535170207209913720804924,3723878398533818623342425708093,34387757689040325973566,27585225986601521151314490605311551,30507259758094297918360070739727936,478752777568851908727477827,34388009943404070901316,1355847134777367443422545915224913008924232,3644650234838800546445638768202,10304058361208794047365393947498062,8337122985604165219345747296945047621543321147994722670159,4090301392622498481252409874000,25475914801685945668672159140976210,22717170333585490806856248589948503,196735561181581219042491285537764316761,3723878398533818590357076350555,253907698650631610280138872415893886560,24015403061363887644775386541299302,295011697808224143180666473,2416735828444972180931950581354,25475914764209097524518883861436013,307095494705136548119058030,17039168740937720102929153071932858267376490097,3882326258719940343936451810931,305893211316826068484101749,19148456740462739556785849406527096,32616690140372225660538,5709682301696517132684382637595283649372755584,35422018535405181605506,78432889818080562102233055728447395460,30698553024673011177094,51652612997558112589447,305894244640820347361171080,2545486433547042891818590017162,295009336624976106724365964,305894244658814945802753677,37045295993893917234832,1901671767873459075158502282897,47815762257045511870098,19960278086147424687383575307228819,442483380261466868974720660,308308554216915279507199637,308303831273890294772242070,302264220284781502705276567,264782501767774642820322968,2416730996431420777953210046105,272040041236183747312162458,454574999820965605759784603,3109852876490368361153159927452,2931588307957733810748174931613,3367328694677325181649181906590,4209142428500966916159241983647,4209143639198070324804252407456,3525793483957514632296224036513,20690504260255653730342107614418594,3723877189607999037300553324195,1109328479248702872074074789541,3723878398533908750318340183718,2545494897356216012100217345705,4090256657200985369275139724971,8600633083084024112648552952436396,19797969280835568923860868998010541,10385792168770284481460194453001903,20284578701906152033814639065142960,9087618921352024811390322480584369,85080896363065285472934564519535351474,85080409535713575534448336886492698291,85080409565416877166995646704291878580,85080409565427757499354152972433266357,253907698650631607918955630976775788214,57163132643667681455728475384666265271,70456386216586847059251190246918002360,2052663664323876836022251746954880496637625,555392668548685893131951695983097139041978,15612209517943605191394862202922440310777484987,15612209523925131172426983630989572082039035580,128617809089700860333219428829049656055407378110145,124232813523199499542396869181042300533244967458498,1017711554404873293105251045721857102048736365873600195,9244375313765968602896380110397918853172734368122965006020,60664682252001687756168255950697324383790985523155014730847950,305892915610443749014705871,37339633152170874705618,276871612173775768615229140,20528215209993975317429251595048664,2416744297419774144188359546585,2505877188731221047675273090781,10884048715314325628384766451984207245547149022,29856974723800044516414816594990817,2416744297862495935975951341285,2228535088418015971499210839783,11107099725437413249634414971590954603954312939,101210035948,305886274782577214113617645,15578742745490510257565925365520111,32174472685761461982962,2060180080992452322434877003508,2228539926335264039821157897973,3109858921414614328486222698247,10304078168249422613473980783990538,149555107502112133697378280161702844182,3109858921414632362678088963870,162184964408029734895685892091933005601,1388501611495893949047957630144004122777386,149556162444942948226234209606048028460,3437771711310319873229548108679814701651705673963084981621851567429434,1355847131207257254439991392606333849048910,6302379014562939789530067000609428909688304415385437771643,82219012864281982376934058461903703322389391611775,232141209219807778851166080,763336833824989637076031514243828459494063834090444692,3033323139537083590632046443740899667182592762037416298800566189856687,89161948648101337708516234727276446338069292160946,281713808976377404467910580,2416730997464690779602815686582,5068886335094622211374066260208726301335789211549141476962077050116034,162184964378319173952674655696291108803,1328616569163004391092102306950186629339078,1034940113571292984876174409061951210240306800647807091218016702894050511157875176785985837055]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1756169975645176163737671344296060153210700842806710275945482052535992019739855052992098499101357407330184202593633312338381500093887639397175348106767289908317171950346855514631769344393756505049677948039012499698444930387301345273142648120194611419670312600217983328201565767107352356009734526961691017231810443859188277198104191487737252602704395298768579821981141959748228605332331065001394254038241888180084738586595525786440497412745087691748295558983385672294503774708286927332570051510303295748680470549497669747984598502069288556596410282896912014996278029841443445520961379434942374774972823223189557531536045164999929253954349084351142237808052067534026790825645958999257247123256796087397290075008628832117063772399162973535429210651599648408666358766486510104384168810488880834719992937047655004328135957086298966046522457509343700031184561879832487754936174500574621847164856897946226624775764093241992562014532047195234795134773586915586305372084131073418584708411376924477573703764927171625732189227637290920347017531285310422271161902767340704062099474659460550400410305406888008181172759080548801426777264628517885569051016589885377818375842808558078348225582297543002790896744152312701594507327980689771981275798251083633807667974101277717799202595699597855567489796414989313310812889077036162509245977784129703286059661273462188780760458143338830024744835956960719916173362709587282595536008291180254441809480016630455446552527478969995734287086185529473869483093823366708118990757984938977760464384812848789340461875702036146220846417800929623186072796180033343666358781816463810913744057806445200217846296441069072274871530486528509877466441111926660220225098875924184321454267722880611116286120164593449283420320278797112262322176423031941088931730902528097915307670009945706192729697708241136964034174236947888120940354304778650189537871419203211152167200212679209257682834203635167322877878292675378012034069465618683055588610118392211228979307978778581850146156701756652266162668029214458399995782480609533993636600879434190727019144584061437941478300201509565505305280341889189722971406565427111474380216596645639607078321655246361666777139618043852560887055948705729721876919667293823494141791915542355544991886601879026092198802315770175277387684550725378627955292000154338425669927697629539399418994074107188410332703498392249206524302186712223987302420115346004396502655489718423914413672447915727751736475064543661442913238409118930671023675420639289387029786946373361267269483929039870137130806080444195110661757948967003264597766354082687838823621334892885880379365837282128494174537218776433783634654276930759663111641916861844902806246254239582537001967667759591246227494824133131462468164166794504154479679818195196295322729770601495489453615357375722537450582133743313147715428949748978708563934663741020337190243019148617483709141662018396202545755289742992225716178788067289384441294427925004873497441007140268280616874822400482918902172467282253896849303811494718274242704745404472396794485654133823288128296120320864813321683906213406650873680508056115598148329461219554187837307535698163794848349079509658179978377642606874946287555539564467901880087306497186128193406548653896757261343106978353899190181218301766489099496286022119196241501892415168537849021983688568020300186247550916596036677233029279156040702745710658101077325410284780791305807595582829927017921909205777921941618802872723982218)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [422945496630735765056757143645447938237157533337902585620298733760,1128483882054815427291976250097356114758292156196821249,2416681425749963746114091489623,422945496630735771268228305282579463095384215255196012604035963227,28383391812804505069454715494728203187663437075631349649805278234427693521,3464769508398987435236171325040063865762701547059386751255623284562431]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 721713975562083031945436728264276569698709507245952924495366420943420282921476912476510377211135286639199423210695175115525395634895276667083111377015461518075104143945859706309860480325901480284444456128772577087011175736818796712281203584580596904359502718805362106527299311394697749188549103989158553918800887158645638632031274251502557951267444708466732505464995084208986823147886558177802592553715997508054280358662597836580807792208057334524403091631116120046873259642989212788584916773253420345130170246081847624642528668534299876388300772489275006239851426321604346175803528710818583224081112953561112355684189082650084241228353911742129353763218718187940376492706234500774110329665403121812678758674794731189141073297821050486786364300791172307286416420111246364320367204743277110420129790474879132410542093286577271114703884688825667345708914951281092438415717461605864863522929438211136051815768151178775756467527873240056648568428189870190219055510966521494963952707237574806866860098455740592640003423413528201358979635065355390446144910176899595364760388020436391010313251877025577899185270693954740770156747682935279548700411222335109878624618838249497806525402528741098445273376375027556393936167558069512580897052405798688456685974316647178101090028327591369258092139499287815510843698698624190726208852132082009878522877378601894026424724236859042974848411453613756754908800752643211137302709992474499160309998591429200992418924596656593588800222560293980050466605220818713084239078204657633538374495392082454262615640394541692468373966436004525933884357111917448582095604939172407983836007350935659930351250015270412833929935525552662867330448944359326851075149740140306158244500858135143274690390521070868909778673409781635978550778177971988877601122885960077967258892905679324564176738170406333130124114752542879637699538456407470109476087153435125311497556169738790242119104409100035806761138244105749895318090014453757706303400028808020025873602393469768113382018041721176503210710291540865834904872729163142526218539713161574622526445687873059432205789058143556567116608540551828131677586934325144553067167204477742226490757100856329470200168229489611096123459883544800022126645635672408117368654170994741320908813055846458112977880474895117140750807360733192714196982605135233368619620615585294075992179882321678906327449016482775240593308267119577227095360566149722605966937632609917112875185978982868983429996891547679669818054829738677915121664971763292498932844449035463837913657093397740136457506105747681288480819008589866793529987291015933794340149763355457606136700799579923812036633597488784157145273923844310616723895306701428195625288440397359590834644634048050166588616551395290653567497560265878521459517376877798639948812653)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [51629088944181611945361367953340404716868199954242985142262277,295005056854228226041059846,2139382856949714265776266058248,3070244840157428127491186432521,37340497948865331534347,272038565226472660842093068,249914336579042632531460572692985715213,1377625206260307497829171232939652799273488,305895277099960736231201298,2515784337299044816803250313747,2505874764828293120124231490070,430393531643407235837729305,305894244640800547561445915,19797890041790804217986280237177374,156867889997223168684656622728185387552,3070233967941727076852239112737,5709649635919088655512741982900857830319364643,374785747035486605189782053,10385851610443466391306522017339945,461828554846755158048348715,1328615239042711351141929650579851876244014,691528875508913310793031386910261880494642,1822466577016127052733388954163,2525695107773648283055474547252,2525695110135119790055116446261,10385851611655196043942966307625526,3783299521305050719057461844536,37340209683300512242234,718439137972325438336346122180994834629838470551444029,3783298310312817347042902776383,299849025319003227543575104,1306833179064279535551787825961109169379907,229721881895328943919569476,232139437521728770345245253,379621450331966117467986502,24339485790008722218605243905120839,80427868161551126602700460879222708811,2505885644570463909020183927372,1355847134777387254089951940153198919031373,295005647258153567937763918,2387033729982698209564119112271,2505877187107439153046144162385,2047307549526969251736977843374402010094162,206050461398655715811387715161016572500,290175847027696876595223128,307095495515865831752833627,24502408684908899884795727566805596,1230603282409491843918266367004386586008157,20203696714369596246749858442812000,308310915688318925056416354,19554580372846190014905901355571812,17663899846303076964073697593491385225784400486,2416686261453242200228716780135,28558900489821458297997686758447720,696982703330798950301011905231397888137834,305885831898583260891945580,111000923440223753814856438806688111214,2416716485631804297076852038258,83492838003,2416735827854622320786284354168,46934463523704168660325044377131432831163032490840991603481062705870346898,90989450219106941139951433241503715519844698823316,212796772756637965832395413,2505894110002878450161994766999,2525699946428766116524559080089,229721881895328937474759322,2080055731869835063319260601358853244459675,256320609704790988579183260,28558900518836120726630940724337310,168167139485596337773379436253798210207,461828554846766162560096929,1399407930690388775603509611770934798457508,85080896392761338715454327031082392230,2614665985904472213940546443944,696982702600533162111968560114199327709869,1377629194593401302673419950183742298004142,23285474029140240649479316111661746,1377629194593401302673419950183742298299061,69453555221710899203598151579903509522259484315457759019799346326907727866589731198761227352328313543,15578683321949887404290549089311433,6228819235545651023666115979687636001254191485167158631130,11285505689684439071719664611507734410438908640,696982701302003327515217303217067554282209,676480567682855137608714234455766577910613587420999506403634515303093092271173475675321896606712482437878,124345623738940582522759447559951535770126931572348305913299918973597605764886387838950156,3070244840157428127488770415373,1350402613336522240233946066489203585817359,1377607923699847395715645959524531767876370,29856974723800339592247008747100948,29856974723799454220641849069542166,3070237586159788581946303748887,3644650234838854613822638234393,1045417885457652033969117699810419135355674,7601540085918316944759636296580810372331460348137475087133,128624276387480854167262996789136448477811091905312,3109815400085126236027799542561,3109815400085126236027799640866,4558194811560860452,2416744297862495973359346686757,10304058361208794047365393947597606,24015403058946036005546125238115112,3525789855851890215112350800683,24015403058946036131662312263228204,8564063334952213800136677870360157295491619631,34683914569881133914928,33183923690242615170442493933329203,3783299521305122741461758974773,688503930150161505984585270296248130108524318207187767,149554783003363098046857593660636437306,85080896402679366139698865363563617083,5163145749147265687152754696900655860967540292978331792106758263216962,1143431753061891645018202707665286334998234207888677704,3377206820907361338047317941065,295010370147117773816503115,4209143639198070324807473797964,1377619889185985844709700293164786056698702,3723878398533530359980925164367,28883349732136901950712539292801873,305892768649011471092554578,85080409565427757056632295203404028755,3783299521305104727055732284245,1257893376614985299336512183132,146896732600570261931059134124626910045,38569627425431957553531232476618312580484726021996527634029408,27389365072882642821023579016502531767010423138539050546682115190984448915,164839363313440770024109493701540354965,8564433587426163581711365171912572336403159958,232516745784445669075200926668685464286952441462506965483005615118006195493883,67812783377178384758052705571633912489655933055015708990047420239800040482825876171532327082685078527]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 332183647744465037836917506515011735466016610177741370708040537072986831143040389041615382034676721691751773622300113634810435744384481296387279538218442564200555720187744900257023142671914561150933807553155635665964596276941297053916746145800093691904253068319159839932559405213765958808822571475386459367736555466328247377855186380256225982784009370048725050090156894194333176364396363525746866603958456180290773667871447743299837611573124322325890151078049210029415442462554787382891519668428643059951388234663300961091248896676695349472083914041112261973390146554669937071415233201498218455273697904247899885983722346393268133996971782742756905370462129693724506074480839103197511576001276394007196600156322437408942919851096488460140633970066650365522682092638520843582087847035928289450357585386056857444043830437035136772834886962843193175952057829072947271460203653111996735376993602791416116389760936560880215946680077641914308281805040311529917026504258220928355884387810537398623295279380731724178277508325556819025568830371486882657826631525959030049379445869109285126866898742248070745819831585016193877710297891044536950356739693010371123637105668749912866456476321015079995131016149119682768951102779788866306553415826587930344160964021299557967493243939556002728274414104325337797564802885071255353930367910399078633279711108162546431637152479331968189529939104960534261237522665510207487114767416483118670984476769661280688476296354156479893713973747145270055916696466643945249137544909516384450672896849038067044136322281318543404347483120186309864072000904956337246542253416807465111034097064376548951407009677953803312807890713860641531083588395577192917651100710728228039920728488809680841904310840437851342143913664739277465060343572144187592710084955329667060860332041043567719925362064050784720866666517447346086812733953373682661881865684770902416290476063900326712481089179124599013541637653495820541536128047399273048765682498241673933538119465541540756680472962211205133189915244823599357224679419272268759427327186062196382004207166966912205842855723597587772133311642904398923771707358092419822248969870970044887681569153945044792659389744693690997806752899973203978826247336292685489262499105293309605809099656547234575298038664024635797814108995755723842168071487632861089075504243401733672125927205296579482453318584260788054273044792635276922204119464293577552847133118173691822581101985608390462507378129383661667495419319332983418573367143241690113835904104124846046716089283222148131356034890022026203868711505824670346056682007921192293248648829436133166037272907410006231624544580588679099179355142491681912676401837256519458875182348504097460819917910309399038564337660285753194117476630208382361778335926161069560481437736405581498385324751955493111480615854203478209310673741689038667580630128342915102029458281830553088557653734220590732423711087380592263045117454377029563414281286419431290156147382215537354305660770293260277664419062643285942810074323787611831615800475660476668670445293314528822343139753113478739816026907758277743970242159885333555811077855794796618167552841585271052065805879775831334915333678832989112121473489045439901672972168008609350524699326877718557975493138722579822772009385900731576623079560785514620268)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [299841940742086534714661995,51629088944185631074864027936203294705009129161899972567669962,1045415228786829455761797949068030960082123,1045415228137732917650324074786775141326028,75731663524217719672497119274487340461822808748589907410361549,3892315606715947087957032312014,3971543769230211425550576262351,4040868417629307667988055334096,3922026173857911161597739408593,3971543775429326372593704377554,3852701531657929866203388452051,3892315612915062035000160427220,4050771931744475763144120212693,3931929687973079256753804287190,1045417887567339584087673761923824240172247,8564172228633103999424672596437389975788592345,1045404594313766638323340970448673308810458,127614975214273275823576868114226683099,15577999904083731588509743625510108,1053660842088895054864968653201357962073222691227376861,1045417888541014099398050326985730058034398,3922026176366452178438856744159,8337350466872558716764393869352979835125390728085119311072,1045415228705749342203498732358870035995873,8564041548904308061391455853815049676640099554,1017742977359196276095158683247372732075721683496017123,144702668009161952727261784434052576851353213508836,10304583293725074933882804448828649,168167139436079947489345370496392436986,164844069010805937528557847453176012078,1350402613336522240233946066489203585359159,1045404594313687399278428258183578378345790,84415795567524424396280674721834376511,422945496630783671619016416292997697144710134210947355468270312947,20528215263192466782627331494813173,59461415775209609740936331674086731309069471501458323752590840,9023908477219271235611990726329083103990123674870132907514,470416768303564019892139387792612940052040130995695475906534889856996143568348011887030878296964986181389204265836031]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 920376245989880344258910615785176297030530985499769392019018313261158587147491258238979980998296052179289145353679240057499209309333155654187782728439437281325991280245869246683133748258645485063807468763128943658301937520535791406004203653626542724312415521448023184921809552961225058349440148095431515780591902827853325137031449554139359822691185838827760833727014512158953533645295711193972877115372013969137721541262075194295363038088032335272638989796199563196470342582037235423835496386865862841955202365005173038943852371738289564039558142677467403558586053950892449820564655936694392403120987688445534026379590586014776843331347179605602651687661426246394418697707866377463489070187146570595821304950874477566077513715381662545942107761666772116776393650617173575006749723178411816355785715076025068754839227641001712210111007448501184990389090657544278159867446177487756594682216967155874611321719103367180489386502291106766312497076423421079219763627633830953361145154787794538918837221987317749811755240298258698123559156919786344993339321718005814440388509264093403347955184086361569960471713921497142601207684144301505653463037122255471284723954913077684272068120175027352370400393389220836702538679524717219984980524178829131759287397796350406394287199290221667914118798239057279918716126260509646935585641464159016180961845139882373947533376034630857176280978158610088892327775293584415348727419575409928743418170372714155161188343533368763662240738219528850046340569613594579246480628048825419394263156418884871292478526373884635475841512684975876873509505974859465102417569985856786498391739665907088321524108226651770159600534173344196828733695798965156290704233774410079273325940410452915170935358590955878867254157502734627699575065805772310970644458924430962647758691319414663733997042435245650539063521550227171789669598656094002920322944919270857145462040358330020531320539653509459596344786890275283675325144291323840578851830929170529038240625002944559760576644901091576331448608158227064289152186153934125376920632547221338500694070568669963376787148518221970356260309026890795089019908990922949347586909934827142950181604572198431379946256370750614431473535218960978053800853052987519924140808782534154313003367556637239324564321661980926904464372730926207705546882945271481634236752624924487378687769918653847776324007771438732671458897072608801672471954963634412117876160533950446138401158313609208907154002744533358886284719484542779500880260516763921150869535051625345860107630826655968087866511416563353790536623665842944127852365287855745027758671250665188349931239214002631810177156868012210129474016297751913662432797044529116264381986005383508687684016138259130854073367090295879289589069098742976952051593994465481031013069680922640252063795358087684767866410133543446654072435703910806496178595557503714520506938506905290282358261161983799412768010243030790823871145)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [295009779797226828402892358,345588220208038449806145648063728590360377082328464350276014441897768090017378,1901694739825431200318865022563,232140471368281353145556718,20528264790459984392395556168670961,47376175265213785755133085410894419058748863110484236117553880107501952824,3464769508399355317974328583405453535033015586964230927133576920997819,28558900526089675608294316799991743,166171430985292026674336877205701435330,50824124038773647027844409195126197413321365627007549087457227,42186938441092325224119202158820585018916211053492367298802339401811533810,4206714595820325312575296747135319211636522904736559316062243256249608032079757227553250565451520690016253154469410447359]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 41467042282441018996911825423845988493285131598940064194204209817405432362866888813718025694922409265325441899260540700419323142767242680103321909035955465386106481509961754645367368573922003257883197653267116175742335095202908712925174885743596753991600953579775140755702529854459218755733669017967876100803586451205560148603858200410611382896853599866128178834144567614039542273748359988168624803573942320750739474969040923596077249738995936899804085227917297123861593937384680966237269073592159160529349709785738293334705013343879247699588626890710887377938410324920972704574057926808528080196108606951771317110978175158470682089714810979654720052582771053780663998575236415236459375445297874785231416688012898122075662663496852997432340278193170062484705978317985968871867108254959689325850936345227693168596406062116193204122575705257892726091045262761338568169599146453554645132109202656082737374158212459218678180202477116120913959628160540363287075752289549314171866263566754477625767687352030396993879741912414704666612058942585968932757349467009901225436429451119515801016072211642205806392478711617965635478058316885541617950891777491597252764362421747958246961447331201293302840215684579822504587203385131594614942481326563156014997477296720029687212119724339283318271883101468561025380380537196801339921559979129290652999874180941975912037943901687302861895655285386599110207873000636848288536030805796356406145240508488976995869401532934804246010885553517638094324269116033330907661032007535897558064148274195748884268030748677838763139580508069794297230713570362490005408944374064194787903381729348728115446690021589031495327171917767482945214718278068171312586993075237324438693660000109000533914374410345721642796173934802714768119542388262060800263803870952802010117501110769099329465868690120885711009533613636180775382559475092070468979346015691631432608994052338570825251892529558764115819148240727619889403938026597503397183687569343442739449920872735136801188907969431097919783129554730784537111921307171394958253785367687381797826439929300320452631147890274821222898094128761949997364498885301872106635227820580423919594438943408106859353303193498840627021051473840700362994724374681164122773902363866135169532516603511942272120056007802056840297966297805826055461119940491167128467572593616297109734280830728206643119443733065202986224815067716979556036559955131147076224214705659177016369742718158814345492706909392886227005663162313514922928929923451692094165143737073626038976914144505905343941704920906306030679469713468115518051313923269251604165503099141579734889165024182335259677544672472712352241032982674988284429649805711605537966221661647903219464853336735844163631532225327585047522712609143752740309611013080338743165916)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [8564177683784798918624673400602329491743907873,302266581756288501005000738,3723877189607782855722345996323,628653450878857575508668128773229682174171443257155610366502445100,21203890422929088925989678425615360774471841943287134611998126286261395507,295005647258153567938289717,8631733317986614884040376320606225878517219363063309803580,290170533230531735378206781,10385792183279755500077183667576896,3525799527258447132141183705160,411048357058066157857316939,3367337155829698736953710190851,70156806839923882990356292790821387282036249731441,24015492194255642137883793501069693,2416686261453080059648357343614,93912765704200193931435984152273114435104598303103,3109849250008075445639590814080,18093989320935847619412965905244545,30505942512520507732433790361706882,5709682301696517112872505862614483629014393221,32765309057824266592647,3525793483219752968948070621577,1709784646780773366659653855012436197450122,2416686261453242209030447604107,8564177685115730676440048972730814321442103696,85080896402660023916952910240332816785,2466273990020326920764349260178,664292329748109851069134687919590429303187,642511599809138600658772494793726065516948,3080108465919231488580385448341,411052931922660649335398814,162184315222353895374032518914072781217,2357250631572120734163748757923,150907894869629232363822154123395178905048761049512,705960024374928857476863764018101280257618022950201321941610209708,3070215825937757376390993781166,513810151120622790387409327,29856974723800339790458168908751280,1017742977359174497359061725482584700300035361186455987,274490611761449387114373297056504291766,37635321559668350362039,31436620943808122167737,302264663042668083249226170,28558900518838481963915570269692348,2416677798529620899475105620414,10705517505221739459450819668874068204174975434,19797969280834683930516286376944075,295009336552918512686440910,2416744296976998106863956566479,696973397598874853084086703286658026480082,29856974723800044570495393638949331,229721734285345357396648405,20203696656335253334610537183453657,374784271350003903954624988,579274657343784501690655370805927760746330578144090486994442527199,22717170333583424789534391629160928,257527913670236370182447585,475120244689819433395429863,7601752614930038711754403002675001098338434813252111999467,11107099728096193977648654817502880219724259821,18421450109367996951436727599666511014476194287,70156628368618773996630263210554365191454279803376,473913090099949039000691185,162183098000445252827989659291618386418,3525793483219698919139366248948,23041778062448813420871201564533237,70157743558350459648267351412061903904854658720246,10385851600766894692003453246677496,30992789678531565876379096182628857,127614975214276902601035712001750802938,8564145012689565923378682229689880355033719291,2416716485041508486718146388476,10437935793404986206101029232556688203568914942,25151356648452781277227803432657407]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 114222654986913722402528916602396827141729515831656895811519538437508563483733603031002673322187519662121605501048738793646872844918319747439055099063835147277951422499719960472095652044539796679094211359188265740630840216008460785247223919832621882590791761920706592492756182425424829106721873168490882549087862563787941337822433079449166573815059900729806634840267029145805523414520867721597186077305940575430850061401799297264134585573254326525462326172728243178101630046158130391136180499096704109418562782846272480200199590650847151020883087077967805919679892964028529539652374367939690395522902688660757037501077744105085479064131377124003052562667258909214843912945756729219648023729201437494534543923888291111411103783491509700914518130193944403287954593939247925932806852855819619924136102610631848389077175413456362300582460399593953609581969107963679230567130042893358354979735085761269254802983623207092002049645358016550849889505543349053395408754991225193476220893757649125675220455212380905310880230228040743212111833730891356066520791559939873845837151236640444198004090019195862877928171721243483243237914673929384406449051869153842020986653171501182549599761158468670761230852414943106307961633043926502268128175541178803089218574348708181179652158477477878005004354272883571245845084571720484553045278914922805850018937589592515141030417491089054376329365616937307070325594215584676255536773503761065616103331552768552320526825565404002781976609840456764872404556222011538019770778924725534133441698411057005210516863924857626879740450167292149103110726672610423298325548846591136134126746676410114669726149563623361308616996423291047972185388697850067526955013016329843789807431224895888426667415263729867309385042624957076664768479549343765343493315380343454196584571515346743938664421242152158300488380933005337809641538020739864971492191366085865171829187180581360343098040948327257168149752852484714734224113122484319500901503358866301121910405840815671174942033478879057056481681033954269440507317599571203890685339452541503990520286870625749052407891598842025778582652625632433098513098501738181022331178381753815300006184592854676488195357713287175806392403578156606978243258507505191408589304780331372140735423019318065497308338627876320785524183948387054509860962126703052081654110131471635310110567579716021091785710333641987886207899182646146092005550565865199233459188267537894779634386840880631321648094821484503432569215093104959931968578304262397383114302810159434630977447319025190799234184281174149880920764564350199318674305022629377842993380863877047095898765308142527879459885355560653116997172115890406161229120928250177741718020441122507543944039277012354804989081588680992844452461123425877341418952735411807279272634555728275232028783270561495309823326547660611624333320761901800878939461252333776212641074529122947639455619506046416296347921640602851538439043936074491283179996398512828828293246602873678527531690137184403074234933639647084469857007042139605055494148572866308244802793290754469818754202235696186952997665877973917137962033744557944201330757743721183620237117)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [31436512846421143691777,93912765704179590897501317956243105425670252962308,93912765704203517001425446441955373952755299164677,93912765704195541633450736946717951110393617097222,93912765704199529317438091694336662531574458130951,305895277099960715561476617,295011107962819919183258122,305894244352561382028354059,295005647150034184015356430,295012731564508998083387919,308307963849053923833487888,308310325320560923475386897,153551437575069246501986834,461828407164722774384026131,374784861591768865961189908,295004613916182279050863125,2416744296976890128236850356758,162184477422205972824627250504228938263,2169098254481609867387779129880,2931588309728621241824291496474,2387033736919700929538910528027,3525799527848742913905338262044,10385792179652536075982462998848029,1045399276914926429127296552780604568117791,33507134947786305012361049418703392,8276074915343749669611879468180001,85080896313541645765621162123046724130,84415795567515961472821514555293180451,85080896392761338567880387636350820900,696978715322154376892464543856469834506789,124236203214690940100156617822187967494631274521126,2248712171553710565360928662068665895330343,15701205613706158955964721287682335274567148072,927948317252201991180957397785056097395277044061610537,927922373769325798920854030200395931908882486769426987,20203696709534335942368281015362094,51629088944179054317528709968710071088600711891061719543226928,10304583244158525925768669290603060,1045415228137653678605411398568069415871030,2416720116099134412842527728183,295005499630151183516181048,10127670449136593311019204895258464452118898576031705801273,33507749008363507558419750500344380,155536227854777356755579282400940663359,29856974723800339790458168640315968,297428074212398826846364227,2476177510334555939558418129488,29856974723800044444341829394276945,2060145019782139935793348878934,32321956572955123753563,232140618563709448882528861,11107099698849851438279556875300826427577115231,19797979183146072394007623774642784,8564101457212512303560775245461622608483263074,29856974740725743986942751649833571,155536227854777360888154419647360279141,16876708002055585573992883529359976,169496367451656182199325760813254976105,85080409535711157093089782210996249196,3109852884902137712962876285609,3070293206782627719578564240226,6866154746179223901575178622636254145697880696899511133027,6302379021505072545073784865934507732146178100808964285365,1355848463761974304628870815185889101095863,422945697718727525266762996127076187331928900146111316473129378787,127827554275176354919100638862255334718568207825392933177524716313262181239522988777186303]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 168909912142111486603037215445296262214513058613447730055246433565783410581496694775105472956348276048857812289769820735063467108092028576469568548780324293240064984241441803630074846871542532895492253402741750081618601614544764077781736858260991102432084936104865235630620107179901233992179489894665678672135331442091709625780636488840315985853081376028324556476423890699336844589534532653083251631851623607373664925253897337660681744174830077509014986191577564610096560978558973700950090586005620129507627523764765008595401269101070388053575344348496519626611767959098650173431037884579131364840547741806143345345242825362555201796183901866588992904753270172703904012095703023866658004899631535201308031341025806767268724593576716719335188706070663478371190510118564054026042216535546816198361108259308285810854217992126495566501365338202650096779883734604208355268708166681560294575925665589948612980157908394681445299127443157860475347566065643416419205388553964565383764082706436511461181922238213123989149504982401842251073223393793347236500849957558366742001083744301803989612884641576268236487967387048100899868165287279385153347403715788330602136206546535274499416925017098416196700048818965535302158535403999938686699014576135345448857580320406444648260779546751493201189828989329964808960984203872583723726763741753289412039546324403251557526778464567135785451737827394107624278137515647109936146132726841689655157865088866819052059315772611955142534037191313461746503257601759399021912939546177125011828313573369231062940332126679449117069547514283204911757623078565925424775538122846063187692007119791379320932213479892834774228892900183485929655904387414599753472828284167631086071862535877833513462438042001269856596189469165810151061211896263280154186744409225731311410637484286681927738125914935004675508501992011759006636854705895008890508949346728402949961174026398963913071637950162522617077817828020194927124290518256408554016232078161493472662716662454174097410601202100297106220453219920784671161409044187205797504702679368906027494516245419085251318242998203786264304623986758105960125579472773450930680829083092022933052558601737559155079266346583572464303117578423565893055984151428674019295432733693465553177468284082927946321777787065203019321810475667704102262545370682506299031798119836563378045469824165037438916952901029806521581648773329396174646889920715658071684335440056322011186543832255682143643949629344485638363018386217887561301919071079431607057085397119160263108497545470773192189050710656057194722437004230729867688653805543489320968670319531823862658618092364017256613032607824027451957528598656376873763550451909719571919880353299959973439452533102830444262779583895487435961435252302915576896656989175319488713147400235575197263576572335217026395355831447887027270119114737823483892627937500336812180649648376181492250950156971110143344834694613921603973088618749056429818099871367759915436000520746776889875013922791968807997133243330989106673166635311558237195550485715603987408224996808171554733306375084735670973132702310780859913762449471613176234)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [249914985616125770868377612486201549834,36749859820935689577485,307102579389785553017775124,305891440447455566609851422,10385851600766451952113692179735619,87700268425097217133810131649858765921130615448644,93912765704170950104222418663215538426400318858334,3723878398533872721526152504416,2486078610583428340671041905761,147561995675193791893482961208871527526,4209126706414113260084251731048,2416735828444972180933292762217,162184396074659886682524567770393519214,3525793483662492838916586087538,336095397918854265183118452,295005056854223827994551414,166173459780896683451999504693614683255,70455412472758985807693058785398695032,232135009168202183385457785,33797804220431612355706,122303661740750168514241605513676727421,15416493386689754300513593473180800,165508683008697186391436011189112415362,25477222188486942923629927127131268,1388517565720437629326771277815751836181641,8563976214690183759764965606263517004880290958,24340010752750362510993420037792912,290170532059437488628081809,3666868704901923072204529734044151641042544093143043214626471914185878,305894243776030252389770392,168167139000267018580145671045872886937,73923858245385385619517095773011655944573661146160788500849821,422945496753392295815848923360097902000535006162992604928742958331,5665004582732921550186603573237286253338600701,760331620101897125381727394875684309556582795768145191,3783299521305122776650426033449,24339961177118580614634365438305609,123848300465470991410535796672194743209320965707359259278028932038979201052109238573114756,3367435087232964949126813754760,310731276336972353129948555,3712417669019834794327359343790457889750675175858867587991586895987158665209599826807995033296897468194828312227592709606,230178864605446999557417813841910386480166201433709007420251071689289998996338655158236136838603434744077975297692921501675890175]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1212655710868177766883311900074469662856765494286403467711448529073549052164504921652351295394382922076793890993411718820685598135603850419808168808176324891926810552329663086847573838685862777036599335984432597541553115833635210575340604558550068631698112298586568607260854548437681882736531149952203238538280512215629879654036710714761970519370140910410715897388845774666145242188254574425061554799340897061164908392855933014975513389247635682306577088372862980957808840311726968120182507139398693385031345063419620801796203752446966774321651703180382839630220851350399893731955459805466698360002918416236763621048653503790216384826178301148490014290295686393460618599265919916173690043356517925713100589609185954467961028044343699782603110362934669257311556085465724086065415351153736256537001533388276524154057320232200270154357754397229802882676073470532175260592924259086009950362892262037383584932428338120826217284794702798945540607012975521153304981131441113146801408676862188790737826024729056091733591515915065402379684980930682560944413689774178264165993133291278559916641417983800584540627621681613068548348167705066063771611107020735967492854436642045767077573968628150569730848051746015022674746610225741663614241966981414318158691696880523679459255231697574039544205107613301309975181119507117500246698156555418425949948900249624410841743443131014697838500527475250323480940488426164742047267135715434683570882764474096930621550304390013286971120830196363606483803414291282744549057070511168132468315769422048983379001329246989586123006775473251963708699367740538847066693847415856048536635903139123011021582014414622371192966453534466706268268225402803775720694969161136452689499895806781145171660426936951692875170749293669517759601957907812372892448168041440031921695875367089856774977568784245514535893328582164500869366656730940073196636965479110911624494225142467044840085447879144892345316852881575077013649585087951633614491980599287764405954374631762901484245079221611106308904082942967611215631570854135755399682094909717168367711991333357319350414270294262610590892891731241484027966030702597983001605664808601729047427990200170932163988352284724273514747723138819985694567925812100797879520287349187552305229106871976784642836723815334913161615785607778404425232837443914282021143171739269833752337846327397073232718650931856485361242767892320805942390417566786927615122546293818674545111493992365545542578782626235714363453404815666929877192215436789248721525983429452065245096445915267302188017552413277461341890239300171372806956554813072332468081529551036506375711983153450615658401425190007749078006754800996880115571339727441355827034629445957364101089378462826845661324519361166783252386694132216941325252438039890979719311488892590117542417585267646769154601547812357895857499338248024380952040937455594067338944956248303727439588730417645070779080234854154634017805828388273523917386579567444477)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [84415146381855834886761147115072169575,290175256731939309749282411,664272391165903886100738620193052010522222,166172810664551530611238906168535426672,93912765704170950104222401737809684623766808602226,308312981777792938081363571,85080409535713575534448358878604600949,307100218206544118195168888,85080409535702692103018822832827573883,25475964284228668315058909844973180,305894243776030252389246589,76738991254134389039796247067680256345210323833075318873892493,2386991415808124235677608486543,14006555826428095419675884380261923514299491984,2139382854588404916955612620433,25074475167469339587661693245196900913015239331695128770413269066030425269622117508760,3723878398533872699523302991515,559510118846889332334068876132647433976482716747665282610426422940,3486185447329408450459689592477,10385851610442729025953329240057505,3723877189607710771740029986466,302259497341767516307957411,85080896392761338567880387637424727716,7699832329545455500675385763673504009347192718197770036904,30586903716127367748288533996119721,80427868042647220530197195795442476715,14929646208587667054961133485565612,24339961226686310160317237124540077,51629088944181611945361367952042300680437764557773946103539375,422945496630735765056623339174255456394379485647489383783564486366,24340010744287881575528233358894818,1350402616338358482909352967107745107060451,232139436386788674066753289,422945496630732771901270085485078975247842082699865128433716471658,168167626293139806569069137491748038508,29856974723799011120373950611498861,1328619227943643260343851763732818035746671,2416735833905857015479290963825,3723878398533656513543022618482,20284846164660682256897749648844659,3723878398533818643129607956340,19797890041790804109776743609542517,379619974628471217819821942,2047347418577496177410013833326671870895992,2476164204180808097878546818937,1350402616338675437877422097699664854394749,19797969280834093634738913020618622,175075022477890157262635623762758771402068522554130722693622359022006316307234804533602178,7356864657108652269365480748969000631875487073963955332997,168167626293144642125332160143993218950,3525789855851890149130914539400,29856974723799454148540266781779850,31140950614475461437323,20284846164661863190820626042627982,20284846164661863190820631143327631,19797890041791246993900453969012624,22717170333585490824870647099402130,5397422862939907787224068996826414734591534999,1377629194593331959895709433263409204307865,3723878399419406447471489755038,166173459780907564964967657078699665315,85080896402675740247755807804422825893,4103816290599479792122311665905450514641463209,9817617254039059761327089031882669,287759176754980183470483374,2416716484598732565962380060591,91354959432880282401487286807477794930690871011248,3070159005391055660314035693492,3723869934872201469844639754165,85080409565408413800796561580231370680,2505877188731221047669367515066,93912765704195541633450736944207536547725780625340,93912765704170950104222401737809684595179506280381,2525629821499131894841713502142,93912765704200193931435984149762699872436761831359,769333376648568423253789885273598824965892694510315457,2941491830782053207821417981890,23204334450932379989894637319301059,232141652212138812049336260,232140471224095774313162693,30107896884559181424582,275659882268902548737271751,34535655960183509002184,290170534095326230542198729,232139881090491989481662410,232139881000369397924505547,232140471224161745010829260,305886569966517757754615757,93912765704179590897501317953732690863002416490446,305886569966530951894149071,232141356848038860350171088,93912765704203517001425446439444959390087462692817,93912765704199529317438091691826247968906621659090,127614163670267267549047601204593567699,9244587832546108358459121005186442927468604583568103942100,166172485690399667443894345171471869909,4040868417038939800034238015446,3882412092010411124847150114775,3931929693581826335843115083736,3852701531067561998249571133401,475136182460442759760324570,484807589017359793157973979,494478995574276826555623388,479971885738901276459149277,2169098254481609845396737533918,166172485670591416561054809473175431135,127614488228435007823202363516091770848,11330139817942382129306217776968309190312732641,1045417887567339569577760021473262769186786,127614488347291760180426065305875261411,20527700224519338075998456978483172,35422018535405177448421,124236203290917514171772300201095304208462119577574,51629088944179054317528709968710071088598201476499051706755047,1045417887567408911149496810346698888620008,4050771934844069234673156007913,232140471224124361615484906,19797533475160657814053705651464171,1045421876955326675546151443827780260145132,1045417886593645253273450780459862547933165,1045407252769797822236934278108339478079470,1045422541163636755805758696955764478584815,162181231979146426691286793130524190704,232135009168210983774365681,4708209469640469085266931007225687776700137375014270773234,11463966107751371022519388484221026025193777139,2466273990020272877568820815860,249915471938308488546863392942776952822,24339485793635942417332294083848184,305893801918962566251751418,3109777922941762106782305298427,20528215254728510756178784722495487]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 492127333598296253454888200058623643157714208212741398836126863790915221496332316880113014818972816293730218044475493420004327585345188013663131831756770376652538654529023133536095684426406154507842481771196605260322891153977078846745884455477195249125722612686310558839325172724383770633162514011696287513676366743025894671263196492524788622552472445327705546540782684311848235427123098703961262733714988215087679697982218594756468778358147489828122615267347867364531778860711586758579217796783111916502487942965871699259046882285276953340750160860274320865562211801830611208486882222360156514010225768560918939501690050528182338126191158699285002793873882018504189896643759315017164177994439138250278511461683535290969022448795870127952752789611261092064451134073003063839283851993937466347341934177319614805407623314974784726374812739534670247354085922220066716277388798677142345315326537930422147757464308217110246461033286322858659465336681284053551578496062662082856448462060707522261256564900046718493109461043347941945194874276399075604586765285960689600427885617729712252862881552879816339342297756479495339931489008715451267362950569578706180473920210723143962799491254910662316203238670113221441684958988644860109690707533684663219386716429955278084384908511163154383358731067173854679406757270371143284133212152290745136544597838563504530280711379412196873161001829224943410501617203115535619486523711163805053812318317265676930628539130562437474406252841207534074599438199405656747307153854858146938873481446322239317998415041223638508203846412970752252954094164066989970133791748890213231308544135913812768076690447998259570273938676657684866631107846519849356178779743536722424469809637884065080301576474202640405032380333765208039281584550847354282906266459533933253365791920156900999588985367351312433383181691842120210387856331133224213787937988533276892480433981257421598047700510148620815185919170142898191082490323943590097690147134041647654474790522411936424646162951359772783692745115031049235705193507142024708271798266669114102359484709487390953265908725089236344936070138553594322391042277547141283072415640534661332918795800717362289426855973838803135042198332361062519237192252297924712239472776438952247138875109243702005737378008126450138677447030887486031498539396452497464231417577269063067106916688766671800748124205122320643890937226249305019871214984838574046957968815053593513592481089561086052996881166125975027198653745159870457157096596309966405252006749827472467233865772323691404754321241309223648713446340670351280275170700116926211479748732906696092418204839343416169700688933742476076447400362319187344128613474906203314373426211466359751746072150017811384175987921875188568237097822549603969330944036765864748747878286424002006353914828404142354020279603489455383164729405154798624067118084241067778612326104377578870378672306562814848598120424215349933464260743185664413901136166781467121594625883144271342576197253140713885014264161214093866451198452315111359100526815758802586540996185874511530931873512603168061027215972952573939033057453496991318117530236695376356802063816568639040195847808820255197064535273530810073296036513650282027948509849580046125059521752633163315584266264128105806270293442386634747812254399931893280665788375168558946020524942606656282395230602180)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [15577900838654786720336648629004288,127614163531601055678312773031934699521,1128489725652601117975966919561497952188908812475803650,127614488228432588200351466005399152643,493270070439323704448002052,479971886423562783526234118,493270070511390095652694026,478762960676014545556219915,470300479938712141333276685,475136183217170658032101390,15577940457572337426774320805455888,127612865457386421971531758788262635537,15577940472081513693895267054528533,478762960982228530670446614,15577900837447484358381668963330072,127611729563209572565275752648602167321,17663899903462152412705524966457129198620157978,127614488228443470303939665923268061211,927948316984484142487923974244517607774122955999094813,1851263690213724078240344193877598519568415,127614163670260012812925781173921720352,127614163452362010765636554326209243169,127616192158830149749253019072460204067,127615705321573701272928588130626447397,127614975214273275823504801724095735846,127614487970920505485937615154801190951,54640601648418949130244996160439837211490524382917401892137003,127613190015554162245758587489891788844,127615056294389252417695153436982519853,56247539737580385584830943202789966826385478898586473663703090,114736442708156339671885584737364972617303595296820,127612865378147377058819493693332170806,2416734624242149630103517407288,487120978056021158031981711061868481628968295278941050677282908221,2080011867345974132076659447647800379877439,696982702843813119293798148591810379393091,127614163769315770942289491918337091653,166170051821054269872063601293450553416,4233205324113156694612283079777317688325033826695833053739838184794191,127614163769323025087539018849110141009,3922026174891271129682211678293,392929226726647975880304726,2226935420860184514475855400867840923936857,34805288373654612761776108930771034,3109834742898240070094595467356,10385851581423638838244436716857441,245252951073917751644234977377365829735,70157743640025538462962357906585871405426489993342,9817805476541227246130353054197887,9024429349095976924925443957699133846283950257258510035074,85080409535697853300669314743524960391,1361292982525135343816984098966796717664392,295012731564574978445977737,75110144357079076757814538012160075915,1383075704683368841935363530838437192018060,305894244640820340917938317,81087938364829725631864089626882386062,424361298036628334422665359,77103905656923706592079835640368343186,127615948720404558945980304582896527508,232140616978440181561403541,443704111907190299489740950,270827720638989863851305112,30992789678531565426005931521190041,291380788044465580995553434,3060849019466472117634484038720324818483305582482315523732088508964848554795083931,8564096016018035967600820571492275281600948380,3783299521305050683868794792093,19797771156020980372297468034066591,92816327156866918794835017897283557338214331066534,3070215825937757376390993586344,24339961177118580614623372737947817,85080896155029703065822422508480440490,2149287585451821041273694202028,128620708262804572127071368798993837780650192316590,33945864616762796943538,34093528557769791252659,6302379021506232216494538833946311918372511046995293415604,270827720116697672877877429,284125610047548080298371255,2416734624242041517306731407545,1198439605763145944131210881210,20528274693986792794075822447241403,9817854985674709519345596144855230,20528215268028023045654385540901056,30507259758094297359845538634442945,33507134947786305012396238086383810,3464771155711963162203516478892859532237632308726909788936272557811907,134466714812128183962165196836142137677095854680260,70157788241512612778945712318881369633724371544261,21371462704820575837724075166352389087166567694596035485061323122803505408597193173190,769333376648568423253789885273598824965892694510315720,93181881081058901749394123875707219653811752675534,19797969280835569374275809464395984,1045417887567319762537131581507250430748881,605584246746197078994593355944921733836165854824985728014264445143,127614163670260012812925787771260086488,2525666087502454565110855280858,11285505689684439022227451072618182808000538844,5174360963117194438887455758878790776087783648,11151728446396518847837803565365941759165606113,2080014540567569833150925644613477519567074,89161814843648758313173840541033707847803258153189,3070159005391055660314035792102,14929656102436279525083733486217449,2515792797565920545211183802602,310731276192857165054093547,20528284597506073771256902223309036,168167139366743213669606384996032981232,2505885651211868306681233516786,11285505685031897578714971464794692164721322235,127614163670274521694351237299176614141,360276275998833228307835134,3783299521305122719464814520576,4103816290599479792122311665905450514641627393,455773741704693684087204098,16771870052986848982499217930693102550410668291,2505892906980683531276208974084,10385851610444499336897261821274373,26046009726738736414624030379646481456274859151065246208073496733737743844872226121990,479971886981960748606499079,30505942512520507678364206554196233,44215688136759866504015519852659247856565772495115,85080896402656397139494066352808700173,1361292982525135331724626327328187385653519,33059159526048434792721,34535655960184314308882,18499657307960841639601579058702612,1328619227943672996296959893883611592534296,33945864616762796943643,2139403411050263301472628910364,249914985616125778837641376060657117471,2446464529326170044689982728483,164179455290242274341624777404026202409,11330085396690103172306927418455754995567733037,85080896313541645322899304354017487150,7356553321449363684415541616944503482122546263335631399216,276872350151616307126085938,1306842482686674560739539740471879649372469,36750364191117461694775,1143455502731183454441371067261949032744701708780644665,29856974723800044570508589658253626,232140471296223759107631419,11151418072988406517490086000481500465350060348,51629088944169554333845936017660888972807727115535540940613949,6302379021505072550518302736530870235938443251407072962878,1350402616257228844494746285356974880500034,305893801954967178574833991,2931576218994883743416842463561,162183098000440417124458994789687241034,2416750342048872217334233082188,2466271569954862256273999833421,165508683375174590849780539293373049170,34536232493511633545555,2476164203885642158507863910740,51629088944169554378474649670474798923458943210192708045810008,2416730997464690779610332047705,232140471224124361615485275,19797533476369140695613616439699807,1045415228786770024964078385263516754454880,51629088944183073447042258987476601247883740343008817771882890,422945496630636989102865907856678002207792899149192733234973026748,24339693802621833905945888663972286,3464769508399232697378972107178912317604486414248711570309402168568317,232137076338559911880305150,927948317252180197156223212190802514634785603044125183]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 108070930226014676308801577566492481449842103280934182706651965587731998883678534324693353023673649114058046756469165133839385065374106802183155778354506268835770963775068998907028952996074453028351050320742994631413074784277893371995228823491470955432492340506077070100972019356384132201811227622153913189931388229739871546363193863127019901172778217838885960764740436238746264163233138193680818944371479165472003768131159741701001240544614090919084645088854009799804088788894400293140396148673684564407880897495162143889161108837401400561410674636628234208891113005391454481407752491276975427244832351157158092517264277699922234381174766528806966126228252418095915641913681826369658999366982495820210057916209945205158785469748219521786156889536674776912011288439199825707598348912157496815763714389269580367626358603163940617903440869698981991164468795534839908857153263644554766327088161205805079809883446566573716473623435450419770329747593186751032736244003182801018044991743702234935875520556084007155391236426848633212436056004702780674261757741442172875351880116420653877478637312873932521692918992544864705686153131260620320469496329645487272821321018831041565713447407953886440785698300890151328318326034272833885183087369276194072236437642688815676358187247584952575804462519741108817038095230703562482000214779661973610398009437181426670035185775885233515094823164499077749768552812479446857032540375234107221142743542019636108589272569876512107879813107977744005853442247923575458980893543803445047678518041804736361532804875513154466924530110277919669596882385894394092901060299940764726254660500447925641003362371635498978202134762181604045917540225760392051708583902117485921362417021689229279311268627382409319012796867382079628138885039872739764054323509430969628985423400982959541064548269533545620897782100825426560786644979188574621401604355050574957590478203130836223598137670993585351201740427641138502121766189043158551168653166838401913379165581989719923818054026858230305334805972870846361825279746431248965810112993469420928647323961877571571854341084876351074996382899141702923062422004324638668851468560670594662774535991591747221114085384942859890220202836565477958879363797777657787305522136272980532233374098375926599979473862683197565369828730790688440098228589957698446133852549102670493932775561265435922160270327997376320807781879458066879909888148776836949905174662063294838155328566566143518734766959410595106918947879357661996375494333987720580042733165350050527229164318164982202461361589461009160249336146264779737529275770046189569291473839200685292597794850709117847421886012352598023309509760623314875548543577596022409087401077987849419742867134741958464172789685407238272292054134872359907601303229040887476721088771663475102542074625022555039974851426703223054940612093638024889089614174936385509749703306820381845399064651333782405831519661252309585830404828580161201617363604510342480940991345010089574796827273863768477982596207283257025633451696165726113591777144095296837715010071115639217696119150903821085127536650890910109719607986323374469975750779587273492413984217617772502505022881516220067082130547843408335614914854355888097805884309517163186578602134916167817236919295957899096736269351080236377588665963898022049371062412862246326434697381060653016611705887807858882775467534375392710541302427094530323680237202172289305673763849415977276808420149647473729692307466996659215166099724935709076169621243443656079936558738773686060453144651026571086)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [51629088944169554333845936017417212791406594435166293684300490,308310325320560923471227595,305895277352188717333228238,29856974723799011426673701659519695,1143455502731183454441776784789545631528675838464568016,305893211515041631793326801,1344958098549119567596820428321615412996818,1355847134777426868172242540457853871729368,2971186667128732985179490134746,1065633463234273643274803904032114844185176068890110684,93912765704188230879473919906906565608894238730974,3109815400085126236027799710431,127613189946229520045777292095541127905,3644650234838872595242509937379,3644650234838872560057064106725,1328614574347375814909092237896666904013543,34805427035030336991898036299475688,1272149491666300455630629935343632341795548090330327791,308312538623541226846038768,1938474340558784110688535874320283033807603,232140618005263095088589556,162184396074655050831618298210334812917,1328614574915521003359354155371252783524606,1328614574915491267409345690714395243457281,89162350121431196292600107611692528535012961692425,162185370066125327062785836501350492941,28337477783860356852494,11151728446399520941594979980969392207455857457,422945496753392295817053332388183951667487850574592440902091713403,21203890422930093482949691335114156016521585433644731419516522526130383759,500954137036069310561805299013702625373073,3070233958939589835101693488019,85080896402675740247773828800002206614,127614163769315770942235457518901406618,165508683355353040012019744403374484382,301056917940763960295828386,267797589753106507225154036870587735934994550777792929824191217549064260201383,20528155833606477321852210735229864,1901694740268315196471377931178,559521571468470480398159764931925665272802215899903205878608604087,28383391812807518813885560351746087045202400679797520740867662236120689592,127616111029211080317120609160298703801,3783299521304600310704133352378,19797533475160657814014123232865211,270832296386564773354941372,307103760846235939496799165,307103760558005563345087422,2416691098189592370070018862015,291386101679666081696852929,8337350470526535882882504191662732401878291071898101099459,33507709397909322960942432741174212,162184964378319172772461361541666581446,278086146560290307428068295,30505942512520507390133830403009481,2416735833167861145144272923594,168167707422769757367352431100207049678,1355847134209301477087365331047941171850191,10385851581424229206165167360879568,20284846164660239679130973533744081,1377625205692310888781762750324126901087189,2416734624242041517315589778390,165508683375158871714712225966865787864,1383056428280954676523677755275740563909604,422945496630636987275944139921263023353591747083007429873970883561,162184477570773288781391506868415769579,89162127092199144363103207160990610260553107516400,310731275904626793197349873,276877515438073544204889074,127614163670260012812997849763612896243,2109681967413458076209518750708,310731276336972357424917493,10385792183277394244725372342643702,19797899911457505734579183186619385,165508683375175800808833994832396430330,19797899945311118176718737043893245,25475914766627096899858909533481982,1045468401232837363603340779493864889953279]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 144615201874412199048600293525275502501412172799121619568048874380473588628038963235397348341160460277011200764555034778335259277123003768994103269551856089125563458976229852416201440239446013349740783429393570169179581261476151448517868411545289594392678943664676009045893460610832436455058325485536522450350298289803298186897822927059241912674330637267607106746233404508050995811744996154549192067598652855930807467085278644998990587116931918745267831711305983137846570094833333185971253631685510152709921868772349781565355053304612741811260157423502635970830249428302150851233139905272026211559701779666348095781983621947958277973965335045380700186934335426517438396520431240443171491859071397273902921905279908842837859336745600518200341761207173867237778530975029362015410631351040476477730067598806820666124064661501081442798483146872559582372830977197495447308866592381018223102901333283416621367475293085399661123145207426492927133477036118469499514027810660173123732794778415629119925023830925609260396027449762379497308059317963349474832677319581681717632809439565869741232567632601460670541782203252501759567199294300048131609544203112349949521394928768316164998159012713986616278111810365411274438710376129561843249459929078285018867780439330890692446042286422768941421274980641965805021837612993311695125534872649693214406442331903131468022722147457013058411944338704906786323545900969468364006972559537484894690616260018682207997684280766802678521542018217348774260120101479719777935089435080482908114840457157048538482395704924472127970346793088271676508309946422135513783676584534675956292205390019255784272500046487223824199287134341827817786427024630392632467900187203663064887880386070890098530128202668123896774565903211116042102813989226559236234425993548738359160072580297783607264584747087214126166795979268449053992937670255129631921009505375089423529838713133749619235870181833780325447007690423099653327271859701656096955706925335814689390034717230478406942516303992474026472053280233034349414010548998918479448571369729375367804453152422285918479833701677286007747981237245344545845300488472489467565372750770410855195312121744891052305144324324278852598655131842437126077773818932812469937476175502351747022577521968184557832755318630240208141421404377684078939186078456197492095548244506652452843140356119300747326761561308177814282513602921666153030523313255134547796919327474637880736609406059099633953371267112018337394959510907480085689538919445142179927261259959206157889371430854222076196255175746926325763381211065474037678809162888882944903673544210916260903277965057018225224196594194407316449100419195580160791450850873952135716244957891294675227383550432048259074965903418986655031796513833383225873055695515756522213373486237753849267119149542993754986109745233541076463785750481451048938197946620435655017077232968037842356419089995251744537794604932867822150942433039751672215067159559228328130812234254117429202499302303614666330224961371126489142469325049993594494053644441601172303208579191999989675823969251176714094480723280226367794635390963805329136201892221)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1045471064151890058146764542398777581677569,1045431845759537900183388970776558070541315,42187652779279722356860137031787287913926141520042285142401819402342018058,658863766021016652439493640068185622981644,15577900838656557824017485021883406,37340732067866298297359,277152800152191964793673475789429550096,257529537037775644066327569,139581970548240167778537205173176538089241284914194,3070196483124643542324197960723,33102794085684130552885765512670228,127614488287876683514085640418722819094,162184964348589266507362880291885558809,9367540694089609620109316555130644575476742916717775989786,1901694739825431200318865026075,236630168525242201011784164345737686044,310731571556935130815671325,310731423892980938812468254,299847992139132936864181279,36602538098514862844960,232139880982352813545139233,19311191453972050033440985976941602,93912765704170950104222398104538971837346219994148,310731571556935130815671333,305893211514984435713846310,310731276336972357424917543,288967363930093960963304488,232139881108508578425089065,232139881108455801866955819,232139881000369410810063916,19960248367123705286459460201491501,168167139396458612234195316387071667246,307100218206544116047686704,34979134528229899414577,275663423106890615898811442,156867971265543508688106223113831722035,299848877636891670451104820,232130434375680703805566005,20528215253519584936564141585771574,20528126123041697027492330713656375,16308959008821770812499559601679416,310731275309975716229033017,305893211316826052109544506,162184639830051325887412729750126341179,11330020038548739052325535355869743740246862908,307103759981406268281596989,422945496753392288143902013117039757046820168873205369410339908670,310731571556935130815671359,164844069446611613178221938290722384960,162184639830041654480621563963454270533,281713514260855157166189639,3464769508398178199764534394234982034771249469550501761858780833295437,169495231389103773775299868991680425039,232135010050949497161690192,162184639830041651381370361614226697302,11151712112845908795969853706225105007651335257,93181613428562370501418894738748869584379338304609,6253330184733311641746182930556862336614157718131560164453,1434214584138876168295511029864520658819353251273093609308461911669517971511011638842110028905,2003710194002016743724296324674700803746923,305894244352561382026783852,27610328825392120376889635694227845343565261664668540142867808393994710178,51629138010984261794755143139365658770510708972536521561124307,6302385011106477046617082340603122027702549491831758826975,1731649687998636363351395358941487661435131514554330035330309094678293350947246704479571619298,4090267542404383338856537042406,224372353056440783084349765244689175062978196052455721647656403291726190390772,2356999418041371516135117947741693795612976074421158642695921218171042689306640698129470942108455864584277294185714975045341491375615]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 4532906057051863401433523018084134052397750344074661977190178571285433103706340125492012099974020354548224417746648581334731507656496199262820479403942269709212289340449435898149398268154034269979842555637638655139421778641778382531064226759268517813450863118172359294492957869703037907881583401589787815296106746850119669178734546475483812220517545549113465061198872579006579268595824922080900863070175366615868112520294093900111646504596825582919116841061838604295442427169679068370320614848780883222299475274096176034563110833081820959300631428897567049042608024753658966141668757727383455557769432365409257438762579220662899598326797439707079502326036013516301197152490976911457613135408941505024293638005849655232680622599321389769488634741247682441991612312962445011223902507190907589140561249693222381586269546627662121197992952059074789070202969520245430637253970763019172225015967262082906302671349974381576448325244989098291669048000921959778126250279635298515736577063959819030848356977760387978498415891372285023816573427621905260425843664821025326216599393198463200194044740199173663153969429870013294770832012412312475656415804651986022631693599024859970464493825304577391199951303189585169921748474805140651801165684034888251381921786127064106754196143130848888731521728033553408811719731081808738394133786795932196109520972389371168157591445068170180864541347325528048884513538575137066068626812452695845945199767266751575103713848238696229030171212709241766337590182200076621449422031549064077744506168027607821287752573094983183024656778916955049594903680977959363626417440504775576921507050923019612813045869754594959384681445996635479757090454538408403037264901186190214755561128744128033611955067829063719299386913600244659104022924919166503739766457650082927249810539684149960552206065032919712760225492037146626146698513849066736718082486970165714935954584114640214772217543110322774258910576735865405352959233840917561116192679503121610836928528728978801836968727283075375261905267839440087423268869212408603907906284737463801513173569535068711058607118450717974327086411609498286172051969187710922054448161565803365038703370107236434666377290677938957993190130339646049284075985688165978642965103989513255564477605040957694974812058271863108743958824070903795370936058415358059231171123625357131304631229874170570292724599755539067789132192820831776529256102247601920986894086075759838071326713071549127103705300518931887881388429190400248088359545826855530382995167950415767321755856333393803352663209049534436738491877001337423451808172661830262912061886369039783304101936765644362305302293970694646537960697272511352887538652375272251557732786237926699756026711757400868559833353766389717594655087937070858657669077877664933086923219206120664091218626578861156596891904670923937525029740408281829527740817013031841520600103428780022440690952976316818233113913903275276785266042009480507186424423863358470696393996679299184539515238631293087614765885342005115576412890023698631137633431039253232766723040199967101)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [156201653228284530793259815557973159663,162184964348592895055781237046336564977,93912854956186965802526828695297728390710896275186,305893210848275765781343987,162184964378319172034213272031303053047,162183098000440417124458964003361664764,295011108070923909943045885,10884048717309465933990282962537125348414336767,1328619228187190665770298213200332681391872,1361292982525135342608057955099587144331010,1377625206341437127779526217793791770767107,168167139366728703460519820296217177868,2357290526124168016922218376977,4233221792616835796845397499702746833093842168632814026782720224177945,24340010744287881575528233089511194,10225384979066009498068350526623990544076619003926546394915,7602063926837115376914396289235116449759518863597299871529,29856974740725743968921741038104362,284125314881608709615464235,3109858921414632362676747087660,21203890422930897074604391366527373304839040174721031345088148292061933366,10385851600773387999962795708034874,76740315521844005552883204674977379041389973708703104566210375,1377625206260307497830499632708947340701516,20528284597506073771228313843412817,70273907763067121508019690552687264863125040128763148090450998957173251935880838042541288775790374904,15603934671475563324145283652071661647979924775855273851152579476636741909602879975423]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 159983392062273914190102590707234061318487831756772612283220444930395910438948020114317679506629194410855221004036801158567058206465529784189711740499192894170114078279901725641745499839659714778775005160173996963413775027346784326506940754787281614748319076260402449646574557756759147573037417084508415254061644686613376351275700127502878650586719557101468539670922986754786100625910777527326422810616816518710291991363668560794171879023644321877010181075324722730867937146108370118001940669610169574812205207529693586460882355270813103699309605496265690088596890544351813824797518690603292563392676950869903985663371794237551752335878933454755835269472815350999442573613095069480089411121530512648889687935046768496347784252577082656547667017829068287676764146073670146759493559635070219679895226055103564888909481342955282678008682133624023735762201540790237172737141702279724291785304299121640766496971566795863830471725702035869571375789118635527648101506623271786037480157705324682659314015881084963286923103045518623758640393171015348785221314770954833198616200883364793127978432396423727984293754542161675474217619008773145441776069373930787852345891051051817067165870118988512696434545879368767489376325274441781159085989699800481711170987788692068826971798940072511702503291970471241719241294530103302304948254902602420794144848911178624920361835642560966482024350799105893804422949500569495515673468389284844877197029178162858411617724894234008737303465330299828081230202146056568781159751652310794133833082801177982557603289785422181701336570898045030381633483050798470473696503542561817090333977815652353826301977886972608681430874552645020942183633838363893267878446101457879911844893257277890067061445966292520839868805944537694648809719179903800777846752962101814614650625628914858649887695009381189253010708282985528010411343082876401411537341261169981403278391675569923493365540428934844398957815064841844092083343257969147744161003473679774881744937213353252888558059384702174169953967055673041403243223032993854116422695664054565062731685304482772942705120531385662020998255187247643646634516760586209829999831097540475435204853804972355255463396829862535835270031760527480167610462699579501822977396721666258494417123963182913734967676721256224894001158327521230498488910320666587133705836478881943072479987798082944738597152371217835965914472596247293855606066237311523465921861907936073890504626464248141853464752811431752550099245493051208686304835263244502320540691957980981112658886592511636841927509266552707687203486358638177880341258034153251039119885980854235375377318818952573488384391907487611090829775137884049639137386754928005484443203453596213314616142103801433155736370096357538054295645064279900203022706800375837737464659820070053450490391460809213859237345677097616714657821713345619240917882523226048)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [24015393155425721848620113070272679,516727000626269163783001352392620449195032429242325238750946406569,51629088962147486197693492573413976873755884124894604638990589,92451130273292455971986576570855997440861612814637,11463960660574719262340600694619663536208392525,2156265694972424664756425217290009719976271,9168718792378057743943612610031952,4248712981639218249496684769618,1053660842133491104067797110923852409497521989729923411,14006555826428095419675884380261888324557975892,1938474340153106203218856338256224802451798,430395450176852902573912409,166169078225778003523379631278706930014,33507808469375222360948313726890337,11285516584037741601645410654084225324525039973,1377625205692241538749464027803337894146409,310731275904626796955447658,5709649626611084873778293721773074691979424114,3464769508398962867413377618509496001822891756294536898259424591655372,6204272363012183426665916869698320369437798254818984210897,56519971299618504017900798254447581616234315564017150346964718684295833614865669429958064267071545356373700915706,1682781712993330098287330636146444036274454765864571839892947363132224361338935973624213844479]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 87715733602633595957190495067827546064349471723689634316728554914610979493187479847125858777798107856249537301671007201588246671495235675754947619315334039835481250779968321033445631360879681877630522714446222616266057972234032127551276813029439039376079939111013619245678731255738560443736106057657692895536741496086332539322530340033184039933363638492643424105078752156629662954386594117812939118656214471939184401714469330653660049403638218884187666865874965268844063587885868690374716131939307098390499183901922599799334891441631482111334452667727446352523514231897042711925986851245108665486893759688525457251742741165198640355290870121073874258011695648310262108579322919335352123889740883989927429111646892514259536745080185480231629711940641468795539744848030173144052855368114441933376689657491053067785165259558901510885251423629207945974450838344518316639622196515179445763155076902344122336774698776968482463585736941294348731707535535545351214705263044205382694603926265023080681950873870373811296219444523611110175753925464755125888919798983098811497574815902806099701026739940567137272735286811180040912603372482692229043487654127561030380408852365424118052774005193643159223156547631809549242097024739934976655057684387681730215642169573569703732137888067447949722660154353801649365188281603572150433652893748954240111377827696697765264560329990862651172521707884711756773347774195197496382305503393216931192043854479508934049478708573944376463801015071430183820186130985037637897786793559576870760613047734758775725174444726879463449425074002127576585825107423176309335457410127632588432222211875545621843734629705366022900191814211966513695360675907591476968983003985541812751143665983688373439369483555663666637452330592058690448290860290387795128119045758584433622226872000253432813502000456434802203004319411561263603319145383639009617269933394804107850145167502657466140802917917133886686425382146779324594323828399522610383708943403995533130644856717269934358418960402820236645094647887907366540838408386049323151809986307971431553509378467275402937034510674383244443238396125108821012527855437537869090955497252911858848204656429995018012664979888389904069617507958845285951804245888210299143760917962720282968309002932419642862910731264590201194216097650097329470352548531226553184490685427972360081319047059354332026913650125636472611555476543826511505202678837113008006751540139496164483835466815542184454791644838883337052289440538694565077015456971815653487207707564816727258246265696396561675833946541160594225284981335999022517900910110725323624617925263742264977261258260974092983072422882481114501409072169835381228967598670220749225546466781039593443765022360013052305216616703001781348804597016922788645713161578820726608976398763833823638426065889914765803712581791493664796280682245299374758160611216213786576709753327594395489532183053924)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [6302379021505072523295046740557407978831655767138542465566,769333376648568423253789885321949216165973603312906843,7699832327718712389158024310951550996776004160373027484254,19797533475160214785915977588945504,3464769508398693148198185222141210979228001370243966296938611336983170,2080038451824710703395553803012014609478278,33650320221073265668746,93912765704170950509880523927969786864577935225675,5983569060981107910775874627296520198522007362591692698447,28383391819390340291611941220118096974130432776826522850617183845930152839,28383391812805308955378488733181480436311853094126590354316261662024184810,232516745730499445457388310062529704913320982428769048376551664642355610039295]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 177296407506128641681528390175972322323504826037263662926632709724682643535965072059582112871189974546015821812432253527328884931957259441721056446392302329086559217303880245981092589208897598245985074115998899256227017811325188348362032007055152582634215149722238975245224479562999003570404605850814347797716662866768608069617309212749259834607606789234265606831847156870021470168726127883609729704605711062301949835622568818003008482227840202235791806261357479349858573323684247934999066782592639081502163364826326045687715972913747077771315925138101903469666477717924770949971141965093253347841119444257766425417372738372952513211001741549047773273227455164771607252472049549366920482404441754222018576387552617988926929302741857263723063798890711650168512456398964408963019425745037259315492404205758060308868664711310728707273173126506527652287783941723065582602953207172854318740372088023270652499936863175458891411196720298361753263600067307822047074554048849936370288275106658372529913137754519629621600047775337253897080166002374043619836282859753124978264005062139506543038174627280396413300485455348737231907873400587245919743355828230025132328841506302496693324470217478024725707138838655849889016490935844804554949281064711244717820061707805724639261588475059053402342549668433332120749021443331182746787431259464685707802953160828324296180163038186685706236513157871854086854831695670713187566531505414354543713748324383643343930509297353163786902269659879545897409632935636116022313156445713890064861199243222805249708537361803011279454308794326429158412041050912247180761859168418489729098004035077490139447341883400655861369714001708774004564308095387737537162526650123797196314643262764660237531520853950577260746537046957547292603248129891131166448411401255193911602964058648929056052028897621254032545680611856131284172634863163549727275763749819476450241185827885258503903860555926330679947494536509769132766158031569676877570333348556510281673873660251811752408787317200521209471037660828871621857337779695884564367286181054229040791407597547512189845301450581392816813257111238397037580169748126308996932243951930199987803277417488440094888880968885059950565738094151604310731820493541843976351274981686451821478144518407287486391243012539834644040073335817338943534235751377633902617139085326358084294514291004899507297590809759332823356536003416254703302502989053263977934872862829845084691645052099157659524001661480781755559946906340276775448471448384275720686977119392792657606846745971134287188789900562492475355423944134906075949267105902394316478623280820596798856729110075344635467301839599471817328478519728159892962621812690052298569135520518593177613205959397782586487609659283350917642181076007966135902832208008629163057126437)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1045411241832870181740776446698096125162840,51629088944169554110833024892732154033748058332020882759660909,6302379021505072523295046983976130502677903777453986198895,89161814816421514957761401409462512153973873456504,6302379021505072523295046983976093025977495723949570307536,93912765704170950104222401737809684625965831861713,6302379021506544426923995111333288661559969471432223536594,341072271223595654709298887855370906165803917098691753697974729087488713733614,2786653352152507412951822705923091521632935817744695614892398945107734067896301052,1904777181024305375440379823296257041278311738627655144134232430719220041200350718,1693656734990896352902394918399]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 84194019858487900539396650892666602875692340614364751088613285854007401449545428117178165200119956643472736661002550105382177893106678842963724230567944538826063555832656000705404302138313269696986481892238049531829273158488915651540862915799844877496326142295899526414519646563780070070229903419800206478487825054391801162082694789346994400527548196505959008095793298717459124040059906061715470541664055196881172827457567901848294319814577832498378004170246103496224062676867490506831783666190780805593251159203747756490445132569097613306828182585093109867671780149833632680680278848823069236764027183412426695181853632775874125442180389261329201053751136442247664419360807223373381733905098681652917406805726139469542310929170536167516849226193735727930645776486997671872133810394734196518936220931842501926438125780062992013380792728119208677781984230971310061664521793054974907815313555999503246633002819015283798604666102749567874469651946189211686403254026499779033867348700879415905576622356547185829157787006575214059880132955996955672243416028046127285999099002229251871330705699991371839433242185742306080906969951491535946129508904815337703682100884156426369122634670779519559511337592510854768242127019449202106700129616760993876421866827711219708305922245498418483573506941202508785900189837271871360460068453419846160076095299832169286937194586586205801059325815405608043038692800310610484234497175515465122698061476609772868389998185255566761782943789089748973677285912055738135847706678100835800819871768487391124394188639017509836680889092866135808948721332172126611987118820849333496929310408029281228012635241882744075971405139081861144707594066965057320327739712034520702108488710599087628188382619761044280237381754463459395807131522213960295688854338981742475419162709302546158219968605300388495129784283356642568839327897806847579534297513345199832125717602207691606443612832662850624848565019732945489581412875932142156520172136848809937819953529382030105989987440825378333578239833803158248815470647697535050740320604660738932821777944979690073539323188886320920794886585884061909042628467054564882810613898230491459017434792382678226347027416148152497903592903612134337136995388390762351984325835343536057743462352539457318745692936420121028151578264213548349661047566639623090959292508515142762482785552619495338613111326789137010670958867673549600201147082654507709758680515963412686436830317403284768141499098532479754376309627673628369602802942748736989219110135648265288002882585172273299314140292471504011283244402955768924057135793153921412350583303371020400196562034631277596811769527620968461614580396346603398500663766275366813591849690463506351166847052804246937688029681787280013694520549277343152951843941447151046414248)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [769333376648568423253789915036141216208654375718926006,84370549702618494538476304894895012735109942173233223616608203,7725197729798510322003605630379465187241932118503092567847421721247133754671579495456758393214336201916594175]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 180122918133964048592838932145230390545272708790573790841717927349883091545579943826952510156388856736060024314641406278675908434537831254450470680302480616597467806378449677603584642360646989073398496122051786462300888806715551416450353849099291578381824743563716055053013071460812366582085525311755018857481940441645000632693749883746393013214524567336565791003716681835746699093800236231268748381109717258625056636975042029214358352797499768088181471899538464647402712155585638666436057578874145924889279896440632546092807681610824814076672691985650934303634754841691110842947787877197909080119704692325237101688057812330912287736231302331456180329230120157557161734044316326416798454816353197033504044546513507938653814714131073271072700128999906712772025030636465945427642279399244038989515471762802659236399553598078389859263384923862292722384738732041038183795741060660911310883733717449076011409989689266423005146685058211552312715416533348854751299793993198174231686447251306998067517592434262591532127476002206139675092400468141855757984456841772983147861195676096804317822503676295037983236714284091959527294016204501674097430525559871843615811251290353691581831741186256067581085866532520788625417881731968036993728610925766273727552526845206444738929051595088441440455591755614089326538954590478048547375849638986832925700572552789127825712560774306704692323525097498271062945151437279838654566556205347730434338050809563002171530385965598819082096807445574915712702474541641175464131048790258299230600993031762662579142598530468082689432893620494869087086038122135651421049561071444425162282095328988617940502772206468890789167569241555287959827243809073557955619710813248016993753378886861487622799905173349254126979279333238650135315908618218057300359449506984930588360054029106364591911507844359842336247030349278003238740199398180565003663878468633378167228601849664035451815710680792254144190053844837255790102952087027466091582367985569779208810624448410573089777314203620060160901351152247114045562778500394119195064283928184583257945474892143617582577011456293566866267299229655306626490490496657527645139473589860791590874686175650730427169613571687727325816208184081076830192288439235715623964920577445781365700620875353789516239475038829033545253141185346975220344322491944140924020510937610524105462050001730982209861417963420768337484489252148878285561450832871896907679120245061513063352019151744412513201572565964246561259876054426982274696906468987567410345318595754235682108212027475649713455657228256954875497638310368193964179052901364412191729214276100161392903699222286904102181180070607835619405119473253288143611440164150650287033241276705126814956822532256687661809337765524792995875780)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [757359659198811800651742100410656123921163614379063762,11285516584037579342360115860732337792915356115,11463960657247430432644336149634971263254313428,15165552162858574738536385749297112021865740760,3053435605141252083391432490419960617961162051871008266110002636563973831083866623]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 422050380203328895487329273358055242477802027868943792486842623339302329800959547752475480978259616955944876259510437797342488140565737369641480176516426746596394143007771702385327565912579212160914258247577048150477528466804696192278909224359332798289658023606269835427195059565967947769847422428259243249368750987133982200014883679784051035224373455885076023337984855470621320102957174802572107132691760575537279316172618965979925778629987695346847961974299367682586330101357480119124456735574636728367464886809180918625132385220562189934590070281333904845485469563967863724265410078936597361948716716796553199505293586704957880603197816101653389767331129660284820243083287898453831419937646233574705554706959246791427990937320521061762425869474724959153608111207903269645026531728362975002952695342858380200297686445189379072614400090761804979589773792691532569036124543012942031112019865392359489474633389810076202816897814206132657705381645322785691952978997543444277298268002486348771063694904549849403083913485632618326142366886887823100291547809361100201427699735276208065612453091176362771575041679441644115235805719278108740723690833899089132305097977122901854794649960337974666635986730624101777985621462426615847361578663912139516075870796975760873400739755390168901340193914121552059478186490274836850282242369236764974990491705310950085044545380024017618433740317587753114295230160740828862218159658165737424620549883144004661290082001530089821504391124960336579753942612369447726183080021894651198873724366107018013865444015828517028629783731073535041032690688929337057210470759164885295431817349269881150258981474078827002652897491949607181300280781439802417008348322065539786453310199190479297723723179804431831734661045190967876342734486970447549189581680217111484994871904882805865381426237722327633388177369895963788364146922681497242589390109258045786290258152020654248764531190722919190652689774546048915481436602648580533082974981593313560680259741250111308826526318094372412455025990785652296456050003057730497822890015344973376981728260950810336388709873663630216391888085137422332280268092092784988116707281809095026470552937958468801693043389391381009704368090858094841409297326266118483492980104001742553982610242170434822945405179268722370193586007455763022860512643839749360724000651656278994707716183825220328015345986345306805708079850413290078980875759312680104518690951779294506941014204790388529778814047109603675432067313376069976356494984114579620742084549292778728029266372986104844356881729399297482326511367749683025989600544270754319129438339649058898106586294644999283173102670178205973041112736165401818801690620115577359132009631042015558595234902153773009650050199062222014578314789910088928)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [11463960657247430432644335706264595147883723270,1125496570611628649616803786381251746507487760875534855,7699832329545455566009600212513496034206029872322250095112,9817805463237434825662885582912009,93912765704170950104222398097455404131628591528459,62275151594058842070743603520413237484186010813962040722242061,86981824024540817557201270690158612497964881789329285036554767,10225875882120221756384094503220609200021949725280440334903,422945496630744744522460087336641497466390965248278629330560399940,769333376648568429235721772071538006832105620683799111,769333376648709987364650351877392016535266492872047178,769333376648568425912327254121843633987153696455047755,769333376648568423253789934843190553079113236981135948,769333376648726320918587085411040292752696478589172301,510158041858530034243531600039225241470451800588067129383464122958,51629088944169554289244445620355966464808368003348925709597264,11463960657247430432644335705255738250865064529,769333376648742675077261565120263489802123124461714002,422945496630699847192161281999659543342982460936166573989700745811,51629088944169554333845936017417222651399528517869690990541467,5567651932263237754586014559593080293674252461746038395551706495171232,284123838925883639505992354,162184964348589265178692842248512486051,2476177510334501902959958932132,2971192717808579287289848707749,28885518618802798897955009057831591,34156845569445014745286324091763368,37044521275773773953705,36454928037952054377130,232141947360030813906287276,310729209833261744466705069,269622780343197370922580654,20284846157406093997267266570304176,769333376648568429235397243605894128231413690296875697,310730538016849450333944498,51629088944183073447031366628583982398533682511354254108572339,51629088944182708071622033902854213581743372510842934575151796,168167139366728705379179388728256772789,10884048715315380482054886146609608006461045430,16771870052986848774474516151159475759034972855,769333376648568423253789885214354670574257025003207352,769333376648568423253789885290517144928046440761965241,769333376648568423253789885290517144928064032948009658,769333376648568423253789885214353489730395141745392316,769333376648568423253789885214354670646332211227179709,93912765704170950104222398097455332034448913709758,93912765704170950104222398097455007757683556924096,769333376648568423253789885214354670322024656323459777,769333376648568423253789885290521720152959668353678018,769333376648568423253789885251835503629481176057428675,422945496630636987275944123551815711438045282402033588522694359748,2794064045863695603378576489251315623698128785721399896522077493971726914213034693,628634369985644877657309060759804511572594392864290513842886064838,769333376648568425912327254121839500439298308714707656,510158041858518042622151279615670082273181140755129954417425300169,4233134572239281084749997312785647123103350852218921953630686320442058,679645011262602264964113105419078888028620306995477675972978391755,51629088944169554110833022896050434844977043739142695131331277,510158041858518042622151279615671948274678971040118910298287422162,28383391812797875812471064659885665434876495335274624018001314180451941075,422945496630636987275944123559129386081850082132465934588552592084,86178355002409858598461012248534728528850005510539122420857558,232516745730440198655762961696341222115275358143482184243198622494270818040535,28383391812797875812471064660153301605828038707065090063146073710362802905,510158041858518042622151279615674706682385067667296547330031467226,85080409416806042980246706207551863516,42187652886262830848606388493519791177235729536444739191500148390933478110,1361291652080036498548589014460705500314353,1344958098549119574850375345947806267357939,11285505689019825034238516254426524452015586039,166173297392877715749373352952719227640,85080409565416876133815826997323119354,3464769508398178199764534260239928787626474191062685457288257155480316,422945496630636987275944123564444432083306210998747876972858882929,15577890950852574271802042950499187,2416735827411846400026222410630,422945496630636988737490498521956159033315076526117352515738450896,11463960657247430432644335706120479959807867867,769333376648568426576941252023973123092702191426649055,84415795537821118631878829999964830694,40751375200959886779214563145143836339601832274565522492150102739783465964,2505885645013185777784324799470,16414045444833455177940176297983697602627714037,164179455379373955841808399108128390137,11285538362107277063914970846307557488991878140,15603934666946691951722579412716987344518274054603101229815175836738736426952457763839]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 444139794545287231201755968661187414950051683857762873407603973974407767084040167106046924646566446851516344612138562065715940942073814545708470592690796904313752675262439537053927750758771670501253271621474689371706130069283910935550609363984211414517358245600270353914157709068848517517129498784915885796110800154988967757592580143502791357730117939703455234559916380062692783802792318946869146293569530980537874048188335190238608754358240731930199158232572568797574125757729661398588168823435793474105661745264951204152892364013095513320315360991481981103968257966367153450885707732761344041665800012411439671828367559484528665524598316043900411653966925870968825015626402200021342894648421377599585239631824797263548000213560937798645838366269902832735325008723728644768750920622062548508247294324701930677137190680855679393499818759373883055495081161326633778107736630284703251513125215135720352923321818591010881019910578791902793555061664640161949320193477815103123449263785280672974186238741808375826928396768019279421690225550595568545690962524700673191654711535543932072512507725187566064901361306858171381081796988031433570585549037595973352593864970257307839630735088899831250806552173824710223773574905158789393364377304541215373488880861430245230918754603828405538959643814918570146377509078998632133735124796201954883664755768536654990632480395797858745416319557941737069338608689861532971985247232745856868982480962143920479947578034731512259482424639119568387986992076557466486853332901891461402482759184615005324447172626604318207702734149805486620006709439570210029536216556571406763670934864556198412248773239193518324789527370458753036612336016197645310466788257531975594890431751304087868638985917114387222492811750516678351554427433775666108138048524457625068151913548434739413109057838553955033517599636435425145014427188839106355847453228368115131077737464021028857945228762855758116023992658720772759222006069748071160301706754937698694924543247415176013601293691759285512712051019231080875260636297526484692756766253947628827510693490832187637186523202289933638423434472035196610252413094850351781672694241893492974116261445011061360762259830793613800982273586633483766743832591407263843909573088127134709370415039198452678059413667395038954882222661308834962722878252177440414790984658189799065613413623055294506739429862365312274756788522857071901852493987529186045093622861007116721783882192391471044102299757975718214578823717478379760037472415236802616477916976839293588964797350536787253846264429523210910761561978315478896826534472210696269594485442913209815648373788307041696856762067828749741375202762741962063147010742916808888296571130813381972331602690639636052285039547507230844991901094773138228049122506745074199841929992060604836080380400147048009506694245393821648070098861606183368414290321601056410143257347527739815955290251954870217284993650882083692798613764512533634030626467493016453426334479842338168962779162175599235680530912594293618391379888659677082283455542239868246695659239159088382576147054779238309230391482184667926239623161166344035106940291271088702203573914682938127057335471673664776563359209656713699370932876270514521476)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [11463960657247430432644335705255773438189944019,3723877189608053106897246240068,232516745730440198655762961696340999129626035200391936570531080288476534324568,93912765704200860249255319730199123607542362455490,769333376648769895672935505796795963778398653508402679,411425960393242599122131947544792248357743371446348012249266798079]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 370128986198664057175635003155805382692920229824082775666032954638790750789007306444624660174102103435426968800807676483570612297161756280286251917884536199696991402206650592021045618813739711185162837299626286583572026548700162492361996524389214971271665364985587163781424558110559245321736257203453523863839454274821766297530808066443573763284326776125688627197102950662329675715860642672066362603451452895235330622562386890045977095349971352099752013515928153587304863397942044883264095203342839494185246377738995315287423317072809029806333616065446488347234620104730466505221667593982509347892897803276206688191377934965934861895841971279316571319884397844939146426116404180920605697617797111594290324204796611057572198788281523377112319920666031993539436906038120366759364862645071774310381868295528681740734212500925544536194939449366304597941497444952199655984157512441951194370732530908272158266080736238398698913099668806962254783895602668053119820731898317161130994044261150573625326339840307352216122629858786297570383229779513068212559067063480524066072288399521189935209337226182891086860104077873287426382774515707368870839474183108323351898577306778391305252702248361393488364944467462753010445875717964866780473471968034109118443673913135714177281429113168751735409682692774416075169146540335716520556135592219801559851664354051599828983608032909399191715447576696469734040203364296544988778932106226240961829909551766709798409182583064762250158391322857362865373353547212641867980308622896748113156567790379915849299738042521578075433719905901225312281860458787666864102314393070050329304135336365610026396849259188856491772774577236085329951769400696528357223467996308285251453607418208208612478205538560558849748251604554742096887629132291987920082698186754935905988505968555904666003697863296459859313862917476990634563822733035861981257989669641616917815962816765949450184344152965602508168687019672617938717575887243830926568994539691027203680259527172214625459113240288758979482203747073104324450653551357165479057373198312435824607511113690088847398002903227774054216522633020774141313882015751368878597876019500215759331130560016862305163364691636013198313269666284436905951155114347290429000423411794464747995778061451908054101757148311591542900743986101910609709351068385812628989143877576806948209856864613650913367712800601053903492723750615807830613899117068814300356575658143384752244610633336618094196971595362133459261874334579103276221979685172004894765536658114858587977692083059937487321538259398513629766963379855038807074836720253556033949232988218612963637938013446916249179741049502809646659040054224688351009108239036078488807713808207358793640193532566464859985040577263157749301579939399349671944638563986823467165721)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [11463960657249134254087458205227576426348068453,11463960657247430432644335706246580749374242406,11463960657247430432644335705255773438189944423,93912765704170950104222398106900659525919773212541,6302379021505072523295046740309819968908400240920741199766,3464769508398178199764534260278059023617302501538697208789529849380814,51629088944169554110833022896618045203432092453739895959240701,70273874351574686784576239954651306107605534371587634412447438992032358946292140529505813405255483391]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 258949429169004759395077152037955954834630891458968934088692180730950637442348855828741927826707461783111030389747062215523177954045461332554943897020971453211941780786853333857312570050508124713681764192462990759997007921228568738258538427218148411150405042846352536503768693498586798941905903904162685738632063403467193068489821664795072343637229107994336579597280760731368845039864070865326557762257064372061081801412652733045092467469228253147391763394215227446451506825746387228486378695229044720722757532502143199792974767952324083658931957952786117162363685033648813104932099681355194282136831187105921607967736562596901837596617703158001043181523582232799473373170862275358630673160753935551378146350036834384153506852920139589565998691988286228163187717618256194218728679291342214635810174762732572956783801221260352190562364271435527501559874220295485377729050909738376588194025321335146443276125808759923502931377252978997101160130246009830939096283897317668170781100841369960171214065981390533289890658917526495464464797645998660700247730233318496273272683665244173449131719038943097105490464006954884059344128229787824154123183847300138499173674265043375903033578303618173525580166720772465512742818870096802526678566146984029668332176244223272903942637615653150684244784721703956879946035184693301970427185241768739583867071107488267055435912646988291629896118640603857115388561832979956094967785015048731659619469806306616454045286439484973643070638219317004797245632050609468116720831087238924750952818505347019066535261092323313137991444206724487976038246516795857837396478926471964800188618016993383207820257563049925801272940586978192824838945287148791987459040231636169439109547525136051377805840523285051299015979720817756090539796420879767389965119999421065492765567851356492563787578217846671117544004400851039763751111140733629681321636993048211098030095201369644341243386368185390441208298424027377981949750481504023907679831609355009030632994824838801029254453126894123037072603800719349454704540586849084216257531686540070605412971833621379100885356013724320969384543260814678383871896663908894366122148633129254187321770028007911054030572472689414884180641843674434103760781909531454758232598930309783247348573862783966088410117467987707335989073117539580862985787617189139387962064669652329873591259007942186785972590950961636016906354495138470812895228777121071090954955041528528023410317972901833133357854621201356088103844341640712463124841112944890363612688426119923644105088500454393095118550960793663141827924803683435357742788291714825824670460558892428894013936337128452280737957521485358155867166114785998886909565838101219516529658986445345168888057016916423504088577195451291976438476133919352901154718628387398879859053241226298853589152839010825671407873350569184)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1399409259917899222734904260895475860684929]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 130 s24 16384 (Replay.Compact.unpack 130 16384 108716822859330490795407757008753645289833179200281100958834267022488876345566443414055103374800370834230365136275959684573717741592901980027307312462688132883738938976443708097650664439275853112164314004924271480413326860428937706050839787936522691921622937318167698597756695341076819646996858025299592744690671591857740207789811156373084727843908253662493082691755354228204778164836619738120823571124588879969199583756118594818006290680162451809714101700710417890579732418517040659588461297152340979740693795601255275540495905669691200779972018882987793203769859729385767914716401671483330769717067331941701902507099411114085025151611361153113716533429277298630910876530176245237335465)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 246086459182333369430647972612196910833771078094594507060444594030234983989248 := by
  have h := step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))) 16513
  rw [show get s25 16513 = 246086459182333369430647972612196910833771078094594507060444594030234983989248 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have bit9 : assign z 126 = true := by
    have eq : assign z 126 = true ↔ Seen z 61 1 := cell (x:=61) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (246086459182333369430647972612196910833771078094594507060444594030234983989248 : Nat).testBit i → i=29 ∨ i=41 ∨ i=64 ∨ i=156 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=244 ∨ i=253 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (246086459182333369430647972612196910833771078094594507060444594030234983989248 : Nat) < 2^k := lt_of_lt_of_le (show (246086459182333369430647972612196910833771078094594507060444594030234983989248 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (246086459182333369430647972612196910833771078094594507060444594030234983989248 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=64 ∨ i.val=156 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=244 ∨ i.val=253 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
