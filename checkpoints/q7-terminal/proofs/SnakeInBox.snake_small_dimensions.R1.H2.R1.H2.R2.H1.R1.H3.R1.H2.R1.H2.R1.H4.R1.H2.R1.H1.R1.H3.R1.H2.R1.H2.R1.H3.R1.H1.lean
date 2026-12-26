import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
def trieLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275125763) (leaf 2348867587)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))))) (.fork (.fork (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187))) (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 81922811273347))) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 90719709601923)))))) (.fork (.fork (.fork (.fork (leaf 108311895646339) (.fork (leaf 7231862348606289805445) (leaf 39035280089091))) (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 84122371432581) (leaf 110511187370117))) (.fork (leaf 110511187435657) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932))))) (.fork (.fork (.fork (leaf 41232558546947) (.fork (leaf 41233498071043) (leaf 111609893707907))) (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 1155085)))) (.fork (.fork (leaf 42333143965709) (.fork (leaf 81000834017446539126980612) (leaf 95117487743109))) (.fork (leaf 112711552868493) (.fork (leaf 25840603766799) (leaf 96217938927759)))))))
def trieLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7600842263877932630150) (.fork (leaf 7600842271574514024582) (leaf 114909770817677))) (.fork (leaf 6493974569610265067656) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)))) (.fork (.fork (leaf 7674638256168252850312) (.fork (leaf 7674638256168252833928) (leaf 14844816416771))) (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416425328771) (.fork (leaf 98416693764227) (leaf 1220629))) (.fork (leaf 29138736029715) (.fork (leaf 29139004465171) (leaf 46731190509587)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46732801187861)))))) (.fork (.fork (.fork (.fork (leaf 83418980732527781374738436) (.fork (leaf 117108257235091) (leaf 117108257235077))) (.fork (leaf 7822230220957683957892) (.fork (leaf 1237015) (leaf 47830836387863)))) (.fork (.fork (leaf 100615582834835) (.fork (leaf 100615985504407) (leaf 118209782161559))) (.fork (leaf 100615985488019) (.fork (leaf 118209782145171) (leaf 118209782210711))))) (.fork (.fork (.fork (leaf 7895918115861830975622) (.fork (leaf 1253401) (leaf 84628054252200188107210772))) (.fork (leaf 119307280507029) (.fork (leaf 119307817394327) (leaf 119307280507017)))) (.fork (.fork (leaf 119309428072601) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488))) (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)))))))
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969822190145161560200) (.fork (leaf 1269787) (leaf 32437673631771))) (.fork (leaf 50029859676187) (.fork (leaf 32437539397651) (leaf 50029725442067)))) (.fork (.fork (leaf 50031738724379) (.fork (leaf 6862900449933387776138) (leaf 8043618171440365453450))) (.fork (leaf 85837127663781805736280084) (.fork (leaf 85837127663781805736280076) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 1302559) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798350))) (.fork (leaf 122606352326807) (.fork (leaf 122606218043535) (leaf 7010483411371519295630)))) (.fork (.fork (leaf 8191210140627843104918) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (leaf 8191210140077751713934) (.fork (leaf 1318945) (leaf 18144022470681)))))) (.fork (.fork (.fork (.fork (leaf 18144022470673) (.fork (leaf 53328528793629) (leaf 53328528793625))) (.fork (leaf 53328528793617) (.fork (leaf 53328528777241) (leaf 53328528777233)))) (.fork (.fork (leaf 53328528744465) (.fork (leaf 88521357598865) (leaf 106113677910169))) (.fork (leaf 123705863954585) (.fork (leaf 106113677910161) (leaf 123705863954577))))) (.fork (.fork (.fork (leaf 123708011454623) (.fork (leaf 106113677861009) (leaf 123705863905425))) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 8264866511433774596240)))) (.fork (.fork (leaf 1335331) (.fork (leaf 23641983311875) (leaf 54428308889603))) (.fork (leaf 87650737709102135901454371) (.fork (leaf 91820295217283) (leaf 94019452690563)))))))
def trieLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 98417499201667) (.fork (leaf 8338730055520019054755) (leaf 1351717))) (.fork (leaf 55528894275619) (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 125905692565667) (.fork (leaf 125905692565637) (leaf 1368103))) (.fork (leaf 88858040197222780681601030) (.fork (leaf 100617059360931) (leaf 127005875364007))))) (.fork (.fork (.fork (leaf 8486285992611741450374) (.fork (leaf 1400875) (leaf 32438747488291))) (.fork (leaf 58827831894059) (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)))) (.fork (.fork (leaf 129204361732267) (.fork (leaf 103915728511141) (leaf 130304812916909))) (.fork (leaf 130304812884133) (.fork (leaf 130304812884109) (leaf 8707655931444491223180)))))) (.fork (.fork (.fork (.fork (leaf 1433647) (.fork (leaf 131403519221927) (leaf 96218744414351))) (.fork (leaf 131403384938639) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)))) (.fork (.fork (leaf 91880723694654925561987088) (.fork (leaf 106114751783085) (leaf 97318524526737))) (.fork (leaf 132503030849709) (.fork (leaf 106114751783057) (leaf 132504104607919))))) (.fork (.fork (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))) (.fork (leaf 1466419) (.fork (leaf 63225878454323) (leaf 63225475784739)))) (.fork (.fork (leaf 63225475784723) (.fork (leaf 133602945163427) (leaf 133602945163411))) (.fork (leaf 1482805) (.fork (leaf 31339638464533) (leaf 93089501971846011145191444)))))))
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025196665124454420))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 1499191) (leaf 7010591510958326464662)))) (.fork (.fork (leaf 9076653869361651925158) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))) (.fork (leaf 9076653869361651826838) (.fork (leaf 9076653868811560468630) (leaf 1515577))))) (.fork (.fork (.fork (leaf 66524279119897) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (leaf 136901614297241) (.fork (leaf 136902151184537) (leaf 94905178124558541550665770)))) (.fork (.fork (leaf 94905178124558541550665754) (.fork (leaf 94905178115550791936065562) (leaf 1548349))) (.fork (leaf 33539064504349) (.fork (leaf 68723570860085) (leaf 68723570860061)))))) (.fork (.fork (.fork (.fork (leaf 68723570810909) (.fork (leaf 139101174472877) (leaf 1564735))) (.fork (leaf 34638576082975) (.fork (leaf 69823216705583) (leaf 69823216705567)))) (.fork (.fork (leaf 69823216607263) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))))) (.fork (.fork (.fork (leaf 140200686117023) (.fork (leaf 105015642808479) (leaf 140200551833775))) (.fork (leaf 140200551833759) (.fork (leaf 140200551768223) (leaf 1581121)))) (.fork (.fork (leaf 9445602264933327044768) (.fork (leaf 1613893) (leaf 42336097181701))) (.fork (leaf 55531042054213) (.fork (leaf 55531042086981) (leaf 55531042021381)))))))
def trieLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117111747322053) (.fork (leaf 125908377215173) (leaf 125907571875973))) (.fork (leaf 125908377247941) (.fork (leaf 125908377182341) (leaf 7822338331541218279556)))) (.fork (.fork (leaf 70) (.fork (leaf 198) (leaf 4899528711))) (.fork (leaf 5839052807) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134))))) (.fork (.fork (.fork (leaf 15503794375) (.fork (leaf 15503909063) (leaf 15503777927))) (.fork (leaf 69521130762156212991049862) (.fork (leaf 57730333745223) (leaf 128106595147973)))) (.fork (.fork (leaf 110514274869385) (.fork (leaf 119311039013063) (leaf 128107132035271))) (.fork (leaf 114912455614601) (.fork (leaf 128107668906183) (leaf 119310502125705)))))) (.fork (.fork (.fork (.fork (leaf 74) (.fork (leaf 202) (leaf 817072465783336024931681452042))) (.fork (leaf 14698520779) (.fork (leaf 13758980235) (leaf 14698504331)))) (.fork (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 1679437))) (.fork (leaf 42336231399437) (.fork (leaf 59929625469003) (leaf 114912724082885))))) (.fork (.fork (.fork (leaf 130306155323595) (.fork (leaf 114912724082829) (leaf 121509793849541))) (.fork (leaf 130305886871749) (.fork (leaf 130306960629963) (leaf 8707854109071898083468)))) (.fork (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 1712209))) (.fork (leaf 62127843418185) (.fork (leaf 62128917192781) (leaf 62128917192777)))))))
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62128917192721) (.fork (leaf 132506252353741) (leaf 132505178579089))) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))) (.fork (.fork (leaf 132506252353681) (.fork (leaf 8855446076609906966728) (leaf 1728595))) (.fork (leaf 63227757764691) (.fork (leaf 63228026200147) (leaf 63227623530515))))) (.fork (.fork (.fork (leaf 102157552558725185994768402) (.fork (leaf 133605361361107) (leaf 133604958691475))) (.fork (leaf 1744981) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 9003002018649834406084))) (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 119311441748167)))))) (.fork (.fork (.fork (.fork (leaf 122610110881991) (.fork (leaf 119311441649815) (leaf 122609976533143))) (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 66526426882133)))) (.fork (.fork (leaf 48934106603545) (.fork (leaf 66526963769431) (leaf 53332287348761))) (.fork (leaf 66526426882073) (.fork (leaf 66526963769429) (leaf 53332287332377))))) (.fork (.fork (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 66526426767385)))) (.fork (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136904298930391))) (.fork (leaf 123709622509721) (.fork (leaf 136903762043033) (leaf 123709622493385)))))))
def trieLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697))) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930377)))) (.fork (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (leaf 9150593986187843240136) (.fork (leaf 8265118743802991411352) (leaf 51133398212635))))) (.fork (.fork (.fork (leaf 121510733373595) (.fork (leaf 122610245001371) (leaf 9224371956933029675162))) (.fork (leaf 1810525) (.fork (leaf 68725987057755) (leaf 68725718605909)))) (.fork (.fork (leaf 51133398294557) (.fork (leaf 68725718605853) (leaf 68725987057749))) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 68725987057693)))))) (.fork (.fork (.fork (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 68725718491165))) (.fork (leaf 105180088500219139439820828) (.fork (leaf 123709890978005) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218709) (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492))) (.fork (leaf 9298167940976408625308) (.fork (leaf 1826911) (leaf 69825498701911))))) (.fork (.fork (.fork (leaf 69825498701855) (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982))) (.fork (leaf 140202833862875) (.fork (leaf 140202833862871) (leaf 123710025162911)))) (.fork (.fork (leaf 140202833862815) (.fork (leaf 140202699612375) (leaf 122610245099679))) (.fork (leaf 140202699612319) (.fork (leaf 140202699579551) (leaf 9371954918371161194702)))))))
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8265145767599913156766) (.fork (leaf 9371954918370892693662) (leaf 106390194929471084095537232))) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929469984315408416)))) (.fork (.fork (leaf 9445746397716005191840) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848))) (.fork (leaf 9445746396616225063072) (.fork (leaf 63228831637603) (leaf 63229100073059))))) (.fork (.fork (.fork (leaf 63228697403427) (.fork (leaf 63229100089443) (leaf 133606166798563))) (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 1876069)))) (.fork (.fork (leaf 57731139018789) (.fork (leaf 107598678076773038304280612) (leaf 9003074085041039229124))) (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))))) (.fork (.fork (.fork (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 1892455))) (.fork (leaf 108203214782563847118798886) (.fork (leaf 131407277777095) (leaf 135805324288199)))) (.fork (.fork (leaf 128108608413863) (.fork (leaf 131407143297191) (leaf 9076870068535266394278))) (.fork (leaf 1908841) (.fork (leaf 62129454243941) (leaf 66527500755045))))) (.fork (.fork (.fork (leaf 66528037642343) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (leaf 66527500738633) (.fork (leaf 66528037642313) (leaf 132506789404901)))) (.fork (.fork (leaf 136904835916005) (.fork (leaf 136905372803303) (leaf 136905372803301))) (.fork (leaf 132506789388489) (.fork (leaf 136904835899593) (leaf 136905372803273)))))))
def trieRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9150634525732254580904) (.fork (leaf 9150666052579047833768) (leaf 1925227))) (.fork (leaf 59930564976683) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)))) (.fork (.fork (leaf 138004750229707) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (leaf 62129722712165) (.fork (leaf 68727060930667) (leaf 68726792478821))))) (.fork (.fork (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 68727060930637))) (.fork (leaf 68726792429645) (.fork (leaf 110016382146554406048989228) (leaf 132507057873125)))) (.fork (.fork (leaf 132507057873069) (.fork (leaf 130307900350637) (leaf 132507057823949))) (.fork (leaf 132507057823917) (.fork (leaf 132507057627309) (leaf 130307497500845)))))) (.fork (.fork (.fork (.fork (leaf 1957999) (.fork (leaf 69826572574827) (leaf 62129856929839))) (.fork (leaf 69826572574823) (.fork (leaf 69826572574767) (leaf 69826438324327)))) (.fork (.fork (leaf 132507192090855) (.fork (leaf 140203907735787) (leaf 132507192090799))) (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735727))))) (.fork (.fork (.fork (leaf 8855513644349823500462) (.fork (leaf 1974385) (leaf 111225898279995991999184976))) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279994892218925104) (leaf 132507192107217)))) (.fork (.fork (leaf 132507192074449) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896))) (.fork (leaf 8892402629997261095088) (.fork (leaf 9445818464107209818288) (leaf 9445818463007429755056)))))))
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395))) (.fork (leaf 8255348851) (.fork (leaf 7852679251) (leaf 7852679219)))) (.fork (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (leaf 7986896947) (.fork (leaf 8255332435) (leaf 8255332403))))) (.fork (.fork (.fork (leaf 7718199347) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691))) (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547)))) (.fork (.fork (leaf 16443662515) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (leaf 16577880275) (.fork (leaf 16577880243) (leaf 16846315747)))))) (.fork (.fork (.fork (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867123) (leaf 66528306159717))) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415269))))) (.fork (.fork (.fork (leaf 68727329415253) (.fork (leaf 68727329415221) (leaf 64329148571733))) (.fork (leaf 64329148571701) (.fork (leaf 64329148440629) (leaf 136905641320677)))) (.fork (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 139104664576229))) (.fork (leaf 134706483732693) (.fork (leaf 2023543) (leaf 69827109511283)))))))
def trieRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528440377447) (.fork (leaf 66528440377431) (leaf 69826975260775))) (.fork (leaf 69826975260759) (.fork (leaf 140204444672243) (leaf 136905775538407)))) (.fork (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 140204310421735))) (.fork (leaf 140204310421719) (.fork (leaf 140204310421687) (leaf 135805995376823))))) (.fork (.fork (.fork (leaf 135805995245751) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 136905641238745) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))) (.fork (leaf 9187586568371679461560) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)))))) (.fork (.fork (.fork (.fork (leaf 69827377979507) (.fork (leaf 68727732068411) (leaf 69827243696187))) (.fork (leaf 67627683504187) (.fork (leaf 67627683373115) (leaf 140204578857195)))) (.fork (.fork (leaf 140204578857179) (.fork (leaf 2072701) (leaf 114852675792889672658419804))) (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))))) (.fork (.fork (.fork (leaf 114852565098911132447113276) (.fork (leaf 114852675792886373586534460) (leaf 2089087))) (.fork (leaf 69826975096895) (.fork (leaf 69826438225983) (leaf 115457138711704186634747998)))) (.fork (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)))))))
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445881521099733975230) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766))) (.fork (leaf 9408965512754617893054) (.fork (leaf 70927023841401) (leaf 70927023841393)))) (.fork (.fork (leaf 70927023841377) (.fork (leaf 70927023808625) (leaf 70927023808609))) (.fork (leaf 70926889590897) (.fork (leaf 70926889590881) (leaf 70926889525345))))) (.fork (.fork (.fork (leaf 70926621089889) (.fork (leaf 3162371) (leaf 3187075))) (.fork (leaf 3195139) (.fork (leaf 3227907) (leaf 3252619)))) (.fork (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479))) (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795)))))) (.fork (.fork (.fork (.fork (leaf 3547567) (.fork (leaf 3244301) (leaf 3178773))) (.fork (leaf 3522841) (.fork (leaf 3375389) (leaf 3490077)))) (.fork (.fork (leaf 3522845) (.fork (leaf 3408159) (leaf 3490079))) (.fork (leaf 3359011) (.fork (leaf 3178789) (leaf 3211559))))) (.fork (.fork (.fork (leaf 3244331) (.fork (leaf 3326251) (leaf 3244337))) (.fork (leaf 3375413) (.fork (leaf 3391797) (leaf 3424565)))) (.fork (.fork (leaf 3506485) (.fork (leaf 3522869) (leaf 3359035))) (.fork (leaf 3391803) (.fork (leaf 3440955) (leaf 3506491)))))))
def trieRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3522875) (.fork (leaf 3350935) (leaf 3547567))) (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3342663)))) (.fork (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3244363))) (.fork (leaf 3260747) (.fork (leaf 3293515) (leaf 3342667))))) (.fork (.fork (.fork (leaf 3277139) (.fork (leaf 3342675) (leaf 3391829))) (.fork (leaf 3424597) (.fork (leaf 3490133) (leaf 3178845)))) (.fork (.fork (leaf 3211615) (.fork (leaf 3244383) (leaf 3318163))) (.fork (leaf 3342687) (.fork (leaf 3375457) (leaf 3408225)))))) (.fork (.fork (.fork (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3424613))) (.fork (leaf 3359079) (.fork (leaf 3408231) (leaf 3359083)))) (.fork (.fork (leaf 3457387) (.fork (leaf 3309933) (leaf 3285391))) (.fork (leaf 3408241) (.fork (leaf 3457393) (leaf 3482023))))) (.fork (.fork (.fork (leaf 3424627) (.fork (leaf 3252619) (leaf 3408249))) (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3539321)))) (.fork (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869))) (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3473789)))))))
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3506557) (.fork (leaf 3539325) (leaf 3359103))) (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 67)))) (.fork (.fork (leaf 195) (.fork (leaf 10200743943) (leaf 10201653272))) (.fork (leaf 10469212167) (.fork (leaf 10470088732) (leaf 11274616839))))) (.fork (.fork (.fork (leaf 11275395112) (.fork (leaf 11678048302) (leaf 14228185172))) (.fork (leaf 15033171975) (.fork (leaf 15033491552) (leaf 15301640199)))) (.fork (.fork (leaf 16644104312) (.fork (leaf 17046683655) (leaf 17046757502))) (.fork (leaf 10201686040) (.fork (leaf 10470121500) (leaf 11274616843)))))) (.fork (.fork (.fork (.fork (leaf 11275427880) (.fork (leaf 15033524320) (leaf 16644137080))) (.fork (leaf 16912572540) (.fork (leaf 83572547584016) (leaf 92368640737296)))) (.fork (.fork (leaf 85772107743256) (.fork (leaf 92369177608216) (leaf 102264782405656))) (.fork (leaf 10201194520) (.fork (leaf 116558433779736) (leaf 123155503644696))))) (.fork (.fork (.fork (leaf 125354526933016) (.fork (leaf 131951596797976) (leaf 136349643374616))) (.fork (leaf 139648178307096) (.fork (leaf 86871887822876) (leaf 92369446043676)))) (.fork (.fork (leaf 102265050841116) (.fork (leaf 10469629980) (leaf 116558702215196))) (.fork (leaf 123155772080156) (.fork (leaf 125354795368476) (leaf 136349911810076)))))))
def trieRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138548935098396) (.fork (leaf 139648446742556) (leaf 92369580261406))) (.fork (leaf 102265185058846) (.fork (leaf 116558836432926) (leaf 123155906297886)))) (.fork (.fork (leaf 138549069316126) (.fork (leaf 139648580960286) (leaf 94569274638376))) (.fork (leaf 95668786282536) (.fork (leaf 102265856147496) (leaf 11274936360))))) (.fork (.fork (.fork (leaf 13892911144) (.fork (leaf 116559507521576) (leaf 123156577386536))) (.fork (leaf 125355600674856) (.fork (leaf 131952670539816) (leaf 136350717116456)))) (.fork (.fork (leaf 138549740404776) (.fork (leaf 139649252048936) (leaf 139649654702126))) (.fork (leaf 116560715481146) (.fork (leaf 123157785346106) (leaf 125356808634426)))))) (.fork (.fork (.fork (.fork (leaf 138550948364346) (.fork (leaf 139650460008506) (leaf 15033172047))) (.fork (leaf 15301640271) (.fork (leaf 17046683727) (leaf 123159530176596)))) (.fork (.fork (leaf 125358553464916) (.fork (leaf 136353669906516) (leaf 138552693194836))) (.fork (leaf 139652204838996) (.fork (leaf 125359358771296) (leaf 131956428636256))))) (.fork (.fork (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376))) (.fork (leaf 136354743648356) (.fork (leaf 138553766936676) (leaf 139653278580836)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 139654083887216))) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩,⟨⟨(m.upC 5 0 [7, 13, 37] (by decide)),⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.upC 7 1 [5, 15, 39] (by decide))⟩⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 0, 24] (by decide)),⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩,⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨(m.upC 11 1 [10, 9, 43] (by decide)),⟨(m.upC 11 1 [10, 15, 43] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩,⟨(m.upC 12 0 [13, 14, 44] (by decide)),⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 8, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)),⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 14 (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨(m.upC 14 1 [15, 10, 46] (by decide)),⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [14, 13, 7] (by decide)),⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)),⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)),⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩,⟨(m.upC 15 1 [11, 31, 47] (by decide)),⟨(m.upC 15 1 [7, 31, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))⟩⟩⟩,⟨⟨(m.sepC 16 (by decide)),⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [17, 0, 48] (by decide))⟩⟩,⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 16 1 [18, 24, 0] (by decide)),⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨(m.upC 17 0 [16, 25, 49] (by decide)),⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)),⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨(m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)),⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),⟨(m.sepC 20 (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),⟨(m.upC 21 1 [23, 17, 29] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩⟩,⟨(m.upC 21 1 [17, 29, 53] (by decide)),⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 22 (by decide)),⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩⟩,⟨(m.upC 22 1 [18, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 23 0 [22, 21, 19, 31, 7] (by decide)),⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)),⟨(m.upC 23 1 [21, 31, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩,⟨(m.sepC 24 (by decide)),⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩,⟨(m.sepC 25 (by decide)),⟨(m.upC 25 0 [27, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLR :=
  ⟨linkRootsLLRL m,linkRootsLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLL {f : Assignment} (m : Model f) : Replay.Claims f trieLL :=
  ⟨linkRootsLLL m,linkRootsLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),⟨(m.sepC 26 (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),⟨(m.upC 27 1 [26, 31, 11] (by decide)),(m.upC 27 1 [26, 31, 59] (by decide))⟩⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨(m.upC 29 0 [28, 25, 13] (by decide)),⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [25, 13, 61] (by decide)),⟨(m.upC 29 1 [31, 21, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),⟨(m.upC 30 1 [31, 26, 22] (by decide)),(m.upC 30 1 [31, 26, 14] (by decide))⟩⟩,⟨(m.upC 30 1 [31, 26, 62] (by decide)),⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 14, 62] (by decide)),⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 37, 1] (by decide))⟩⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩,⟨(m.upC 34 0 [42, 2] (by decide)),⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.sepC 39 (by decide))⟩⟩,⟨(m.upC 39 0 [37, 35, 55] (by decide)),⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.sepC 40 (by decide))⟩⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨(m.sepC 41 (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩,⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)),⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩,⟨(m.upC 43 0 [47, 35, 11] (by decide)),⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)),⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩,⟨(m.upC 45 0 [47, 41, 13] (by decide)),⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [41, 37, 13] (by decide)),⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩,⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩⟩⟩⟩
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
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨⟨⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),⟨(m.upC 48 0 [50, 52, 56] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩,⟨⟨(m.upC 49 0 [51, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩,⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩,⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [54, 60, 36] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨(m.upC 53 0 [52, 55, 49] (by decide)),⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 50, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 50] (by decide)),⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),⟨(m.sepC 55 (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 1 [54, 51, 39] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨⟨⟨⟨⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩,⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [40, 24] (by decide)),⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨(m.upC 56 1 [58, 40] (by decide)),⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩,⟨⟨(m.sepC 57 (by decide)),⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 59 1 [57, 51, 43] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩,⟨(m.upC 62 0 [58, 46, 30] (by decide)),⟨(m.upC 62 0 [54, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLR :=
  ⟨linkRootsRLRL m,linkRootsRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRL {f : Assignment} (m : Model f) : Replay.Claims f trieRL :=
  ⟨linkRootsRLL m,linkRootsRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨(m.bitC 0 1 (by decide)),⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 11 (by decide)),⟨(m.bitC 5 2 (by decide)),(m.bitC 9 0 (by decide))⟩⟩,⟨(m.bitC 11 5 (by decide)),⟨(m.bitC 13 0 (by decide)),(m.bitC 13 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 13 5 (by decide)),⟨(m.bitC 14 1 (by decide)),(m.bitC 14 4 (by decide))⟩⟩,⟨(m.bitC 16 0 (by decide)),⟨(m.bitC 17 0 (by decide)),(m.bitC 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 20 2 (by decide)),⟨(m.bitC 20 5 (by decide)),(m.bitC 23 2 (by decide))⟩⟩,⟨(m.bitC 25 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 4 (by decide)),⟨(m.bitC 25 5 (by decide)),(m.bitC 28 0 (by decide))⟩⟩,⟨(m.bitC 28 1 (by decide)),⟨(m.bitC 28 2 (by decide)),(m.bitC 28 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 28 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩,⟨(m.bitC 36 3 (by decide)),⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 40 3 (by decide)),⟨(m.bitC 40 5 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 41 4 (by decide)),(m.bitC 45 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 46 1 (by decide)),⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨(m.bitC 46 5 (by decide)),⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 47 4 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 49 2 (by decide))⟩⟩,⟨(m.bitC 50 0 (by decide)),⟨(m.bitC 50 1 (by decide)),(m.bitC 52 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 52 3 (by decide)),⟨(m.bitC 53 4 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨(m.bitC 55 1 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 56 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 1 (by decide)),⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩,⟨(m.conC 7 (by decide)),⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨⟨⟨⟨⟨(m.bitC 61 4 (by decide)),⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨(m.conC 6 (by decide)),⟨(m.bitC 62 1 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩,⟨(m.pairC 2 0 13 0 (by decide)),⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 19 0 (by decide)),⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩,⟨(m.pairC 2 0 47 0 (by decide)),⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 59 0 (by decide)),⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩,⟨(m.pairC 4 1 11 0 (by decide)),⟨(m.pairC 4 1 13 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 19 0 (by decide)),⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩,⟨(m.pairC 4 1 61 0 (by decide)),⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 13 0 (by decide)),⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩,⟨(m.pairC 11 0 38 0 (by decide)),⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 49 0 (by decide)),⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩,⟨(m.pairC 11 0 62 0 (by decide)),⟨(m.pairC 13 0 14 0 (by decide)),(m.pairC 13 0 19 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 13 0 28 0 (by decide)),⟨(m.pairC 13 0 38 0 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩⟩,⟨(m.pairC 13 0 47 0 (by decide)),⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 13 0 61 0 (by decide)),⟨(m.pairC 13 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩⟩,⟨(m.pairC 14 0 28 0 (by decide)),⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 61 0 (by decide)),⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 21 0 (by decide))⟩⟩,⟨(m.pairC 19 0 22 0 (by decide)),⟨(m.pairC 19 0 28 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 38 1 (by decide)),⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩⟩,⟨(m.pairC 19 0 49 0 (by decide)),⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 61 0 (by decide)),⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩,⟨(m.pairC 28 0 41 0 (by decide)),⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 28 0 61 0 (by decide)),⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩,⟨(m.pairC 38 0 49 0 (by decide)),⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩,⟨(m.pairC 41 0 62 0 (by decide)),⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩,⟨(m.pairC 49 0 59 0 (by decide)),⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 59 0 (by decide)),⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,43759341573,39464439814,43759407111,39464570888,43759538185,43759800330,81367350284300,151736094461965,327691245096975,362875617185808,433244361363473,362878838411282,433247582588947,59379265671189,332092513292310,340888606314519,340889143185432,393665701318681,393666775060506,94567933251611,217713235562524,367281180872733,376077810765854,393669996810271,19596021792,23354118177,27649085474,62015180836,62015639589,477244156055595,512428528144428,459649820430381,512430675628078,477242006474799,398961164933269543421546545,55033827379,63086891060,169343313154103,239718501879864,459650896138297,521224621297722,459650894303291,486039175204924,521223547293757,521227842523198,25503961152,29798928450,408630210234900743977504835,477245766996036,490440443531333,477245765029958,490439904563271,204533591281736,486042931925065,490440978436170,525629111111755,543221297156172,512434432610381,525628572143694,239722258862159,525630184984656,552019000922193,31947657298,33021399123,31409672276,31408623701,33021464662,31947067479,31946543192,31945494617,33020285018,33019236443,22281818204,66311589982,67385331807,65774129248,65773604961,65772556386,67385397347,66311000164,66310475877,66309427302,67384741991,67384217704,67383169129,60941766762,60940718187,56645750892,302267762492004626020765805,274910391472238,266113224183919,266113223659632,266113222611057,274909317206130,274909316681843,274909315633268,257312835670133,257312834621558,257308539654263,547622564827256,547622564302969,547622563254394,556418657849467,538822176313468,279308438048893,266113761120382,266113760596095,279307900653696,279307900129409,560817778692226,547623101763715,547623101239428,547623100190853,560817241297030,560817240772743,560817239724168,543220758712457,543216463745162,279309511921803,274910926442636,279308972953741,270508584964238,270504289996943,560818315169936,560818314645649,3723878398533908715133967536275,290175846595386507745562773,295012731564574974149791895,311907879299243541086212249,23909610725211147210906,10469216411,36780085405,38390698143,40538181793,44833149091,3490025637,7248122023,37853958313,38390829227,41612054701,129756600832174,116561923903663,116561923379376,402469311058097,402469310533810,394124871286943072905269428,191337842970806,200133935993015,186939257491640,481643276636345,468448598134970,226526510551227,235322603573436,222127925072061,235323140444350,508035851194559,516831944216768,503637265715393,696978715159895089184689961613275071385797,2476167837747515523381427867846,111947714761,111947911371,110876397772,473913975381508598435877072,494455678061052546466844882,2535534551182010454857556201683,2060145022143449308805405741268,113021456597,116241895638,24989077512599129068293972283920601,3733767402735228284338795319514,2416735832577565334771339530460,85080409585223917500413821525277937889,233350577779496902615503076,102286266598,113023684839,102284234984,297423793991242605182685418,309521760167592166357209323,28042366043830084112621,229723062631056051436032238,2535609505025548435034754519280,83086161844304760700203810415336296691,478750269027835068952154356,696981374102783342633197795423551758405881,3819501137640591611,3773396000105323967912179667196,113022505214,2535609513438380717716632735999,37783417958417406103809,2535592580064073812629827588356,470287788290532664729211146,20771653705709708188292620749050126,470277161668759962972721423,67797605706495997883648211980384342291,309522645683378482124132628,309522645683378482929438997,309521760131563359674536214,233350725533615477018628376,309521760077484981921517850,309521760077451992008266011,170161387157184808187556202357419348256,309522645521242299274334498,111948763428,94768894245,3050424501049752422387882791216,37783526058004213338418,37192671763905632932150,111950074167,4129922732009881355041239863608,3793203041324257920268678074681,102284038458,2535534550296548722723844034877,4169529558678970041954773569856,10385831768338971542009828030419266,1881880445346907620353327534403,308304126367774272855413061,34536232493505190302025,2535592586705838537843216519499,2466273982050450724810612576589,308303240906033336071000398,2535609513438380711117683921231,309522645683349892941975888,3763492480381408740881655828819,2535609513438380717717438042452,309522645593277903078920534,23204007592449161808782309384982872,301058836456188620449812827,70456386216624323759461067773664432479,309521760131547963826409824,372358007887384040822149474,115170382179,461828554846790351815905637,3367340786149004507199608328550,30992789678531565930422283925426536,30830530399284500837729454481379689,30830520495764186554687255288385898,30506011840789780536677421177147756,2436528362258832773967503987054,479948568225676996370370928,70452816175774495827795735522111000947,479958604479581744309408117,70457359891139638563532955323616924024,116242682233,3773381483992360453135567294842,308312981777792938081489275,461828407164757958756635008,3783299521304960605267365433730,114097164675,115168153988,3119720129029576518541408604550,253228318989209752806616308309103350157,27585315141253940271372237661835663,116242878865,459410555597551108461859221,309522055369566930322854294,3763492480676610742045980365207,84566512025,28558900509164714133691705498046875,102283252124,3773352469772257303686535319965,3773352469772257303688145932702,2436495720376259463445486866847,115169989024,3773381488715303467134850044322,84567298468,3119749143249625618192473395621,379621450313938518376616358,5709671416650001142840271284790201343992959401,28558900509164714133691707108659626,23041728506161468258095874416710059,30506011840789780536692826153062828,85080734083956028483959120700346536366,3367345621852282965716307153327,3763492480381408725488492253616,3763492480381300654490599133617,3763492480381408776077034000818,249922448552422044946299815446302036406,116241764791,163514598081719703039442570109407990202,307104349844871064906371516,34831632655246777520574,1328621887211119427156409596727208405373378,3050424501049698372594478256580,696981373615926283982748220930853237166534,3733767407458171298338078069191,287123632921345234632269049637967237578,3723878399124258614864468775373,9317956058027188911068416241286539404453251273538647953877,454574999821002989960434136,696981374102783361978372380764608531010010,2436495720376259463439580762587,36601258895891119215069,23909718829193849737695,33059484033738884518369,4540129834176254435,32321614270791040504293,3783299521305050712447506158054,696981373615698460698393135481845781008872,285338963446067922303619562,3793203037191682791817545257453,3773395996563116707419159269870,32026394321216353145328,459410703171527897864081906,2466254643221563339705142219251,282920816586794545225929204,2515764992124333273787344884213,2377133843235266624495679705590,308312538371269263399064055,278084522940468074709783032,2377115705658155273129506902521,2218658173032152630233998299642,2466258271770738309985568297467,2515764992124405432539136922108,2278072040624234737382498505213,1393962083348219515827363953236592911716862,170161387008598150450893989014234468863]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 218069805486282667468328829143828683434469606669674429158300210081281347925510924445428183588000250588663417115358585112499241213637372945614981754499476514617389699261623876519560852854938714564369527922735480641563779009874133179531065241208294948202688227445232090897747285641049686661590835995844298726438910725034476121350893071573158001965261708000528528211502120887949251153471913323704736530707881154979783661301674185608817356651358520333610311712845701850550085867839744975220648203507006062964927125075501798279171972469000394685630612885632554193516900720800477562603315448183403621430487271443200829537835736401559371816983079748325242231083657115033679249208311166572481807714617557107066606008628597409889239626476409104017345250549554851230273380583320539549625647124242670137447740472853502405775516508073978199688260746696460376235419720682285234818124526233767161360318328432498794775694487134108570797660775272138191671124194384986215151809977576034163690098764526476486418048389079446124465328766894714898619014436904194440441942321714659366526001495754584859116090618645548267042235114803040595245066658493693870067592029229303667383429759546821882619923218456178645776807555733049999667366314473470231207285658198812894529704684631918220298543317106937511782306153476179978456302653765412959292199182435281873993566898584168842707529442192347448591207795818238886661306686143695028132356089582980809646137873089886635140547598917354415411594993613085320104787945622001864984491265869259201273812205765059194184759962778523008244389324822674770322157984986979194912946290328952933775258313091341483674930258758386750219431680581505389769801396103721490412222569903047537265632497433863372450659631939183364558344249527659149371360475054692351471351895590620811737400910124616300583315732259558775711017769096391667607519523521655132877812648563599430944322928530123772667254948479436081087751558252837301046822013768942132273805181597190396452759972278411599783212508661299263840209832869797759772511989291581825082301696435351426906037979244846471212626460478302022746941641691977979896343800805639445701851240534988312456567308333376782848296689019610498908860796602798793293535925076751888255416833283300628659315302167268216109701460288784591013354685587579230601794426041026296134418677030436525988932263727498990329168365448737985374125025978328527934617809623230910277008756381567939100675824851823568789036832258601019254580094765639158812847386454386225913765848968223842808842262521004027740093732445674838084717758009601698350397074545877423160437787417348413647700846746902212370848347931713409379768271745111113179556087260798710342632853268579867328895307633016628761650080861412087828808421540380325197623959097203865956776007296756621648298892284809363840986473978419536041891738860995845229516357312792132814863787295237057055542233150785508694110744341507233702923161276159356909809162576748889186001642017968017942585855452058359830597666260328299833121246348146327070123972040285102972362063195359439189784960260541179197044974593386890820046801644073901050858976316791821182759716867806856055178631806116752922010190617477120897494758417752621207413874009487703580993238390451891438224520728629471755933749529921663251205413168981421761793440887411556857611211360167873636072262134214233731789106028008373205072851526205047130098670781071884458450308264017087056914612695019441882379873838034597776433142294007955999904166026966685351838274459810392441201548791690466500740255994356349907872432010393881300992538060871015174349852187594565939356561362192249402317354389226380413896063334236799158605974423740163066464187524347500208022376658488610901202261424782521611080354654879357974471526351698940536665998129764477276309512354765367752291196129281737864030287903822800293683122004058165501015560998038466213860457922414955116607083703633428521042540952732052647687879190002020001699635003681653756189572832433222506406883203093711856539740995028535441767477470578082069416191479232834109043527137268585482164218606611697159643070162563270196368949747575300036134302569873865144548232037463912575364721498062673485003834017906533652729679288896572081811027456404896391309861008179202)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [170161387157173929478096797224603488768,3763492480381408751883483222532,32174472685761461817861,27451601799733551108614,33945143970446965805575,29517817271173190390280,29517817253581004345865,355432160788891122726408714,423142632894712303955415563,423138205676134613663027724,324003336069786156507730445,1267801729533547841065361478158,3723878398533908715125376586255,3763491271455481050856539722256,3723878398533908730530352501265,30911660032861337989466484223644178,696981374102595161235098419262847787504148,493256788495342665231176213,493257378863210619048628758,493255017607924786206937623,483583611051007752809288216,4120007120223468589941995541017,4090296559280619463344416559645,4090301394983969988251246465567,115168219682,113023029795,475112864947218479671546405,475123491568991181428036135,484794898125908214825685545,489630601404366731524510251,282920816586794549789332012,282920816586794547641848365,282920816586794543883751982,282920816586794551936815663,282920816586794546031235632,282920816586794546568106545,2317694585100622522853365125682,2495970040015913428738102268467,2317687329479020945277100757556,2317687329479020954073193910837,30255578934535570723382,34682797512225863111223,25680894517037350785594,25680894486251025207869,24795342688717003559491,4576066273292423755,308312981777792936201654860,30831778316589461103425851427263055,155537688445777277236064237862169875025,295011698492852656843919955,32174472685761461916248,2416739461273719753907621892699,268409573888093161519682141,2436525944407211570107343934048,411048357058066173695496804,2535592586705838537851002163816,3060342538067312729345789694569,3763492480676610673863373525612,27451565702741575242350,304682365432396758633714288,203121971115918910366683761,2535534550296548722721964986994,279289906678997778231399029,299846662153940440689709686,36601637270827585770104,82955899514,3060299007143878265346250642043,27451601799733551272572,2535573237251068082550569996925,2535534551181992440460926030462,3109858921414632362678089486976,3050424501049698372588841570946,22717170333585195676965467746669187,9612937585880030404177053209725538007038655396531092525708,309522645611320897482625678,309518217924320449979716239,2218658173031323945910450524820,45677323562231731524274072920384882694458347557525,37045314008291889779351,5397357526731373475494443725714463767805498008,1350402617231220314772453588674158735266461,1285060426603059688525387742198205064155814,34831632655242214118056,19311062657428357257328349210710698,35126023839124121129645,20690504250582622634824543488971438,309522645467170511610942129,3109856503562993133419739550396,33101942368427631102561061720888025,10385811996363685016678019982037723,31731534681601819611868,85080734133492979066594167933251490533,259947093583189105867264743,461828554846816746537980649,3050424501049752422387882267370,256315296249730074923406061,31288488311733822853870,309522645467199112336872183,380830377250577804051321593,35421784130496021435132,34093618750726335107843,309522645232919560387007239,3892234614885201898028365320969,170161387157184803759653009348942369548,4050661917871631396599383659278,3050424501049698372587767829263,18243686561005654557808087485114705637470835476,2535534551182010448260486435606,3423140386208715546,37193104124837518545692,3763488853161210035830299431713,2466267943767591037377671598884,309521759789204022328333095,261155133526676654541411113,222466703393909317098967851,233349840089919731243094828,299849025120701881922097973,3773352469772257303688146195255,83086161844304760256977487909752542011,309522645683402684265075516,309522645611285711498974013,3050435381382074904257051628350,696981374102783336583550101968689448751939,369472147034950,36749391391605303513927,2515764992124333273786539578184,1663987281658921707677504770890,1663987281806495655844438217547,2535609513438380704522493203276,2387032521352044518912463147853,2416735833167915194939288621902,20528215254729396253992505972134735,44214974365894249751705042562472903095274088567634,2535609513438380717724418380627,1355848464654430051047490749235955831673684,3050387024349290319090063151958,36306507388855183971160,549962108707949380422198944963818795701087,2228552017807249618943145874274,31288416254140858667875,35049241881443712377145271124759396,170161387176995477069626962895728022376,1252388662049933446952602922602210836878186,33797732162838648165238,3723878398533872664338930373496,67797524626382444011397843746247807866,459410703171492704633394046,27585225986602111447124855753577344,149555675508627120747522684244203803526,33059375901157869917064,270830671523630291931272073,33060384775652712027019,13630789516704225927292148277973902,233348511491954676949619606,3783299521305122776650427077528,411053226980487224038822811,3723878398533818590357076349854,2535534551182010454859166815135,5575845161403293275908102450942037030537991101,85080734083975374691255843334925358014,5709682301696517132684382637595283649372754884,33945143977044304171973,2307798318193863359834839323592,680645826161727554313344410589044968657865,281713661888798176281105355,37783417916627104863180,37635411574486292730829,309522645467177113512547278,19960278086147424687330798748308431,276876482798848542256010192,20041358196073042928672510986949585,272040041290279719398937554,459410703171527889005482965,20771653702080126085675614175761370,411053227052551430178739165,4209143639198070324804252406750,2525696320241621097392370750431,170161873895369779399574727617863226336,3050430545678742395942117086177,4090276000014495575089557378018,165508034338067274143306388834926990307,10304612958345950833597208045687780,10304702164991035805239073043878885,23041778062452503310179474363814886,1393966070788699087696407362395447527478247,10385831800987052239343518724264936,11419370053230332051832299592329028817499984873,25070296340730316931745904729920490,19960169089388443691848181800866795,83086648750910034172654521025814074348,85080734083947566003203784101304636397,85080734143412215417198796830121137134,85080734004719403193737504735049454575,85080734083962073113039159651401110512,249922448552422045979533735536020296689,680641838234351290371258127511000225190900,1248192555934793988723529972610682611881254232887858165,1017711554404873293105251045721857102048736365873599478,696981374102595161235098419262841076454396,84416119897857997621231704809455358974,10884010602360002626146063374661227491332723711]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 807110806996330461230688054048637910553882764356730685594680223576546741001331961545208657877747723040808708200854500751113152699291674307992998434623375653107178081509185427948608678837369880327467768735906874064924511948514691339942666008355622612359623533059831580301056834597250350100134596633745830840071051052751431208703043961284828989893323056962031648035619346549434378784805684369942986224359817630313243442260230512751535718185377357722734743635745799341889335326609802971642965906550645294513292283619281252853247308450223080203216910363660385727872473815917259991513326459721009918400787198210482741288991775912316990474605981734623982706403539659161273673610908275546901034071451007928287456243268786231739634720225146182234567064200564900113433159441622849037020919522154955004122971514638236673310049793417835354745355290348752854380390962878022362779244644823100016055408956192602480206784409390774053616260484151857460921416520319886731102507682670655232616444978491670207643555566253359280321019954022706109105175797442274174906419750212566489425384948672090124944213563587346099257810601779630656543697373322143839919834805350486208768235782246571654819723676353197797544631235005571830895391018251166625575429895374781479820128308620972451585083115064854614868411296417646871891943038478129851063549126968120662737964856762611907001137796606874435379679305498948440229896564842088113077607032788356012537437338891101569951841648882944784456065312233302529866048934841824440686545158184906249477274790779427814889176866039037518217948474458090268731272541269609900023724068941299429568418175848869040979791816276592724936051689483802676096117153064848724478089567892129324167035329861801561782594706829698910166894415495507633973116156637271886146229665803561885227297206531318139146539700315178113982666189525149342286046165954595995785755113613369125738190619075824380031920579232773940437086427498667460952870641549223221774066983424102727457768349377939032916819820722153725653585086786902397767454784139877714892174827862159019947475243586234933362815632983235389033490112080607821371634543588719570396719848379743884797498182074108066659005507456305681950283211065421391042251591115206817143141165473426939286342872560208412492584365229242472076607304643233663601668337823535393532087590724795114785168618707301184263729977099787716350276500311020928939740898255710008206799745042512405404412955625904379461817301955999524462968861965218526560437031179262701938646194126712563849708405299124715499733534433564831015891957387381028125253930569420294886956341378600309931627518899682745013436905759363604253913158537893500139791853323845187396792939513642183431495175980240684764533296430182473414624582699172475661635173090813020740079070652895705952354467327270305212410799997182636974927172942685047580526843107518960001692644155268660175450429094945494187059404186716633491848643792461448976900270057261624868965396943004280755794986860141471821767186125838813354126454155424453303270520745474191422416431994571646469688536951816247801915501328563861540904984060258323131887178018048952140301999694722209468652648061755510850414946450879139339467692553417156594154866227991858701930127052396839743755009714756423238964320986505779181535376500899974922653939804670642031540235080685961040270096311889004940921564650690047640012178521430993531672325453340232428479529723321038134405410977783637839610528777934951373460790348365293027642729710868864343463977354018180357060022208584322324040051561414970322750071895171177772161159210003219884276054146744268067521781506589816610782754420152742719172552071085445622091774305470719165029563978045933388185743041154477068477718317199558853469130070042305651767853324281272700660121818647377479543867675430622699568314342310293747519655346139809135346746)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2228535090779325331316591236100,1225140153967443614695355687809714838311961,372367009952535204732900379,4090296559280673508740310438940,309521760131528175302448158,308304569071606643158717472,680641838234351290371258073467804696744993,1238086333625308026694462641196,2535609513438380704520614155309,730416145005474574574114663943723623212258854901978161,308309291618191715114619956,36602663981590121452599,1306833179064121069555352740368888683041850,30911541116865416832086569659438139,23041778062448813961316353404703804,309522645611292308568740925,696981374102545613409348063619647491839039,2436525943521749829174854390848,19554590263066253201888247389885510,2386996251363792715008245797959,308312981777786339131888712,291385954105731089848112203,2535609513438380717723344639052,85080734143383198392956350007671034964,10304702135967960400221123665073238,151133585647605209121985623,83086161844296297776240185505529599064,30830500685095895032000235791357017,309522645521213707139388506,3763488853161210035821708481627,28558900518836120726630940724335710,3367314186239072009213235205215,309521759915375181712626785,301050571432061099081241698,3723878398533872686337485444204,914749455099658364286264472475621459629165,3109815400085126236027799639154,3050387024349236269293706843256,285341177433676756256199801,2535592586705838537842411213955,2198841455831238706829390713989,23204007592449162097017086804530310,128627310138254399668458335252754284172585120601223,4120007120223468589942800848008,233349692191672781339006091,1257864358263297914518566245519,297423793991242610278896784,20365847024664450276893813787333779,2822606057120726298712267986068,914746799889189085788320324952079732970645,3892286588954501474704605451414,4040839403409636916887861597336,3921997159638240410497545671833,3971514761209655621493510640794,4011128842466787790290282615963,3852672517438259115103194715292,3892286598695391283899966690461,4050742913983030149891693352094,3931900670211633643501377426591,10225313145530185088350671089631660221757669095337778943136,61388644613059327805219347211500925995791365117090,31885611839484597423848291916747939,33183686025096262285889276093863077,18243686595566799798841288312948624033281414311,914749459643373729428114477731924622382249,8337278631144080628224158321598397676839615586908135101610,75530207811355952999785152493060537860115417718559742342927535,149088332429243204588492250869879925261754891375794,28558900526089675608294316799988916,3367337155829698736953710187702,33102090922442304257551995165152439,29856974723799011426682504463520954,631625222361400860412625312357990850499771,271840755917627272618200858013544420542,271840755442217187708635586353485255879,5709682301696517112872505862614483629014389961,10385851610443909113157687534589130,3723877189608089100496201880779,664292329748109851069134687919590429299916,664292329748109851069134687923989281117393,2416724952245188803124070225106,1822468994720084232015351911636,111663265045577650314176588846922339542,4040782583748739252703300097240,10385792160306032874743317551551706,3367314185206000234111855006939,28558900518836120564490359022720221,270826392851934456319055070,307607415238856311677320831851106488802559155741318902447072289667455239001324,513810151120622790387406061,27156904261108635735279,18243686595565582448212272960703207926042662129,1017734208349350511941552503373588402169571861363627253,61871234369296347493409324442591555992468920134531827483481336,2047364698541441400664340361511087087981817,21371640565078317372077696617469935065427834915904840647015676094112697279323081741572,309522645611279106643563781,5068746443904024305452243389311394684105402917953753566513707304031514,25475914764209097524507889281864987,93547479519628995833478869473522369175226640471326,156867484299476013837019420812998087967,7493731031867593726221853705652942959599097120,3763492480381300654490329716002,10385831759876343176705040727315766,28558900509164714169729298610033976,165508034338052760244997070594711491898,10142324030199653918863712181589314,10142324021737173181561307958646083,44999464020914630542796739219271868972427988587472515224048977,9456430728260001748857281529240279076936914260,6277865080990943021166924793622490946853855578160171849046,4119731183408978697476921465425299501209169945708818797926,90989450219105611668418170603328744805164268131688,2535609513438434760912161183081,4119722199558414024416683267374632794217448120691477124458,93547479508735971515526111304316860267813370336619,2535534551182010448262097048941,1393966071681323180664251965608642059965810,233350577779523290894964083,90624074787994814455689503248164587532471642133880,3763488853161210035821440046481,11419370059213399812906948604405713355138143638,2535609509748077047486421439946,11419370061207566473701665886948176192347051474,3451292826878363662618940255846994287891627909417170811519648347723221,10169989238404447565851497148621577534137210329,90623271874010179231394401588936138572236996777437,11419370053230332051832299592509175001618060768,28272990837787554928110711777870531492516310591841082237864452518195271166,299836626962876400929510911]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 855723423934512868649568018188107210572970067617286028952333712680678327188192162264488541444228762632510517748622543069742375664758282753032749318678835057677237536316168834732565580495010679210566753801037296595722608556098148517277842021795951103506811931363454096786723519074813098876886458525821441637795725564938158391450132601684308349523754618853907014905422323842094974960245139435133546928112102751362233246380436531791807486859653717879277123230131035291746473503629690238994820279059214350319381940278039235042027614818927426535207874242357643471914791476181723602545749128856462440492537431139968711639508275503295308541912428328502184955162360215298240632127500671985099811735229667063639943234829494110776304377327089838077510817516661530561976960025557824347673568459562871278806426772333821546014536729723148379552450396844393209209123970348936782821378690685746752536785099524647506598391752039031280898104402353439124216604572976166225489959086201062880245787783620338674118562134323668881834497285151638608963108540314327781437209160929918785146443627602270952838234549226707844831895421315108842410956422285645835467331906214307152526184265978287688195512883118501964125639977439227071982771564886734509056803021899686934593693833731561889797106625692105372077512829715297364213546820413061932654485412017660840317485189113512078536832774020975583134920286486634941959649122740190991005957543498697418802526611100688850627839888608596655887886989041663910533005310695028073836419081842200085028240048681880059774680913362209600446259265220074589170377376116829074225200985385592654717588594800248400256272952574405273084582937226290326810144371159059091598438309923546656677819111545470582262545064472387040505239529713673854175671627789657792035842805223953818012473692216012808961525393103614171664691128991992587046795954133457840645743355980679711284635898636641886195273807709760455428510594426690464816071577121378948160800122070643033140214824165473562184030005495819222002795287559394764893200043322515890477504902791112677293026733601533534751340475394532477116005189083935157677041482812303528464220898074296065218193139499215752124818708645409042216997561689779200867298199792677224367981505687693630677053917921987082172716238288880577336229100342819485150809705384656385758256686674353508215890317221137171233523889978133558886118460979648292365441229684076476032567531011913431534961515790375134897723231281100453050838984293074608026691813380685109037073209725240360905202266895103894347758091973080553568113241749067421314088555997998546328712265371423130925677989303483370931898528546906906788737212373352482264851061800784771468490570781345285398162484306302708459871964355268990366388323704001765535435323009330695727291639631187579688496260107964975604931916031801067147467515394519755486079916111801835111499422458351308892081787462928452186964645435836977669811146463270877840008144232886625007636668218743129051871778008916009258953524894364383754837230425652234788562947199456283274799788487175647130499279797355141083914673656964622687101337932115046439355146629029191096727757398319495121469587114478624076583854486796718429426280722954002871313021541694781266128527468052665302728472883539620867491850075012739177392213836395409512828708400639215280547642477552842913095236442620274730663078219688213527866262390159916895960686578658396985214404050028277225220254069198052934056)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [37635645818847963878925,46773628212513748399704158986458145880950144898642,745385575838063110063635502578074215646398613531399929,170161873875532513116779093466077173498,3763492480381408787072150279931,10225313145530185322490860937498523927315396635496590546703,7552640922260075153513903722148384711084315606408388351773,4119731183410049236707577899337038049552083085648248117037,261206932189061450054485971530370946862,299838398426777032959727408,1034570063735885040519894489866705799747384,1393966071680818090246858010155910054549421,1393966070950968268045935008829224999196591,6277865077702385697081249851303547217957083418703783270337,914749458669778451954463431784942933710786,29856974723800339790466972788234180,25561261494821294781079159620871798665919998812712496751412625354660552470481386739668,4119731184140978553899396773884080788617564937750646560729,18553619825763923132956177985899067248008806405006040819824982900131174391,233350577779523290894964728,68302419521928249811921694091566620708886461621737137882994681,742390228232353424532858269283519628826689361526659066,46384804196882117032593678879440305296194567477513093445258940223874439167]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 47154094288470639735870985090890566226308571300978238118688236948071380978325650495901736860481158357658176342844445950058260488368242048519414116768214632563659220072286283460846477520952797731169759867730642113967186347504411930611468219542352055714126890795674173579445766574767539379984281221011217479793815417138409110596889829757052394252460881459962880083178409200322952966514995173932841705099557440156988597321355835483953774666466642347712807737935440003429983861437702642582913280861287426783799052185074551674899301152602035776766909333148341534205124807546180296951177077475387463060319243077671916519713677062953242900792001900103234523481019738407809019825805328165547501010674600799652224036464724920946429057633897257979028148834294214346178600554261940519486989170931503414071903599075975099984153355844510974628240945047315842037864538824283086064022397434602610882553596106897926157745905337777698819045215745552413779653192291916804319924501425340603301571063106076255894544926678180550913745561350847513634382261478011383033191870075067629479242814704640397901950438000606653906924379909852332020691315049976968340889994921325468612348083777074744753458102132770576481716071065211715515523489193505192271915161383225861634975851274976107688161556271407874730051369086517421734657313573637015884276216805959278293641644605146796788289557321147404309393068510851095212724284774143605790000894240704882240228164776295838504785395697813938471356552591503380554882492211072430288729053601031854873914914449506305031464842511415289445424240964155450491194857797287169512137573695374297002272488492335778044024786244459120145881624304264845117326392873771018730817615236237738097363116818975813280229222703653051020397379723659927025012168198826987956779102868277823688483329444832318128483437978344655703118903540640371143689519233088998931281446738572325447745129144161818367317450873007336982101097781930074003807849980334684878749077982590904358793979895156124077336903131022976978259888259152091493464856195719634789863454697519842898484883077933995128048711011162198674381554901286900659450393770168697573180624974283494962972718095138582467039037771782395519395325106853587172463789314897265753663108664088574452058351629364732485360225333063809470232816563651360269805010882621077866359785220891281229745923829085845745575643828602661073146398270422296652092080380897177263096878317634736559247732199828999302942211421465498253565374563812018882635217350208541025976851673538090325721686847774218993971250507770821717266386343467248366408804562848922801186776581763696635354638125127462199858070633964617608527344399272820239167683484405276220455185693395471912881146281438348590980429562147052370155495195546291377276856678464055930368747750732394298908736397623560947558753046334501978254889407571694407928912175288268247056031155209)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [7493741923561791108538737716542493435429001299,20203191565916973827344874234714207,502931884887518183662229602,70709393678579713102296774985930329185429363935642438273734760,2535573237251068084749593450601,20203191565916973827344874234714373,3050424501049752415786249099594,6277820178908667368545560513889933740869464797977783834982,9456528756168750062205748327537990207703226732,1257898209957026416042617641325,309521760167611957566511470,256315298033210502943512943,1248207171085227671917806529496052273163764770525092208,77833437385832704764598159945171083725236505680270,28272977338058724947532366157432129249368563228915474590910734727014783376,9342595713991433340076454591501343916881284408352088201617,86984864241231839918615590524228100250336842037858478674090390,62072101690686909442028657183725668787603632664284623865584040,9220415127086767925684013318102978579678056257451813181866,1897351103043860587505016550402388147388135845835370664556924572205840492420438472,3451291178962246697696822040696719697140075925610173423782990510823930,15543241087266723386197513399239272960410570556769977280604056753235912755165435009535]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 17363147970325192491994749659382692546159229998808142642430319940388166263978092248718748449539302599425920089298278671156357307806293468919871799429616081863148448737937746820796558943153750607687442636935668981535878361622908400731807542179239792945760418549369136775279139681624255766512413535566258890404416117652411267897469243934877538701053903406719018326855693820727371783147161465360322433770937286362839785453698434303684723861225983955197607610686135597091398048566574801326753039981922412909321673971731804203763171515680975394745954384557618402013014692733567817516035324538535645936692928090992732807522977123137735261566605951504620117541617515509388684734155768387550732899426108007042911550852235444744537325817382692316396385417819024524713864054878917416231496216109108768960180101291928385520271023318213565806342672161872436515809172374410450913450581846797212372751707713466597596794364020572284066922513921220897048388753141430372374686803106539761739497182427021206026427492953838921105037090419777284188323647455558937932239247124249695913335114099881124708155711390044209187081453000016777339784009459758369713334672501041723157803009150906041204100024691662138652765751064615111974681883747523194023710509790664055325403769942050922806334229497362045809919015308535296799704110873742128425173157463239127290220665477773212095208489252046444279443272226033213774654182623814809014008449893476057374828210835130785834889327152302536816203757759969321840899863334700699423485768591904594837192903425512109152256614116411282720334529740743191106133482915342169238404731175281070464503260104577055149313698212837146417905694105378972007642403750186591245018233336623588331841097620411703223529138688386006320744323433580230189693143200604301716265988898415104918181265933262688131994985286523666619270419228192780143231506397419678971241847737735477236781326635492301667499564481598702545544025379402639773689737639085970835607138871858306475111112598495773260821482470916139138355827751964024662516156968974807662853009357245660858068138983533777762525092583127934698700776979144653809417316424154706403399874367921679302185599511636864828253676053202977338916865768540237665619828881315188887803417516515405206758327061038973278092301908506397945662049165427809309471119464764543666457949065260869196386758494962031585621975516626625315375410765247644009080910430016885714648067829904030752624547238034731415985576206061103765696007380106276796427702660904408197431678203292167282198559165198108578847921851706060788104518782777201321321728214353653325844182617581312460305893305509069428240548785819615882965895528740729068527468577104542976154368094178251239917081661613580994609521269150433152632345864723853557880347123406566568337378291218091977433400195432928128277772799440391865964158414451940972733931113996094700)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [307100217558025772926376488,766334007638663736594789026865771929097439111317560000,459410260377588336681720514,4119731183410093930754780304719981262356803111045466102470,152369039439114706044654116160754972966050112674503,28485069849815329577672,272037974948632716422617801,19148862829525880595339284495735498,454574852247034997724977867,170161873984536521077053061236541102796,309513494891216874286914253,2812717047605735539791866272462,1257893374253856096694876150479,1267801728500530172937626360528,10385831759876785952599403114961617,124235132778921410630245824107710448027714759891666,10142324030199653918879105344379606,85080734004689179900673186410368113377,37488107697127642930104,10884026937243897532069148304969246812118621133,51428098936341892091532324715256647504191564462433028000717809,421297581200373744038349902004602140251891064464349538345112837107,2069085621009909281962577903452367049595895,11419337375489121604357790585912512240396540923,303476687338749369458039804,559534628771789458204879042947271477763958151666802423460583480319]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 5590552317152147917008634546290176631061872719576349829795251955023985685890626219427148554928008113661554110754964427052820618014343793499566686947853864366623591589807115959136294081327584072483875430479237477200876646405530613891881891245263788794695370463254869904825118242779607071359894902238093825798658802169845141758938078939809527379168684004028352944612666046673410408360241710463150681810360288891365796572736071047915573092883605338493701144587995959046803891184168754637533832712136884805809938289697844168859365116322283208097727374959139263809728661941667624258300561205640039609980590105789305504305307857800435628899587635996648574365466021042824336355811704851528980493690185229879415670622635784165466918989971920708817305406459015450751425514743654196816165520300141697729762212819757687491060574866565451032391851292487027312163962424042870164884108759930624045193213817149621482942307230236383962455623465492141379020663307272293400233948855567150466593091146957874621859219439498113922433584551762723461389586942099682432541377769701480363399698081680988038616256731387500706358896209278260603726386981048573628006087641218651758980561639429828840827274319890195931811129172306872372969063793303022417541685257992191199106247828700746738523191546317818688489901065940098998553907477468236006107077458117873003235745031890406606967489676645062565455911187434720702254950535112369578856696977445651727073658997794089291321681555127134052323814048473457861449606294530645663116656681489220736864838571601132747887952616652895465327683289052969381281161518507022404016685931744074638692771308691511852000843102740430748033004425938906702609527914848158125199287121411265533885363275716600517494225866902647790379016461257054214033903473160961728785893341477832356412570821764780023678818804486277899156284189920681763618158683188026297914380853751532913887349068920013781833386504574817535100714067150659783514444270384421147455123582172755141486424240774478638755460702515136781469952665447934071387037455721629794966922190539297192315192906181130697096913595275172563155826023483341960833686508372422046618341775873182056608087085748381043773081587239963401537691969973533913979837578425026406566155321600067028004457299980082683002432127997513932720924949163587656497522665602864397605162285425556357301272225603860621358217705628432231961938406244389074290820764782205473215718357962156459100774840942805045545623315405067826003637493845523454453168004494233619668109423677885069721576742524344027774404035782704176471816848221574595425778149081834082754821542419584997652800778265782088628694428237288800291738089432819685710360962976514849630248172124969667691691897821654821295267307432598625814893022949091940011731213609498491130855933869898716875143688643497669463986990954132487819394353820342482928457942256419193046544954059859300460658916243011539580863636801817238063791139231792586723538570833176456734460229)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [31288488529444641348840,36602375751213432479006,299846662856510779992317220,3723878398533872721526152502566,309521760131525973862292776,309522645683363088960822571,11419032459223868433408470007149698982490676524,2139403409131369572242070609197,297423793991242609478180142,20446986576275353113463674966908211,308304569089632041884654902,279289906697023172663287096,1393966071032157365060455962405020397477183,1257893368645937763517066943811,696981373615817339209939120385329359101256,309521760077513567076326730,85080734143383199721572292067951680843,11419032459223868433408470007149698982490676557,277154422952923298767151708064971562320,10385831774383895787981550281203026,3050435389646270299072333749587,286549217377131292467141978,19148337890964675408824519141629275,276868808088453382615080284,291386101679556090804837725,291379607488893422549605726,291377246269623190708034911,233348806801969623220886880,233348806928120990322138465,286543313752435586931891554,291386101247210526577270115,291386101787642481861729636,286550103253192394753187173,305886717540441754759863654,305886717540441754759863655,203120938458705876172938601,276868808088519353312746858,15659892182481050528006799277038955,166172810664572085596493051637617925486,170156843362574577681022257516464315759,170160738060650326441935155256257420657,111663751843220015171663143612746702194,2327604149305485279923935649140,19148862829525142455316354115575157,13630769658883990516867259380669814,1393954104085566570269861379694510082366839,2535592584786602442682270522745,3119760032732722245079463239034,479968344648700631291534715,2270475617633979093232008626146389154602366,111665294049197341892448867941690383743,13630829150130953333196330930281856,1851247739477774659249869348140098597297538,111664320344970261942849468713617595779,297424236713100378507419013,17201394951829047711821837936893318,309513494891214673652784519,111664239245047244425017193807754829193,20608839765242528379161734102130058,25477222159468886240024104537136524,2426653862804904212194223463824,4576211425201855891,634610325006434926574393619421846572003097033991003549,170161387127454904431178875342951816611,2535609513290716693142194068901,11240936858418666293953748052032969633069505959,37783454024602115382700,143572851384055723412567124454508993967,170161387127416214230014561741316562362,270824178864266266725850556,2317687324165944296694850264509,2387027691404276312182170590657,276876482852898336198139330,10385831787681637027841506108284355,7493731032532856681983790146978093553681341894,1677052415985262302977571446354676043488711,19473371479665468778606130571255244,2535573241235979155621607873998,309521759789248006552526288,7870416797987819178001300456381905,170161386622325797869040726342818667990,691536855745082318962511251065841807662551,170161387176930189171688992230809017818,309521760077478384851754460,33945864616756353703391,36454819997761696734690,305892030851352330064141795,36750364191111018454501,36454369571818324631015,272040927094223846230597096,282920816586794547373415914,309521760077504773130821099,1882540577093700425809647745689575464151666140935293634011315911520349148462849535]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 397802880518025973753703142677785091834871169453320260416247426417930990034443164952720933621630713986638252893937808531956436056515676390154847810878165155425214279830446871744781984242519747763241852583228972794894859356566100202104058452886896743303262946712675001966130894200586837885949188594798085673788872455121533652691568645004724253164399575969318252914270563717237271965912689038484179315380601185335211893368502258450736318723851740483106696917270881304329429182982016133956188989966218208680956263045118400571521943765322728194804699185549366142334180480160301123900820785759541031033865735621312826051860677681263390745641799075412882859076846705962279014245058774014717785646249678050911134654661369061951522993251820085713067934618786432883252969530937347790494960250144822465717251362908496966768381893274552416698323310560432433024947200406142144506395096923669811917378353020073067517701713175129656055632601543509297308858260134706272709556718168880502849725061375777571002149727845739925700473519766494832805677719290971344890101575890791533563157617964419337038793550905950196645175530808973251770935231292008984421394591151669362735046255669020736489230024792372641148916545588495704510414869433869811759178902560695741049938732890550612914089625313899140526123027042411375601894531441761809291127762548999317370570377355854736752558093899591699618196478818151972276610248800361982286882341599931061911214039153775604743409604078226702963480328210309717724057070370846763810966751750108787521432145759718451101992116141130293917209340911123375572342870744782566686095172799094751223943081369173165415036318348111892106191875682139338851294208720501345110717712507723794064346854782107556306521243134195899210053608695461514138221193617556226048355487211806289744990335957160455190265775292760597453712738435200658196909462545427452231594373796312558744522911165496477566003024457858809077052983209915111625847801032875813820871510592680102814369471205300536915188891267276040217491953792169347126115103144888391657998200751658162997593961586547889807671449534113984090441970283767057789572448427883454883776582370760056429184375664051721343457701235342299844632166744240771261661750746581514946142048000092817971192442225581803874137788775632554620452842409809038964720821325153370648448736655143252093576845257062550199577527346091601029891127034136876210255423630982729513187310237028359153604349884576573941506293386927190978984176518493232383312603926865529856439134966541928982189653011614589882512967736468573820251516651827610223488132431417737227057619228826518536602680657394286007629442863730552228481850314490578150835528727137739930940125470168780998068724951527169987415204904426475547980284298509242991566366537336096540182294395649035194894012375799843297720833555551600886186513386314221594387719013764311945969560417602267164866061469388907054129726571754223457213479796685052526096244090312984203920070736159613295580383890796440420227090284078985169872960929545204286460358385616943941232617998413330946579986249357343656967486191904086813385679994758635744282260663241831259666133912803727842292707803040478468773300702851863975977109687022792478264949074407627136888393846279350265626552652142110703095434894488637148988)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [34536232493505190305323,291386101481397707200536115,301058098604442265301818933,696981374102783342633197795423546388782652,301056475002632243613277761,20771653702079831099933015883914821,291386101679666075253612106,169496124023136533399024130918479830607,10527149665894360944619353851074914579057614418,20771653708128592628968841909902933,20771653687574787299893721257221720,297423793991242603572076122,421300193038815668942026451567748559185487838695081331793706884701,257525994920620128942169695,914762087633971090494766516111665257160288,27009258270715322572386,142243623358560248810873894585479994979,30586745259802043801457001245646437,696981371668339543485387276937086462893671,85080734083962072817891212690069266028,25477222159469183135339136939204238,766338759660052608384344362825454611358217175391542960,3763492480381408793662777597618,170160738030934930681395451445648826043,20771653702080126247838195236740796,20771653705711035777321604325056189,766338759660117942598793183010439579282844074888142587,128285836937162643415034591048916803369,51428246223549514832597731265304248315115198953840701275905867,3451291182176882972848203093028853004077341585321711587954898712665942,1393962083348021420029946587529083218042727,51428246223549515546243357683852660065849883575195944841650119,21156353387663942398199207161928444932621740749964012984724945317796642620182204047826809797706130877960883231865702165258239]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 289866289101422537519839236520708986703891709282084470279778132645836395804325908884251423689570520550941460169966902888810411133850947190554548773427966535218884566393346006097910791706060709960122085464454533385142240459118169509357680222112683342275799802361836387534881512936938864330631939517376409701361829594110230866736561425406136655585746794160350847412247689329608342125869285650385357401781272334870374018818102162792849046519044727346758213214605389507901605019002722283414629590090248607928440352350612540708243689677862081657661512699854220412244868243968884818355555893023565043237518986527183042908674689451253522846147241034426372060840483501866954311871298574682486418383938268348230372179320247870926773684062380034123974824514378459881237990716393511412219744170246944297369135534943833688308620610598509081549290704047512005488369548667041501628339465113454872874571378520442264978834816308507866920981411607750442139840591580712935229942197368639199393580923064621295904238490642304840925835614932074069041519082428480944071179894380942688177615818906033821390518633663279913724590132078928402434425009017236495853654908265047627887620689771514089642175342778451188460087951603755128410555683633584751395740647260113488112211770722202809106287568649529524004567550280373146574099544864804802467153450805374093198551133547902153235921747901656972921372880042179492334725111524802009757267684142965776725948481557151518228647204911854602846689786143829604938286191054981253151065708226100521900670449370009038651682198652478674894174762394882948134880306137307925127218666156980712722823430667425693086708535617851255433164900094106220385471968624368058277986234181789684227965613651807140041437059819102642753007181893255576386094784945917218067539889769356551404749323761128875255825414347739448053922526786390264658307574379378655208171703472998861961522380603523223754275100815839785322849857204094897475546641810104988507848974344926636585389687752944664249158759628708882139164489763949535153000596154839575794402564751403238114945030521677896431528516343260955489535255265541066085381614680372592461411437354679402241684016856925266792694173190276128179396946376075463394900912384449681669918859607024231342808591297647313962092051795220396802727287564588318778514904148165928098273552081670361613573276222688296139653052473976527823287807729479133225631445725985820070825685401187188945214819954193502221162814106424326460651869709363505991173198920755760923783895882049334427722187732235614644757403017777156027323614059365077462139445770728493534014785883825796094915794847621647593676990354438341265601474107152356930392122437582902269574520999001807542709498734669100228325678533371545376026406250944612861074077198660111993330749243676533258302718366406840356015900120234556867232580365467591602937108131646909719368592310130111987892697588121391844814856273500623866633309776684550196556622221766190469954206641024062294944185399620785909887083116863039816694643763111088275002574767736)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [93547211611204231204745256263349931388597643256004,20771544757311301860260134815801543,233348806801897055453454538,233348806928121008575750347,272039155990646373058093263,170159439540713198145153936448849977555,286547593396996915873456341,372367600248352166950609112,93544713905961930206541618300790030165079428964575,766329623133751743886034366279160375532432418734874850,2228535091959916952034807554276,18580826614861024081637441694605541,36454063294047040315627,233350872963457267803627758,233350873107572455879483631,272041222350241805456646384,288959099356295622716301554,6277841128439939657406503417472516952651030890743443235063,766318296317640132251502040334898018189478109740540154,766318296317640132251502040330061429305159071208153339,7700023915606543264524586966443565607771190157629195198716,766318296317640132251502040376000610450514980920795389,766318296317640132251502040368747055532827204798750978,628634167647029000315634435801133724188970521175596952504409268485,51426750328292212436208064225750096486536032987314417463894280,421287938689369804277416462138009728934152926258323092361528123657,28272154982345256440959759628980844142349439190683820497233133875384426763,51426750328292212436208064225750096440595966236104585135300876,170159439540713198292727889042284486933,421296978745726719205631134315336141522325048191362324452177355042,8544864905867850742107033994727955274855999162534563524952677205114214317306670029765432522383671,20771663601969235529166646819430717,421287938689369804277416462137344790576159507260662435045815787838,421287938689369804277416462137345115173972761306089290672714457420,421287938689369804277416462137345115094763941457364834556289392978,20771386245370815544668999317201235,51427510458054199590210716439226187853775504351933137004274008,233350577689354519849476446,1393948789769761563179843344522284031549797,1393950783612002820097995264681780341645672,3179419211127480887051071036069031514444738331801146616737255583495494406521790826,6277775265867047539603570009705417993039822161610875511222,6277679483434107963404304715047471627245125467679115616723,585845425363903344320510105885102390225905223486247021044773822938,28272869486753524468253654410728675551136614552886502862163421776244023807]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 256292417903032536143788080277571097013713074629904651783094961555035140180777718909925245786858089900037306687379186261349886787199905373759685884959812088788918141662507441198965909855046037584964433286872751115245738175803757236939960626903474735559001435069087490628833464105404629211336873045516881090340503970471115595982467239395340452312313717826152111489471354334698508977925990203147273274531243781893864989293644404849981306119807783230467040188454396586889963422924501605196671445681544828830967340671705222076512743852663652421779568233766939638115692153813062196290936134490583886741176220381303654663052660087332642866260803726689033205101936930194893820244641759402791275274290060454011313435870195435829226933793833532435037614431731282319072963649587309327853413376680070608730837257248435266391426210345151350960918714724554868709127795638938913270626995028374924936099340164660716806106780368050631492652589511401021387753130124783189427923847730173998437872164090084142049219567734218670868827447892522949028736478229877794926502182614868751010795872207740550173384489440111803691102276120245651777273352589147732895594962051067981309757341613028896219131931696719358123139667493859716863881516667521481393165720809292057371671242449210337177700893266969360349615203565370336077559954001228777964977826151871810200827729362489591778436541740876282852241397583964114789603999112054870394316983324700485193888741150689817424203646516513718633483629415754084239419070246700716602709141943136452827371538006682215946261058826733741481835437616929547870000737558771521164101826374298279655744796761950229685870721402459479869720092729139636530934020299362621214564112961200095323190754377982475367772272923508569274952362785383612554402154025172941336496913331307944735016215707492173133959688197562003528893068181799319310473105113732605773875033382606980763826506475236827655124130254023657000218922461225004195503100177024668510613239917787913870999604159595678402393136585983532277380817178312972840814079143254708577205499783871234280619586143003494700654914553889770881397980162057521885594177043758928429091863693923898186574393388823006760804298035206281408966584359131137662659915142148492141148361456208357114126023446636753313080216677319233743243653892208732488477084443841807131452921198981289907211144406956113038737445673506015750774452853833962276449244340858308303914365666485456304410440137801335690049751994401218760574257278571523682152748328048733967158719807746699574874139617678770443367745117565433529421550829017540714133790092981079167890260506302160918041068240290939887230497247786536096586846268336917676685719796721979336146265558830507459423552635593862115568677346658866374480201436020442327706642148311408470900666628914729948260503833157048911720716488776855638863343438324985074366266231632009960413852473925662093838292140582125733969310260137432087069094869035673282268990496248566746638520949582708943193267118991464379148502016653970464461120397359599178219767757272006714153524035333955395659839053493659504964686029009524193606972169861675522688948321126685988764588220222450650967499776749238445)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1393924860745101127125057319649943649264362]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 235 s9 8704 (Replay.Compact.unpack 235 8704 692400060978268983903367586128190689750927673741050008970954861932196159823850169472980583098563233535040483776938429476805033271660112672415526148788455008675727704792093932285119326559516591334814446679002456647903086131770199698033613334838856124770581252646610074263910229092409848081426178418133959243941114939142115171946921047106359480162540243140212815281701677042436143252316172875698116539149796319567433050537988194501788556311270522357363317092847965440064511143351147438424133845264932577294975619821854925300771102038189132402240605548190550273132188775904644244868936406191582886642894021292150289388356387154220204835684962314642861412155202325425843710931275107109245877166117935274118655681141756786393967507612468613726064438852952099889303767746564103082283912581474309278133403424628163643412176126722544488187915546995326930046952889891911545586140411187243528047974213065557065138319847673831616419385666216911101417686030989534845837112740456637081128415240314536393344884998941635568211975621301246442192321964089650741416268695678490928138267840387843851970978376984793510232025608739825926362119223763553817777599532919375341928308766844134126713208763367097015685103565346107842814506811189044975173508857794719733277212084551062978010505073288316281)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195437020166249562711483267166668442724912308868290734601535488 := by
  have h := step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))) 8938
  rw [show get s10 8938 = 115792089237316195437020166249562711483267166668442724912308868290734601535488 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have bit4 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195437020166249562711483267166668442724912308868290734601535488 : Nat).testBit i → i=40 ∨ i=44 ∨ i=53 ∨ i=156 ∨ i=168 ∨ i=183 ∨ i=186 ∨ i=189 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195437020166249562711483267166668442724912308868290734601535488 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195437020166249562711483267166668442724912308868290734601535488 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195437020166249562711483267166668442724912308868290734601535488 : Nat).testBit i.val → i.val=40 ∨ i.val=44 ∨ i.val=53 ∨ i.val=156 ∨ i.val=168 ∨ i.val=183 ∨ i.val=186 ∨ i.val=189 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
