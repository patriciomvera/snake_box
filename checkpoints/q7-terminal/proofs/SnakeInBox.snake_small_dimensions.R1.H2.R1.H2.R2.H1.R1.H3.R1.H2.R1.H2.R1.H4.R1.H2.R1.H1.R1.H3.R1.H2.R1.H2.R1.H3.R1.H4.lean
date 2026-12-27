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
def trieLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 10939850883) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 1089541))))) (.fork (.fork (.fork (leaf 20342374440963) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (leaf 108311090339971) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 22541666164741)))))) (.fork (.fork (.fork (.fork (leaf 22541666230281) (.fork (leaf 40134926082057) (leaf 84122371432581))) (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 7379454313395251101828)))) (.fork (.fork (leaf 7379454317793297612932) (.fork (leaf 41233498071043) (leaf 41234571812867))) (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827))))) (.fork (.fork (.fork (leaf 86321394720901) (.fork (leaf 112710479126669) (leaf 112710479093893))) (.fork (leaf 1171471) (.fork (leaf 25840603766799) (leaf 7600770206283894702214)))) (.fork (.fork (leaf 7600842263877932630150) (.fork (leaf 7600842271574514024582) (leaf 82209907429036952849072136))) (.fork (leaf 7674566190327676371080) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)))))))
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7674638256168252833928) (.fork (leaf 12645793161219) (leaf 14844816416771))) (.fork (leaf 82814444134824463330082835) (.fork (leaf 83023128322179) (leaf 85222285795459)))) (.fork (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 29138736029715))) (.fork (leaf 46730922074131) (.fork (leaf 46732801122323) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 29138736029701) (.fork (leaf 46732801155093) (leaf 46732801122309))) (.fork (leaf 83418980732527781374738436) (.fork (leaf 86321931657363) (leaf 117108257235091)))) (.fork (.fork (leaf 117108525670547) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 117108525670533))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140563) (leaf 47830836387863))) (.fork (leaf 87421443301523) (.fork (leaf 100615582834835) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (.fork (leaf 118209782161559) (leaf 100615985488019))) (.fork (leaf 118209782210711) (.fork (leaf 7895918115861830975622) (leaf 1253401))))) (.fork (.fork (.fork (leaf 48932092846101) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107194376))) (.fork (leaf 119307280507029) (.fork (leaf 119309428007049) (leaf 6789122479188201341064)))) (.fork (.fork (leaf 7969714099905612644488) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 32437673615379))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 50031738740763) (.fork (leaf 85232590957988797898440714) (leaf 87421711769747))) (.fork (leaf 120407194837147) (.fork (leaf 8043618172539877081226) (leaf 1286173)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 103914386137229) (leaf 121508719730837))) (.fork (leaf 121508719730829) (.fork (leaf 8117288054694580748428) (leaf 1302559))))) (.fork (.fork (.fork (leaf 86441664369572614550798358) (.fork (leaf 86441664369572614550798350) (leaf 122606352326807))) (.fork (leaf 122606218043535) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918)))) (.fork (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 18144022437905))) (.fork (leaf 53328528793625) (.fork (leaf 53328528744465) (leaf 88521357631641)))))) (.fork (.fork (.fork (.fork (leaf 106113677910173) (.fork (leaf 123705863954589) (leaf 106113677910169))) (.fork (leaf 123705863954585) (.fork (leaf 106113677910161) (leaf 123708011454623)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 123705863938201) (leaf 123705863938193))) (.fork (leaf 123708011454621) (.fork (leaf 123705863905425) (leaf 123708011454617))))) (.fork (.fork (.fork (leaf 123708011454609) (.fork (leaf 23641983311875) (leaf 87650737709102135901454371))) (.fork (leaf 91820295217283) (.fork (leaf 94019318472835) (leaf 98417364983939)))) (.fork (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 29139809902627))) (.fork (leaf 55528894275619) (.fork (leaf 29139809902597) (leaf 55528894308389)))))))
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55528088969221) (.fork (leaf 55528894275589) (leaf 6641602578041397330052))) (.fork (leaf 8412526040113757855906) (.fork (leaf 8412526040113757855876) (leaf 1368103)))) (.fork (.fork (leaf 25841275035683) (.fork (leaf 100617059360931) (leaf 127005875298467))) (.fork (leaf 127005875364007) (.fork (leaf 8486285992611741450374) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826477860678565896) (leaf 1400875))) (.fork (leaf 32438747488291) (.fork (leaf 58827831894059) (leaf 90068884478223274941366282)))) (.fork (.fork (leaf 129204361715875) (.fork (leaf 6862972516324592599178) (leaf 8633913991695816810634))) (.fork (leaf 8633913990596238000266) (.fork (leaf 1433647) (leaf 91277957943850287122137102))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 97318524477583) (.fork (leaf 131403519221927) (leaf 8781505959783715651750))) (.fork (leaf 8781442908838841073806) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)))) (.fork (.fork (leaf 1450033) (.fork (leaf 26941189333009) (leaf 62125695688745))) (.fork (leaf 106114751783085) (.fork (leaf 106114751783057) (leaf 132504104607919))))) (.fork (.fork (.fork (leaf 132503030849681) (.fork (leaf 132504104607889) (leaf 8855234388183685070992))) (.fork (leaf 1466419) (.fork (leaf 63225878454323) (leaf 63225475784739)))) (.fork (.fork (leaf 63225475784723) (.fork (leaf 63225878437907) (leaf 133602945163427))) (.fork (.fork (leaf 133602945163411) (leaf 1482805)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)))) (.fork (.fork (leaf 9076653869361651925142) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))) (.fork (leaf 9076653868811560468630) (.fork (leaf 1515577) (leaf 31339638497305))))) (.fork (.fork (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 66524279021593))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 136901614297241)))) (.fork (.fork (leaf 136902151184537) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))) (.fork (leaf 94905178115550791936065562) (.fork (leaf 1548349) (leaf 68723570860085)))))) (.fork (.fork (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472861) (.fork (leaf 1564735) (leaf 34638576082975)))) (.fork (.fork (leaf 69823216705583) (.fork (leaf 69823216705567) (leaf 69823216607263))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 105015642808479) (.fork (leaf 140200551833759) (leaf 106115691421881)))) (.fork (.fork (leaf 106115691421873) (.fork (leaf 106115691323553) (leaf 106115557171377))) (.fork (leaf 106115288670369) (.fork (leaf 9445602264933327044768) (leaf 1613893)))))))
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55531042054213) (.fork (leaf 55531042086981) (leaf 55531042021381))) (.fork (leaf 125908377215173) (.fork (leaf 125908377247941) (leaf 117111747289221)))) (.fork (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))) (.fork (leaf 8412634141899923931268) (.fork (leaf 70) (leaf 198))))) (.fork (.fork (.fork (leaf 807167736395659413314345648134) (.fork (leaf 14430052551) (leaf 15503794375))) (.fork (leaf 15503909063) (.fork (leaf 15503777927) (leaf 69521130762156212991049862)))) (.fork (.fork (leaf 57730333745223) (.fork (leaf 114912455614661) (leaf 119310502125765))) (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 128107132035271))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 128106595147913))) (.fork (leaf 74) (.fork (leaf 202) (leaf 817072465783336024931681452042)))) (.fork (.fork (leaf 14698520779) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155))))) (.fork (.fork (.fork (leaf 70730204155725631133859978) (.fork (leaf 59929625469003) (leaf 114912724082885))) (.fork (leaf 121510062301387) (.fork (leaf 130306155323595) (leaf 130305886871749)))) (.fork (.fork (leaf 112713566560397) (.fork (leaf 130306960629963) (leaf 130305886871693))) (.fork (.fork (leaf 52232104534087) (leaf 1712209)) (.fork (leaf 62128917192781) (leaf 62128917192777))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709085556937) (.fork (leaf 132506252353741) (leaf 123709085556881))) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))) (.fork (.fork (leaf 132506252353681) (.fork (leaf 63227757764691) (leaf 63228026200147))) (.fork (leaf 63227623530515) (.fork (leaf 102157552558725185994768402) (leaf 133605092925651))))) (.fork (.fork (.fork (leaf 133605361361107) (.fork (leaf 133604958691475) (leaf 1744981))) (.fork (leaf 51133264076869) (.fork (leaf 48933972254741) (leaf 51132995510293)))) (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974726248130400518164) (.fork (leaf 119311307530437) (leaf 121510330785989))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9003002018649834406084) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))) (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)))) (.fork (.fork (leaf 1761367) (.fork (leaf 103367511432038939215151126) (leaf 122610110881991))) (.fork (leaf 119311441649815) (.fork (leaf 122609976631495) (leaf 135804653068487))))) (.fork (.fork (.fork (leaf 122609976533143) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (leaf 53332287348821) (.fork (leaf 66526426882133) (leaf 66526963769431)))) (.fork (.fork (leaf 66526426882073) (.fork (leaf 53332287332425) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526963769417))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (leaf 103971162662587912732344344) (.fork (leaf 123709622509781) (leaf 136903762043093)))) (.fork (.fork (leaf 119311441764505) (.fork (leaf 136904298930391) (leaf 123709622509721))) (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136904298930389))))) (.fork (.fork (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 9150593986187843240136))) (.fork (leaf 9150562459341049888920) (.fork (leaf 9150593986187843141784) (leaf 51133398212635))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122610379350219) (.fork (leaf 138003676356811) (leaf 9224371956933029675162))) (.fork (leaf 1810525) (.fork (leaf 68725987057755) (leaf 68725718605909)))) (.fork (.fork (leaf 68725987057749) (.fork (leaf 68725987057741) (leaf 68725987057693))) (.fork (leaf 68725718556749) (.fork (leaf 105180088500219139439820828) (leaf 123709890978005))))) (.fork (.fork (.fork (leaf 139103322218715) (.fork (leaf 123709890977949) (leaf 139103053766869))) (.fork (leaf 121510733455517) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (leaf 123709890928797) (.fork (leaf 123709890863261) (leaf 121510330736797))) (.fork (.fork (leaf 139103053717661) (leaf 1826911)) (.fork (leaf 69825498701911) (leaf 69825498701855))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69825364418591) (.fork (leaf 105784551419033653416149022) (leaf 123710025195735))) (.fork (leaf 140202833862875) (.fork (leaf 123710025195679) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 140202699612319))) (.fork (leaf 140202699579551) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766))))) (.fork (.fork (.fork (leaf 9371950412022486253726) (.fork (leaf 1843297) (leaf 53332690051161))) (.fork (leaf 53332555800609) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))) (.fork (.fork (leaf 123710025179345) (.fork (leaf 9445746397716005191888) (leaf 9445746397716005191840))) (.fork (leaf 9445746397716005126304) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)))))) (.fork (.fork (.fork (.fork (leaf 63228697403427) (.fork (leaf 133606166798563) (leaf 133606435234019))) (.fork (leaf 133606032564387) (.fork (leaf 133606435250403) (leaf 133606166782115)))) (.fork (.fork (leaf 1876069) (.fork (leaf 107598678076773038304280612) (leaf 107598678058756990325784612))) (.fork (leaf 107598678076771388835266596) (.fork (leaf 107598678076773038304034852) (leaf 130307766132933))))) (.fork (.fork (.fork (leaf 128108474179749) (.fork (leaf 130307497435301) (leaf 9003074085041039229124))) (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))) (.fork (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 1892455))) (.fork (leaf 61029942616135) (.fork (leaf 131407277777095) (leaf 135805324288199)))))))
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128108608413863) (.fork (leaf 131407143297191) (leaf 9076870068535266394278))) (.fork (leaf 1908841) (.fork (leaf 57731273498665) (leaf 66528037642343)))) (.fork (.fork (leaf 66527500754985) (.fork (leaf 66528037642341) (leaf 62129454227497))) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66528037642313))))) (.fork (.fork (.fork (leaf 66528037642281) (.fork (leaf 66527500509225) (leaf 132506789404901))) (.fork (leaf 136904835916005) (.fork (leaf 136905372803303) (leaf 136905372803301)))) (.fork (.fork (leaf 132506789388489) (.fork (leaf 136904835899593) (leaf 136905372803273))) (.fork (leaf 9150666052579048063144) (.fork (leaf 9150634525732254580904) (leaf 9150666052579047833768))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9150666052578913616040) (.fork (leaf 1925227) (leaf 61030211084363))) (.fork (leaf 59930565173323) (.fork (leaf 59930564976683) (leaf 61030076604459)))) (.fork (.fork (leaf 131407546245323) (.fork (leaf 138004616011979) (leaf 130307900137643))) (.fork (leaf 138004750229707) (.fork (leaf 131407411765419) (leaf 9224444023324234498218))))) (.fork (.fork (.fork (leaf 1941613) (.fork (leaf 68727060930667) (leaf 68726792478821))) (.fork (leaf 68727060930661) (.fork (leaf 68727060930637) (leaf 68726792429645)))) (.fork (.fork (leaf 110016382146554406048989228) (.fork (leaf 132507057873125) (leaf 139104396091627))) (.fork (.fork (leaf 139104127639781) (leaf 139104396091621)) (.fork (leaf 132507057823949) (leaf 132507057823917))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104396091597) (.fork (leaf 139104127590605) (leaf 139104127590573))) (.fork (leaf 9298240007368016167084) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)))) (.fork (.fork (leaf 9298240007367613317292) (.fork (leaf 1957999) (leaf 69826572574827))) (.fork (leaf 69826572574767) (.fork (leaf 132507192090855) (leaf 140203907735787))))) (.fork (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735727))) (.fork (leaf 140203773485287) (.fork (leaf 131407411994799) (leaf 140203773485231)))) (.fork (.fork (leaf 140203773452463) (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710))) (.fork (leaf 1974385) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991730552880))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132507192074417) (.fork (leaf 132507057856721) (leaf 132507057660081))) (.fork (leaf 132506789224625) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)))) (.fork (.fork (leaf 9445818464107209818288) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))) (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395))))) (.fork (.fork (.fork (leaf 8255348851) (.fork (leaf 7852679251) (leaf 7852679219))) (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896979)))) (.fork (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332403))) (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547))) (.fork (leaf 16443662515) (.fork (leaf 16846348531) (leaf 16577880291)))) (.fork (.fork (leaf 16577880275) (.fork (leaf 16577880243) (leaf 16846315747))) (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747))))) (.fork (.fork (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (leaf 2007157) (.fork (leaf 68727597867123) (leaf 66528306159717)))) (.fork (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415269))) (.fork (leaf 68727329415253) (.fork (leaf 68727329415221) (leaf 64329148571733))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 64329148571701) (.fork (leaf 64329148440629) (leaf 139104933028083))) (.fork (leaf 136905641320677) (.fork (leaf 136905641320661) (leaf 139104664576229)))) (.fork (.fork (leaf 139104664576213) (.fork (leaf 134706483732693) (leaf 2023543))) (.fork (leaf 69827109511283) (.fork (leaf 66528440377447) (leaf 66528440377431))))) (.fork (.fork (.fork (leaf 69826975260775) (.fork (leaf 69826975260759) (leaf 140204444672243))) (.fork (leaf 136905775538407) (.fork (leaf 136905775538391) (leaf 136905775538359)))) (.fork (.fork (leaf 140204310421735) (.fork (leaf 140204310421719) (leaf 140204310421687))) (.fork (.fork (leaf 135805995376823) (leaf 135805995245751)) (.fork (leaf 2039929) (leaf 113643749955258445950943320))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 9445854497302812360920)))) (.fork (.fork (leaf 9445854497302812360888) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560))) (.fork (leaf 9445854497302006923448) (.fork (leaf 9445854496202495295672) (leaf 2056315))))) (.fork (.fork (.fork (leaf 69827377979507) (.fork (leaf 68727732068459) (leaf 68727732068443))) (.fork (leaf 68727732068411) (.fork (leaf 69827243696187) (leaf 140204713140467)))) (.fork (.fork (leaf 139105067229419) (.fork (leaf 139105067229403) (leaf 140204578857195))) (.fork (leaf 140204578857179) (.fork (leaf 2072701) (leaf 114852675792889672658419772)))))) (.fork (.fork (.fork (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 9445872513900345131228) (leaf 2089087)))) (.fork (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578693311) (leaf 9445881521099734106334))))) (.fork (.fork (.fork (leaf 9445881521099734106302) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318))) (.fork (leaf 9445881518900173848766) (.fork (leaf 9408965512754617893054) (leaf 70927023841401)))) (.fork (.fork (leaf 70927023841393) (.fork (leaf 70927023841377) (leaf 70927023808625))) (.fork (leaf 70927023808609) (.fork (leaf 70926889590897) (leaf 70926889590881)))))))
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926889525345) (.fork (leaf 70926621089889) (leaf 3162371))) (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3227907)))) (.fork (.fork (leaf 3252619) (.fork (leaf 3260675) (leaf 3285391))) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479))))) (.fork (.fork (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795))) (.fork (leaf 3547567) (.fork (leaf 3457297) (leaf 3358995)))) (.fork (.fork (leaf 3178773) (.fork (leaf 3195157) (leaf 3375385))) (.fork (leaf 3408153) (.fork (leaf 3490073) (leaf 3277083))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3359007) (.fork (leaf 3408159) (leaf 3359011))) (.fork (leaf 3408169) (.fork (leaf 3457321) (leaf 3506473)))) (.fork (.fork (leaf 3326251) (.fork (leaf 3408175) (leaf 3375413))) (.fork (leaf 3391797) (.fork (leaf 3424565) (leaf 3473717))))) (.fork (.fork (.fork (leaf 3506485) (.fork (leaf 3522869) (leaf 3359035))) (.fork (leaf 3391803) (.fork (leaf 3522875) (leaf 3350935)))) (.fork (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3260743))) (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3260747) (.fork (leaf 3342667) (leaf 3342675))) (.fork (leaf 3391829) (.fork (leaf 3424597) (leaf 3490133)))) (.fork (.fork (leaf 3490135) (.fork (leaf 3178841) (leaf 3277145))) (.fork (leaf 3277149) (.fork (leaf 3211615) (leaf 3408225))))) (.fork (.fork (.fork (leaf 3514795) (.fork (leaf 3391845) (leaf 3424613))) (.fork (leaf 3457381) (.fork (leaf 3178861) (leaf 3195245)))) (.fork (.fork (leaf 3285391) (.fork (leaf 3408241) (leaf 3441009))) (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3391859))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249))) (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785)))) (.fork (.fork (leaf 3506553) (.fork (leaf 3539321) (leaf 3187075))) (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869))))) (.fork (.fork (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3473789))) (.fork (leaf 3506557) (.fork (leaf 3539325) (leaf 3359103)))) (.fork (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 3441023))) (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 11543085063) (leaf 11543830572))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 11678048302) (.fork (leaf 12483354682) (leaf 15301927012))) (.fork (leaf 16644104312) (.fork (leaf 16912539772) (leaf 17046757502)))) (.fork (.fork (leaf 10201686040) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (leaf 12483387450) (.fork (leaf 15033524320) (leaf 15301959780))))) (.fork (.fork (.fork (leaf 16644137080) (.fork (leaf 16912572540) (leaf 17046790270))) (.fork (leaf 94567664025616) (.fork (leaf 94568200896536) (leaf 116558433779736)))) (.fork (.fork (leaf 123155503644696) (.fork (leaf 136349643374616) (leaf 94568603549726))) (.fork (leaf 95669054717996) (.fork (leaf 102266124582956) (leaf 11543371820))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 13892943916) (.fork (leaf 116559775957036) (leaf 123156845821996))) (.fork (leaf 125355869110316) (.fork (leaf 131952938975276) (leaf 136350985551916)))) (.fork (.fork (leaf 138550008840236) (.fork (leaf 139649520484396) (leaf 136351119769646))) (.fork (leaf 131953878499386) (.fork (leaf 123159530176596) (leaf 125358553464916))))) (.fork (.fork (.fork (leaf 131955623329876) (.fork (leaf 125359358771296) (leaf 131956428636256))) (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 131956697071716)))) (.fork (.fork (leaf 136354743648356) (.fork (leaf 138553766936676) (leaf 139653278580836))) (.fork (.fork (leaf 136355548954736) (leaf 138554572243056)) (.fork (leaf 139654083887216) (leaf 139654620758136))))))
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
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 4] (by decide)),⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩,⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)),⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [1, 13, 37] (by decide))⟩⟩,⟨(m.sepC 6 (by decide)),⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩,⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩,⟨(m.upC 9 0 [8, 11, 41] (by decide)),⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩,⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩⟩,⟨(m.upC 9 1 [11, 13, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.sepC 10 (by decide)),⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 0 [9, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨(m.upC 11 1 [10, 9, 43] (by decide)),⟨(m.upC 11 1 [3, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩,⟨(m.upC 12 1 [13, 14, 44] (by decide)),⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩⟩,⟨⟨(m.upC 13 1 [12, 9, 29] (by decide)),⟨(m.upC 13 1 [9, 5, 29] (by decide)),(m.upC 13 1 [9, 29, 45] (by decide))⟩⟩,⟨(m.upC 13 1 [5, 29, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 10, 46] (by decide))⟩⟩,⟨(m.upC 14 1 [10, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [14, 13, 31] (by decide)),⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [13, 11, 31] (by decide)),⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩⟩,⟨(m.upC 15 1 [13, 31, 47] (by decide)),⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [7, 31, 47] (by decide)),⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 24, 0] (by decide))⟩⟩⟩,⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩⟩,⟨(m.upC 17 0 [16, 25, 49] (by decide)),⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 0 [19, 1, 49] (by decide)),⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩,⟨⟨(m.upC 18 0 [19, 16, 22] (by decide)),⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),⟨(m.sepC 22 (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 22 1 [23, 18, 6] (by decide)),⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.sepC 23 (by decide)),⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩⟩,⟨(m.upC 23 1 [22, 21, 31] (by decide)),⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))⟩⟩,⟨(m.sepC 24 (by decide)),⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩⟩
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
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 19, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [25, 19, 59] (by decide)),⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩⟩,⟨(m.upC 27 1 [26, 31, 11] (by decide)),⟨(m.upC 27 1 [26, 31, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)),⟨(m.upC 29 1 [31, 25, 61] (by decide)),(m.upC 29 1 [31, 21, 13] (by decide))⟩⟩,⟨(m.upC 29 1 [31, 13, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩,⟨(m.upC 30 1 [31, 26, 22] (by decide)),⟨(m.upC 30 1 [31, 26, 14] (by decide)),(m.upC 30 1 [31, 26, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)),⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 31 1 [30, 29, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 31 1 [30, 29, 23] (by decide)),⟨(m.upC 31 1 [30, 23, 15] (by decide)),(m.upC 31 1 [29, 27, 23] (by decide))⟩⟩,⟨(m.upC 31 1 [27, 23, 15] (by decide)),⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩,⟨(m.upC 34 1 [42, 50] (by decide)),⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩,⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)),⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩,⟨(m.upC 41 0 [43, 45, 33] (by decide)),⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 43, 33] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.sepC 42 (by decide)),⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [46, 34, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨(m.upC 43 0 [42, 41, 47] (by decide)),⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 43 0 [47, 35, 11] (by decide)),⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩,⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [46, 36, 60] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨(m.upC 45 1 [44, 41, 13] (by decide)),⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)),⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩⟩⟩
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
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨⟨⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩,⟨(m.upC 47 0 [45, 43, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 1 [46, 43, 39] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩⟩⟩,⟨⟨(m.sepC 49 (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [51, 53, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [51, 33, 17] (by decide)),⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩,⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 19] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)),⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩⟩,⟨(m.upC 51 0 [49, 59, 19] (by decide)),⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)),⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩,⟨(m.upC 52 0 [53, 48, 36] (by decide)),⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩,⟨(m.upC 52 1 [54, 60, 36] (by decide)),⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 53 (by decide)),⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩,⟨(m.upC 54 1 [52, 50, 62] (by decide)),⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩,⟨(m.sepC 55 (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 55 1 [54, 51, 23] (by decide)),⟨(m.upC 55 1 [53, 51, 39] (by decide)),(m.upC 55 1 [53, 39, 23] (by decide))⟩⟩,⟨(m.upC 55 1 [51, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩,⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩,⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [58, 40] (by decide)),⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨(m.sepC 57 (by decide)),⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.sepC 58 (by decide))⟩⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩⟩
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
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.upC 62 1 [60, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.bitC 0 0 (by decide))⟩⟩,⟨(m.conC 0 (by decide)),⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩,⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 8 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 9 0 (by decide)),⟨(m.bitC 9 1 (by decide)),(m.bitC 11 0 (by decide))⟩⟩,⟨(m.bitC 11 1 (by decide)),⟨(m.bitC 11 4 (by decide)),(m.bitC 12 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 14 0 (by decide)),⟨(m.bitC 14 1 (by decide)),(m.bitC 16 0 (by decide))⟩⟩,⟨(m.bitC 19 1 (by decide)),⟨(m.bitC 19 3 (by decide)),(m.bitC 19 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 20 5 (by decide)),⟨(m.bitC 22 1 (by decide)),(m.bitC 25 0 (by decide))⟩⟩,⟨(m.bitC 25 1 (by decide)),⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 25 4 (by decide)),⟨(m.bitC 25 5 (by decide)),(m.bitC 28 0 (by decide))⟩⟩,⟨(m.bitC 28 1 (by decide)),⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 3 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 36 3 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 40 5 (by decide))⟩⟩,⟨(m.bitC 41 1 (by decide)),⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 42 4 (by decide)),⟨(m.bitC 43 0 (by decide)),(m.bitC 43 3 (by decide))⟩⟩,⟨(m.bitC 45 3 (by decide)),⟨(m.bitC 46 1 (by decide)),(m.bitC 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩,⟨(m.bitC 49 3 (by decide)),⟨(m.bitC 53 0 (by decide)),(m.bitC 53 1 (by decide))⟩⟩⟩,⟨⟨(m.conC 3 (by decide)),⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩,⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 56 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 4 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩,⟨(m.bitC 61 4 (by decide)),⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩,⟨⟨(m.conC 6 (by decide)),⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 2 1 22 0 (by decide)),⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩,⟨(m.pairC 2 1 59 0 (by decide)),⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 11 0 (by decide)),⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩⟩,⟨(m.pairC 4 1 28 0 (by decide)),⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 59 0 (by decide)),⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩,⟨(m.pairC 7 0 21 0 (by decide)),⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 47 0 (by decide)),⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩⟩,⟨(m.pairC 21 0 22 0 (by decide)),⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 21 0 38 1 (by decide)),⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩⟩,⟨(m.pairC 21 0 49 0 (by decide)),⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 61 0 (by decide)),⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩,⟨(m.pairC 28 0 55 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 55 0 (by decide)),⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 59 0 (by decide)),⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [37316890624,39464374273,43759341570,43759407107,39464570884,43759538181,43759800326,327691245096969,362875617185802,433244361363467,362878838411276,433247582588941,433251877556238,50583172648975,59379265671184,332092513292305,340889143185426,94567933251603,367281180872724,376077273894933,393669459939350,57720213528,62015180825,62015639578,62013018139,459649822396446,477242008440863,512426380529696,442056560644129,512428528144418,512430675628067,477242006474788,512426378563621,398961164933269543421546535,58794086440,63089053737,55033827370,63089512491,63086891052,34536232497912903700526,239718501879855,459650896138288,486040249208881,521224621297714,521223547293747,521227842523189,521223545458742,25503961144,408630210234900743977504825,490440443531322,477245765029947,490439906529340,543218612277309,490439904563262,204533591281727,490441517404224,552014705430593,244119770468418,525629111111747,543221297156164,512434432610373,525628572143686,244120844341319,239722260697160,239722258862153,244120305373258,525630184984651,552018464051276,521231599505485,552019000922190,525629646016591,31947657296,31409672274,33021464660,31947067477,31946543190,31945494615,33020809304,33019236441,26576785498,22281818203,3664450022650534889795930886236,66311589981,67385331806,65772556385,67385397346,66311000163,66310475876,66309427301,67384741990,67384217703,67383169128,60941766761,60940718186,56645750891,302267762492004626020765804,274910391472237,266113224183918,266113223659631,266113222611056,274909317206129,274909316681842,274909315633267,257312835670132,257312834621557,257308539654262,556419732115575,547622564827256,547622564302969,556418657849466,556418657325179,538822176313468,279308438048893,266113761120382,266113760596095,279307900653696,279307900129409,560817778692226,547623101763715,547623101239428,547623100190853,560817241297030,560817240772743,560817239724168,543220758712457,543216463745162,279309511921803,274910928015500,274910927491213,274910926442638,279308972953743,560818852565136,556420268658833,556420268134546,560818315169939,560818314645652,30507002302834934255472677865918615,35421856170492501987481,295012731564574974149791899,27451673835331179581598,311907879299243541086212256,23909610725211147210913,36780085411,38390698149,40538181799,44833149097,7248122027,11543089325,38390829231,41612054705,45907022003,129756600832180,116561923903669,116561923379382,129756062912695,402469311058104,402469310533817,31289353326164871090362,33650536567599693697211,394124871286943072905269436,33945864629959086248125,191337842970814,200133935993023,186939257491648,472847183614145,481643276636354,468448598134979,222127925072068,508035851194565,516831944216774,503637265715399,516832481087688,508035312226505,110874169548,37635807919851809476816,93181881081063554290827707446968378520659747344595,2079954478262363281442927644884,111947714773,111947911382,110876397783,295010370093067964573847768,3733767402735228284338795843801,473913975381508598435877082,494455678061052546466844892,2535607095586705494856107430109,2416735834053376898483818205406,2535607095586705494856107430111,2476177510334592010144664064225,113021456610,301056917940763964056211684,291385511383846930658562280,36750364204313750999274,295010370147117758516138220,85080409585223917500413821525277937901,278084965896596592349352175,291386101679666085457367281,102823137523,102286266613,113023684854,297423793991242605182685433,28042366043830084112635,2535609505025548435034754519292,478750269027835068952154365,484784271504135513069195519,267197991683150166724317441,3819501137640591619,233350577761484703129800964,309522350427382525748711685,2535609512110016986025940717834,308304126367774272855937291,113022505228,2535609513438380717716632736013,37783417958417406103823,3783299521305122794240196153616,2535592580064073812629827588375,309520579395827449621614874,470287788290532664729211164,20771653705709708188292620749050144,470277161668759962972721441,67797605706495997883648211980384342309,309522645683378482124132646,309522645683378482929439015,2139382857244862184151906390313,309522645683402684265074986,20771653687573164220604610439745836,233350725533615477018628398,3723877189608053071708579172656,170161387157184808187556202357419348280,309522645521242299274334522,461828407236833154376339771,111948763453,28883300220580992939598538756723006,301056475002715806500065600,4120019211105230444883934449986,20771653687573016646671820025696584,10304702166201142054406405964435788,3050424501049752422387882791246,37783526058004213338448,111950074195,4129922732009881355041239863636,102284038485,3773381483992414502928971338070,5397352080218443683328783474561547331010957659,295012731672674566863458652,3723878399419406515654096589149,10385831768338971542009828030419295,308304126367774272855413088,165507466301828424719526007485348647267,2466237713242430244858865783142,2436495720376259463441191571815,2466273982050450724810612576616,308303240906033336071000425,114094805354,2535609513438380711117683921259,309522645683349892941975916,309521760131528172617109870,3763492480381408740881655828847,302266581756288516842918256,2535609513438380717717438042481,33650104160455031427443,2476152119350389026202514788725,36602664210315653419383,101212262776,24989077542822864908519858592584057,70456386216624323759461067773664432509,372358007887384040822149504,2198811232685478125122112393601,461828554846790351815905667,24177890131257704209623073411109253,30992789678531565930422283925426566,3783298311641415349487571767687,30506011840789780536677421177147785,30551285380632888611210,479948568225676996370370956,70457359891139638563532955323616924047,115168022928,116242682257,3773381483992360453135567294866,3060338910847023991884305273235,1938453072505124126963317885607733932200340,308312981777792938081489303,461828407164757958756635036,30506011848043778176258149627236765,114097164702,29856974740725743986936139279012256,253228318989209752806616308309103350183,1257898213499594034883698889130,101209379243,3723878398533908723922275439021,3723878398533908688737902825903,116242878896,3763492480676610742045980365233,2436495720376259463445486866866,115169989043,3773381488715303467134850044341,5709671416650001142840271284790201343992959417,85080734083956028483959120700346536379,2931643918988356115240303333820,3763492480381408776077034000829,4209121870120538982411681272254,114094019007,309522350517430315079471552,110873252289,24015403004543193405155310282772930,3723878399419406482655862362563,2436488466673677744486849548740,372366714822651027402133957,10973278924680788437394341763046148657143747016,34831632655246777520586,3050424501049698372594478256588,111949287885,2416744296976998197031158059470,287123632921345234632269049637967237585,3723878399124258614864468775380,70456386216624325530816945786311741912,9317956058027188911068416241286539404453251273538647953884,32470161148251430588894,2228553225847625515833628430816,454574999821002989960434147,304682956502802060767793637,3783299521304906568672933286374,696981374102783361978372380764608531010024,299849025120563342383288810,3763492480381354750475570647531,114096771564,33649779844097590301166,36601258895891119215088,256314707179050564647129585,4540129834176254451,32321614270791040504309,3783299521305050712447506158070,37191554706249824997880,37486702611429177889274,470287197922664710911758844,459410703171527897864081918,30506011840789780536690616122511871]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 16960230698621223356785266728779979893800318578730894862756692116863630726085223292311573211175464781174902477872259826324023921413328570777331833921669013928373663523730134617715025563902155492404158995756650601872063519779858013380882331295617373795387358176793536561699139994146438894119984748810065887428579734163024980232640380290573425521005604251562606061386051561892834381610266845402204801620042630168563884934954236991822327715209996890637097773343439110991823565253633123517734256048511865130282753570674456730509387947358744483065827953512657117546099810754461983186881832426734139474355453721695304950303761495995526545787746011386443127872554180242597130080199956886887040419609826963460840920457743291083639478986246090815870671475164948480035227648849605980853900843351033592590719682510064879137020698048522654923500446363219004384427354857804523618058758482986329890746908060466702095891242607340781843561786239603994843682303174479328423884981711998623798253823472579168888927046291212968215805673801884341253722082551569267600641695662049853550673741843602225166038768518175366427214900593244185365499777301106799022650133711391058277349575742905329237205779537111011670550488527062640521614318592952822066832885013235866010962003831562119305802047739877648930982740888120842068005999953948826349295117929169604718521047170844167688577753341681290471081139737454181048917214575803656051604923296554057523994532110116260812212992493290122600941797328871376710964344772725421384892662847048326963985969822315350972095174465317924470361769539575675780262580695940668133254512901176156828810363722369214194817123908088179760281011981574729776921449885503431809265128158387194717148815726815728935526023144392028745742959736398283762399200686606091332899689506759389343422015261378186009562314127489859544401200267976492777895312147345471117821391016594974076426194261617466399603701036548255382776722771997201305366826857077911845725727259702427910413642158803374097670870022623079110216541642416642163444278280886596868081323038100559683864438429636101212362838260455337362487195105761886299762638777636622593653234325140640314029050823129828562242985492969351707841131873210942890333056342790536092570688033310560212881267546041093678873117263250193044199243637482449525323658726058359470228504408875706984833488333368261065048064634133954127030767926160371272826213364557953627687344018288338118897463930371790479810517735111514353276953161496881539701374162593805095694055197073388703426673566573426300656354570377438920953289355402449796708219488958105155084467312176450981909523059467115179023090224240716366975830910395139708340593378260847220826104502059605691763474520280451936006897684793085988141893980229856735545965420155589714756245693093772673375780221159837222263715322395864889839487542128898672144043768101408072160798868967092379701546003905191939120021138465320126243001869575320263887727722576975591246716698321233486086733623850697106586230823564350882673149213012870556805702599127704269792525237611061321301692734099112213627373432251350286481755669847965283520086767745196916993984380353201631120097084017852225838357729464249505952618049482852214718854206143085053061989976664958362286858095209255241863662784871830279357975439130339867349994794864573897627432007793756445883491022389003417658298993107704179169455892959053067966558895360827456160130501049514006340502190471753189024896910548990809909393451698726094237691604886254409687065132844024101489586836630582253270372323771771562864941527447029853853471994101846195472289576387712086730037703165748927236665883681947529520168707315906412960565222993756569664937646453007912213744045506990959307153755351572287353405831287293835494919186134016758915309069492107341684675615328711291752922015021841816568390278369285879975175281240399965386087014171766619245883577222972165333301089819752495471003331735405308736296952603965590277347438415563814025787073901971619232733579587777154538198928252899517195422192344876246194679255631043043172156085728585566929243489821448148765484632134111573539429646908801783897893674177476800648944662253855064094770305337844407034211043223258479877538721461347172322229254695009367907854639514700129450479920953123205629031488599423128802761749938210604034)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [33060384698677232177665,3773396000105323967916474634754,165507547441354644490225427633044591107,168830049533276940273080306284870636037,168831347765967241821629983347208229382,159526751795472830711303333925245817351,51227280873334923593808060960689130799363482791227151569261064,20203726376568340754516906354283017,20690504207055980844691640385147402,18661936430520442461904341887750667,148891629596503202179523200380665467404,160190878965997856623135980269025497613,165507790949137520114751208510146875918,168830130712437795253580801733503095311,152878826756484472553645046506542469648,11419337378811461238906253910370959416062513681,1393962082374436048494609271986727201149458,90988691841293779599248976336194994240944336146963,11419337388782131857702072376112005965363417620,165507547441378823597490000123640812054,3763492480381408751883483222552,32174472690159508328986,33945143970446965805595,34535655966783267246620,27451890065298370400797,34535655962384952005150,29517817271173190390303,31583672463447323906592,29517817253581004345889,233350578013686264545808930,340930363831955191593767459,423138205676134613663027748,309522350535479910311268901,297422908529495076428681766,1257898213499503969488221245991,1267801729533547841065361478184,3723878398533908715125376586281,30911660032861337989466484223644202,35049271596843900279592537636475435,696981374102595161235098419262847787504172,493256788495342665231176237,493257378863210619048628782,493255017607924786206937647,4090253029095270880087980479025,4090272371908672979719595070003,4248752881947676631531862561333,4129915477421837873158001594935,113023029816,105504215609,105507099194,475112864947218479671546428,475123491568991181428036158,484794307758040261008233024,484794898125908214825685570,109799903811,18986494603095829599314814868787781,18986494603095829599314811110691398,18986494603095829599328011692675655,18986494603095829599314813795045960,155537850705054106892527782963927454282,18986494603095829599347802901975627,155537363788561036077586974400188256844,30255578934535570723405,34682797512225863111246,1911607933317248680211500110417,1911607930956047395790865699412,1911607933317230637225688306263,309522645737428285192540761,36602663928806581244506,1361289658968427483038927966687513151935070,454574852247070182097588832,454590496815459948310565477,3819512132756705895,2416735833167861145145346495080,20447046011897116604632826269274734,308312981777792936201654895,167502525477800362327216208234809528948,10437957580782038702062492424499558237737456246,460619628919076135833965175,2416739461273719753907621892730,229723062631075843718976123,1881891329073773311748234580604,35569592490168375710334,15659892187317639844880329915896450,2436525944407211570107343934085,165507547520611821815032796233883587210,411048357058066173695496844,2535573240645593299669373325966,2535592586705838537851002163855,2535592580064181918812093321886,10170294133399294109311005329875657360950989505,224885587420100419170734792,2525679393951152157993381466825,696978715322273223973710376501422668944146,102285611795,24015403004543045831202720606360340,84416120135610192093977317069605344023,13203092067130057774983161646336515643766772508,3723878398533656513547049145117,291384330143556117121471313,2416730997464582686614689026898,304682365432396758633714515,307092543226093552830649185,4159633292952730481638818845538,244588337076039802588686110220977738596,2436545287220307378776486646630,2387020430027524740010880668519,279289906678997778231399273,3451287890364642635198263256482805936638196399391121730669691406685053,3060313513663706087305293992830,36306615475246240863104,275660470546840765208892289,299847992103104139846980482,6277844127807388629739898615335236391685701953326439666568,2535573237251068082550569997193,2535534551181992440460926030730,1257893376615039338133994115979,159521315049890585743646321647992214412,309522645737421678457885581,3060328028448395935792596390799,2228553227175809090344280789904,3109858921414632362678089487249,2268127411667122595333709861779,2832520458062155433599218324373,22392978635996709780170508754621335,766335836523033389012034536196890467019482849579766688,4040787420632753455921579234210,3605016810178186638237074035619,9612937585880030404177053209725538007038655396531092525995,309522645611320897482625965,309518217924197287228904374,658856453806637001160085835856969646347191,1252388666025691821964004261329173350847416,1252388666025820576191161550460074184807353,295011108088942715088802748,148891629596477814146457034254863176637,45677323562231731524274072920384882694458347557822,22717170368644487545956448611275711,2535609509748491449034037269440,345601694843304233347258524786789875762343050399894191335121240141779643339721,309522645467177120492655562,37045314008291889779660,295012731672674566862410701,32911838036754411623374,114321883712410851132480703173998285776,2337507670653596706381431477202,766340951778764047170544496976540094876564049878193111,89161859379798293406506318069652258083145973634008,309522645467177112707240921,309522645467177110828192730,20365995605281247586097345128960991,303472260534549017392714721,154873723445384099968131958527120249830,11017853186503886705130168161861869007839564776,85080734133499023252970383310096471022,20122596786517113258000764537803763,9724235716490818332319175163776609683548541940,24096770406033785638477357816878073,718440598670896351400807503442755496321619708978959355,20041001625821284946942812287800317,76332696027358731559641257202510552594109107528916596548768766,19311062657428357257328349210711039]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3402092961707020494683215144615666155210766923783714404389055003314439771764489363168082904606905693484192791307554826410610451115505465193072252789413074331800068870058551387389525078265416199274380226973100446290042649058647530455168622292363138274722561921166241206037370104804474989103156935965751518966539232963087261939378291037141071612123448095945988185569336846199031399006359057122319062928154721986922465919124604021762684733908366317412146179587570351002067536004178084762461310490287341001755540007541203963557730739311743080082301005962212263921728300695768200776915733512940746338892474122991228965371907722489192917126105348895081458191552455213835154218510031720591449766421241981123665118108984029031910545866150125042462709570601154036122402022297435176439862907528736276121309884284389859119882192482732867011478827518521296720229621349267655355346511192366794507625424905369476004657000914082613887857153174091746810622072967406722069803631100580967897228466406485756778375398342046023550500554404169756571513640958423232403263135613487554799067120202685152857926997593429323940005222410336103908604958143500336384306463450266041685458475837490126798183390450590849608014926578062556789779864659686797746995310664180599813421016430945301111939031129422070059785780468018832805196411529923915677356782859657322518734454627391912920232785352967235608177830231074317982637869641230430725622579735739912909443353261387668579867394603067496489181719373017971324804940322436720835356614185381327841042333190634361779369287090129261103861879969780540354641176978423724650392528772231061202685820047794197070020954109422608892015834241404217142879118748772914877192342750668465227659562661664570527073107156355376526941464338441845888015028790162317245677142057378639842313264834013081940660252219964198937714439579042953911365093608740149341399740834626610121467799353766625954573692627558196090770303459505713825868150726510848321546449675921865109652191697586309773216792576246969493715867369096005650795949022365466439256327826922226410443856741016623766422089773543760128266476406763507451760511948577756383014303886160263675982546401225305888460424479417139666919881410788509444295213572024440810836051246609240449084707425530749823159837936667804443954254730075329773149229941323384670594380169369004853441048776803808621246685410976140920294246047436105695105150287475738180825198735279442493572063009361004152970669103264933402325383199603278388042057579645476045853283858259573295298050686419143724312022936129077759878136093693598755411649398525661790876511512612329199962166777136792220535618835535374071469611617767405021167263685285039251053435716893015640104537823646937722392825537234054105499429626222727644911368204606645936668130464570735773676792030384363563721117531851058844845353010531447397236217179996618188181091748378578519861690549194724451787721963508730026434453007334766651658927525720976554207475522177786200667100579296445391119405210416510564805245634582133766970570699470236835781420846580869972706668735555736957402993488714848438285976531066820762207094228624652511105846570911110658957757854935251874044578956916566361728660044413866385099969999171586511117043171864026355893631314836257278823349727028736027219223844913867202486607230360519585865861063982471655371763849847388701806725001011379239528299498268247407302718500266925223978447796068044267058192422189974768648640709133224740483231100637262878074890383178231562291036396702091783939582587244468307200223719662762656324968212334462)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [35126023839124121129986,297428959638095568348845061,29518339723916216669190,516713542176878468666013457419403722997683510306693115406431949848,696981374102832883206426034821534257517593,696981374102832883207163850541287111136283,2535609511666376301565629469727,13955308070362652726132898336478240,3109856503562993133419739550753,10225193418219527299371861103900852836386578946086748230709,295009779833293012843762742,37192905966481298560059,11374724999378577392953934087677466298818106428,85080734133492979066594167933251490885,93547434858238931523607815326804986948137900184650,79734543435,3060342538067312797528396534860,85080734113695610434880810926969328718,259947093583189105867265104,2535592586705766442870347633745,3050424501049752422387882267738,373590104114741493712557150,93547479465173179813201703349397052142226677044324,304684728399169195787818192,2228552018249989541686609057051,309518217960358043091506496,9367738265731277411833979673708073549715410738048250156354,2129514395926921905593511449955,3451287888354866566349485299611172015962649285296980034542728255935852,35421784130496021435758,92815345869616387280491195725867234010240357111153,2535602259293131190786664994166,309522645232919560387007864,11419337388782861707530317337555298671303988603,4050661917871631396599383659901,3050424501049698372587767829886,18243686561005654557808087485114705637470836099,24989077562165678022353925388408196,6253330181809951538822993963624093120637609062503720293765,1393966070788699087697145232134205311686026,3423140386208716172,24989127097901136785827552086332813,1238086335987229873867779773839,3763488853161210035830299432337,90257985694911416362114751220872766292954233312662,152879475833205870664230781615355598231,165508440025858918225336943618960004505,309521759573011450078991770,93546364357133193925023588999009609236669256832411,309521759789204022328333725,261155133526676654541411743,222466703393909317098968481,233349840089919731243095458,493260478438632557954405796,2416716488878863553430177355174,1393962083753798357867950921107170036946347,309520579431856254428026285,3525804365175551058874964514224,36602664199287515420082,89162350121429202207177877943363140942685801944499,295010812923025336249750964,309522645683402684265076150,3050435381382074904257051628983,36749391391605303514552,309522350427382521722148281,128285836699464857542183266775498888635,44214974365898902536844484252674918008472383722941,2535609513438380704522493203902,44214974365894249751705042562472903095274088568257,2535609513438380717724418381250,49419328436011242787300820130546606032717349546767456553801160,3050387024349290319090063021513,302264220284781517201020362,1274169396045881842472392555834720914904523,168166571459265845990564097294949815757,2535573241236087292592080786894,35049241881443712377145271124760015,2228552016921805903403476587985,766338759883147190602351065228157925500898323077666261,696981373615926269470767868599715203159512,11419337388782131738859828604715499575047493083,309521760131528181208061404,24014927624686742370886763183379934,85080896432399606901774991719746803170,3723878398533872664338930374116,37783490022612004640231,67797524626382444011397843746247808489,459410703171492704633394667,24015373314535170207209913720804845,3723878398533818623342425708014,1312287666956358570700848798067188766741999,33507541039267740267925912943695346,3723878398533602450560311924211,90989360972564022038671329571199925593215786685940,2525689059306924797475139556853,10437973916995486102531618725877157496259745271,3723878398533818590357076350457,3723878398533872664346716018171,766340952358605207049963607733144847132266837575079423]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 7691236003938282200249121496509967690912550175964685127637185924019343957970748042487041638988866053493504483216609960556153970086408463769320248823734735941329680411899759397634799363565498781717704486150024379589099160981075656582204306610247419736814908514401154794810984481859760467060514728258280406019399534402897662508294056012033567121673642910338864302070336619963324556796041007181839999574564516108858278138715767828484026267961537530986412248653438081957005297756212282753620037434956530866306897349019425190088719387316663255760771869124099795271476803773975600391547756704494476813682425809072827123240358810616537438634465306092792144105575115399620137524335422106493353559343071675390128238269774786235597218184644993527080328790108491141305929002589706493369196014321785348990773909495300724329854715603533290469859168287342261177697607667388554603182290752652921377777545108666043555695969799856228868886298324495095598391735714744637311579835440235296086816788211540377326685468198134680574563874354361714073132390279139694289343183389499226492496434593036050889867964938986854501535035468774952617296346964932993042908739776459089380058723476169308881303939822316540135797128095187757905675923122322691544712463449640159472930775622304844801008626935033745945651591706161717843301044280443046508195213791000221142673109881888809542645258393536533021708278280303827022417553447964594247344614772478530123348633118691277555593513972321840108838406416041154930349204231213019617847970526733972356314288526218112667119317264521983922947868042664871995032592047568982913548673771163241616142087336445203958283433679692249324770466799942325945422180837820262680631466243694205094850866310452280541634039091881381387742791065392724753156413458586813665984166123103670935835269323606530900810426538529726967893928065058763753538227900427421441491191816510219294833855928707809369550357922522187459061916585783391413213978649887403138954588036810758280410966382590538806409129024069237064184099499514823415753731413275595245290732545831013188566979665533325724456724357933047945069470415969123481475107388575749693471984295510842571974901240148847406260461512495864857819448686809949504075826414460085726813585045231400760458783918460006875312205775762207377627070204044538075664831225872431265225870224620931431714120091329395095284499152525819801774375544776639263420572847443025828132201182509460513982883020784568168876588140616944743462375721229653178600698310176677530816179951783297619851234026598719030283949967640212623081903719215123125551196868691912593223158125410061293347525654289646316941337285978526763926437735013703854920976362190855099748454425740332011070011463807686691488318963719586601166329756168779299444277251095810882280296119783865532705151640382378227142445111443456318068991535364359172035648667578969861336462376901119570884717673495416493423598919201729218522904245403617998621657853968912205200697752290593761886596779707528736972324206755574052916999843019617698113260283344816282760879361734029374131628786183726769394398724077878319355711009252410176876611103784797538664586870474319118731160135771924957339501836512430229480595852518684373375650200311982684690127609431100942404443738472510)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [167502849996327417596482666949162440222,22717170333583424771511195684869664,3882326258719940343936451810851,37192960029470452225573,307104349916928658944431655,18905483822641029969115596524492330,290175846667452898950387243,37783417916627104863788,169496124033038840359908697229283956270,20528145930086162840645027377845807,309522645467177113512547888,1339511587485447807296014859634287121405492,276876482798848542256010805,276871021877967608932832823,272040041290279719398938168,459410703171527889005483579,308311652801468337530279485,1393962083347991709469889470350593772361282,302264662988605082016060995,454574999820965605759784516,411053227052551430178739783,2951402603913293970901254084168,2446459694656197445091262076489,3050430545678850488933465331274,11419364606718619441992635358052217929912948299,4090276000014495575089557378636,1274166737914488049625441738996476888356429,4090256657200985375872209491537,10304702164989264179202262459258450,11419370051901022926415013889685747889660630612,10304702164991035931339861804750422,83086648750910034172654521025814074970,1611705574600837048521209724707844070872667,1241490983080968519200789682732888321463900,421296977813957456275988349389519139114730155249291280919538472541,6032614904599522828953258160724815053483287598486743553630,696982703573979861394791368157268372231782,2416744297419774144188359546471,2228535088418015971499210839661,2535602256193645803446979040878,229719520423813146037163632,20771415987368700022588562332882545,1677063050133350916569641457095297316722292,766338759660052624336621844706219548989228070921967223,10616205632075954624703294452946217393045509752,309521760131528175302448762,730417972194748020493679616397585156397335473162688125,308304569071606643158718079,268410017024282097609381506,93547479514184477800415213900626063242237115242117,299849025319003227543574150,36602663981590121453192,308308849382854663074551433,309522645611292308568741514,11107056168630158108064251486982997676341466764,85080409416844729344488270072202434191,9545807976831171804190124106044176970018068114,90988736317557606771722358353734113186502564779668,19554580372846190014905901355570839,2535609513438380717723344639640,2535592584787088904016773519001,3050356800613450073411470661275,3050424501049698372592063321757,299847992103141523242325662,85080734143383198392956350007671035558,2525699947904541684425098729127,309520579323646692833007274,3763488853161210035821708482220,4278471909355921905637561996974,2535602259293131190792571590319,139590177919436654624849254991234444822585609557681,93547479546857567361815516944565578515712262411954,24015492190628864643013307981305526,168166896057047666931555218044514342584,93547211899800235612575588376100381942792072861371,3050406366572054293003138373309,2387020430027470696815352223422,461828554846766162560095936,309521759915375181712627394,301050571432061099081242308,3723878398533872686337485444808,24015403058946036005546125238113994,3783299521305122741461758973644,3486301506421700763510507574989,295010370147117773816501967,5068787593771644581748935085711853515834817205434950366384903675844308,2198811232685460106325556401878,84415795567535306647334745246839346905,233349692191672781339006684,3783299521305104727055732283102,2436499347153718307328715691743,1366728858223040957082212790969943343896290,266525873047044798853821518371220494052,271178171032292013559578841918857418469,266525873047044808004415517207876212455,258550505072335312766992674846194145000,261208961063905144512800288966754834153,271842785030184462345436746612341872362,34676975592161073062968271587111919485627819642313368252253790060616488685,70525884537760872470489338225300219489288519292654,2226936094967271184445393919823906106185455,1224313083715950117569689775576311185054003335218271985,70525884537760873444163853538628263602982496704245,70525884537758213608899096344076308688157653735158,577748046133440533723666185218049524198952299999205112,577748046133418743022570173877735629671343542096828156,3723877189608089100496201881341,25475914821029053948445597155956478,162184315222353895374032518914072778495,309522645737393088470423296,2535607091896906265157354624769,1224313083715950117568472424947295832880636025924425478,68299599793001011453868785809993566854405983102945573000648457,284073784050983510531836080844179141411950121552816339418697942161912114583306,86238811503636785669453611373450152475795979114251,309522645611279106643564300,37192960000856573122337,10385831793732464285973217432344358,38772015054234786629748935580564870577855542232743561868285753,152879475833230049771495354105951819581,83085918386064874237383499096763176770,4732911993924297320492914719414332628149061271395544274760,11419370059213399496001552987979977873664907085,297428959638095574791591759,4732911993925144852264274687380476336387608403359679321958,2337507670653596706383847397223,37635645818847963879275,3763492480381408787072150280046,36601078556171745662842,70525929313513065459015064340986761139352132523903,11419370053230332051838344369271252937969375114,2003747420175334378129877898352441351772044,3060342538067312790929447720845,38772015054235883023651226308145496158908567067099106975618962,85080734143402544896157597950016788373,10385831793732464303987615941826454,165504545367422643918882056913445853093,10527215014066434016058005868506978549469943718,1050917575945906895256488459258192941422513,165504545367422642443142531016681723835,15416453767772203485967539201742783,84046380532783832604013536520834795346119651366849,89162350121429201395871601157314417474259129866180,31436548886215157979078,10225387996703343919836824259763549761489146822824502171593,10750244244123223187535024707208337797695281098,721436678945708073830512553505224338903454285550720972,3316461825741875484155058208273745383275404225982826838863295051864015,577748046133418745016168709274118170066163729600485333,11419370057219314430325212340777417562882709467,506854175669985695769824973939613038812796135884717999042282592222,88066000847861432279861282146268455561772819421151,5223322551683885528317486919935338688687941375716845033440,18256278296236598025810060658612195,21315140692219236284549905035140536000386614072361607570491702363992299499,37783526016212301486061,1393966071680818096291487108209264182040558,11419337390111359903028768927209198956355917808,2535534551181992440460657596401,11419337386785125451588915783378185317608986610,30830500685095894815801069962926068,301053965632928879660013559,766335836433792293934360906953009721376983752314853371,3451292824869519401951053845279651115066904503694856092334624486070271]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 4302014829479074195338400659423216988349396161833987790873658762203023668012970152785604857122915163999725894962822998424993479819879055086131396600391353163139904154983023918948594890597543284932668977545545526891717244886651876472580120278402867274051377199483654245627831756461059496202630683507941723003043657954286453635836742025314606912539728502914244034861331520761073328410820677519838821701390501908613479691843345819181734252940754042724748483985390731092828832645117628299173497849269214134308694872904599938703097616245050751405406692919380787169314975833004770796858289288801378916977132084005414610979840928556017595413688102671746019560591360989516663367379004084971758101215534541297630588593698534041675002983918980457572877136179993255681986055320523837809916873204526094403378097970093988561311825614882149528484241059296463470537001967901141583093946820163998012065236500359292731250436064785633463485272620634115729723911255213028436193962774722719348177278853862831218900322510591510220252114747693947704563613229493395834801711020331788980903496765208902330337155222794199570708589515224058520361813819489014066705202808969658611494570268115011424900735373906103150684912962200806313492238196838133246244603447272592492804723515457945689669465334321028281398873378883512902612867976801447723326205164978723362446073311800429723753847931605848120873713175532240502291801402107537638228672520066281438384158367702778745414859285362758284720690792049616697450689840250916412065006046360551394731948677918631505220059876404111752617916564867634728716257116137854455564382882172045090560023415218933179080670945896824243863128203841594222788943364662120575438632840782950068584709671156603200670438236360130754033255071575801006301036248774090038616353081123002216066220623487592736813111623185472092900774083551492507963725901766154931117193935541536434354736271706473749710243639026425197854580065806358898332185596555821905185262771899581002496391457349970353597832555867464373827127245077488712548453332538588442918669545156321733245678713835956792384505412148836611003549553330394463917312119381410225471429617633131850944287108720519935755652518384036644039894281589305146110810636542850072011455781650851682738846844299941934867641762355455454550811339407011225817936424976228006184560922443065222825418450563594049905227998086780324179193639728213871250175953002540031129264400024149944582469829069042623821016144293484589274750024015823937977871770743182198252597229528125901026859615892523948658477811655627804227603533897744838368225734753090921145177298572577122934932183275908047393975416658437082531364151880899979379017939585014827336969779602830294417685429214912946792198302505659316051613302640533760136615668539937015788654863984247913959552810626016746752156138675767802615265407242082861201123618945208758238858598966324349225779385947497559398197004336962235345132999391802686675098213312625520294101392032048349291178453627467168831671667259256110410411922544269154457484583552070316114447329378518579788410124071431715560686744125022862798499473311487418796628222415939317586155505482070517113734757471575324340557361134282262754126652910640437296230828666668965262631089196872625184897875756861090940678903162984810039734639174213662001271902530398275966209142936220067348188135995862570482394770248226359843217370249700134186193769481564335586911904005656855326606813241512552295436012042055773754549151349270047307356223078319958058005592425095543648570109013097999179959589959684726122638294399776598557935570885866000792885583945841641268429311025419928629)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2535592584787088897419703752714,33832267591039696055123716804777995,2535573237251068084749593450508,5640221203002643348080994673363485807562058843306262403087,37635303532075701671954,11419370053894946049732011968980184077218224153,1248216308191326162089456086396917547866278233328785434,61871847615965050753152462639112919757609249842532572777879579,11419337380806601306798261426633802630565337116,28485069849815329576989,33208012896797813872670,272037974534283957713115167,499298908349729660140623904,372358007833314454061357089,1165259762796773901878677259038595818592290,461828407164722774384023587,454574852247034997724977188,1393966071681323180664104391631863127873573,2387033736919700929538910525479,11419370061872261135763457767214085337760798760,2228549596708515042955090204714,11419370053895838475753362831503742369413863467,10142413177600879592782470374496300,88066000847861432279861271265936079030110247065646,10385792165142178875053005404936239,10142324021736434843430602916796464,577748046133440533723666343674374552727627487087106098,8337353490356568704765926483327008614646259936543675455539,17039816640556232254009918674562183241630750772,1312281020978767683222483705359542819100728,10385831803403871311273408169547834,10304702135972683325216325318252604,75530820992166468229128943170783721142878221793182061064034366,11419337388782862024447803836247268066409715778,766340952269407668782790761183338179779940296097667141,317620347324300352998821604957729241719993693355446053865573783622,308312391463996776758843471,1267801731894731082500184086612,577748046133375189539115089480389702230198561175443543,2941451927078907481282826213464,170161387008573971343737478725439461467,1285060426521840917223159052494453521684577,295011107998866309462497382,207957673241447123949754471,11419337390111116464571744428970725658628331624,11419337386785125451588916373710033274526898305,2535573241235889101223127455880,20447016290455841378974566117939338,207957674394377424649623700,259947093583189105867462808,290167877674017455007471770,11419337388782131540784585877420036570257692829,290175256371651340632725663,2129514395926921918788456290484,1677063050133350916569198681181137813510325,1897361964184739165802913816042326143180841326941301937748811194943948010250606849,766335470567570540269073274028798712810190913496553785,1225144806752295842207628020219439171901764,11419370059209261844821072349575809740668541296,2535592580064181918811824888177,11107039825769029017940566751517254577796028789,20771713137706170122253567269837186,6081660747120205729345282759621890377934522499709795703189,93544713905961930206482186298717980094539559639448,222469359995293901565761945,20447154954256502023191889649473947,1388515571635441323568243107709479460149660,27451890065298370501021,388386084154908162076521209896956677150027205469498661922015680927,3723878398533872699523302988192,309522350373323932762282402,11374724999378577392953933054587740577045289379,164844069377282134536930393012661524902,11419364616689370754662299948296777743438584238,61871847615970532811605483104407763189478377895022085662316991,155537931864413962774435170014807333312,297423793991242609478179265,2535609512110034963037297285574,3723878398533818643129607952839,27168522686218143547522550285422506621131170985436821314513138296512977355,11062476457633402208885824193790385682314303951,85080734143412216007620714575462930896,287133694214766172141049007438925535699,261159413982044247963113942,686214172417997155461556548357974768934192299427110243302818126306,19797890041791246993900453969009123,10750206122527782061027200394745151786468121062,3723877190198438969443599292905,6081624816102273450560697633941790123408084422685225163248,51227133693895142943192382407167895453964215383553681793620474,89526476454889952838746451076481558169323885074943]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 206077537322460786744570523326159799047798526470059868315069711121322047166950391152275655781328143892605144173934624504033614408107832025138807162346373483239615234950639194439628094088544754412454009676400985804832977635175478112008934636367694131421195532040784761663759079416059131741276699916751235377822395001513253826781763035242048404632944052209675735791327021336992841680837590440525580809635649886075425521591111328214442337332778879053860649653874157253161977190546506240129844909719761767201537575841699570927313921850690706657685722506366163759585825028492605639010329478514836589591688742807694470107328536572370385037221802049775535042758442091175781861090778508666399627852714330853583846936163752460743997559974542213626691902914188151927662439735228011005620348856987444985323155925407675571036718582592119044286866102839073617024238450328788603196799370926237789611405788661008758260001042310566868228698171536478128044013503224107025313539557533975604039714602567822484747777034742366821364322552467406347247975331187389684840004122487450826206756273965968502327271630580856478887240416780751941276882145999524286887924002474359798955464243070366466918207546196245752087724627458000930904773978490585189124014241944843522301304701357991119063005236932695925165336007963452502523056944239872654663007091914870901365506481674116357788782096926372698396959091828090642481923176384649448779700067295631615918604690757407895805392098927730382990038688600490393718112827882271370190705965579425896190547760837213544053488249939661463345709540860375946233385947904540345022900756994478914500970003510956049361160439324416180889624395404557645104825198586840784581478062023527545916301608773331422264678865726119780699015279930175371073595832515244782939587838411187193109093009173788133871981310948154832082525441750067188000258177355746630189470419152973513335026674849650861071135530223793521622180785772529893515378129293314367189991006829654985105807736847486374693565035263284062916363864021977239712903836338234054219614247812780159330980132503834499387147034063009054060754378904249971183330828714001404044543864875227848554933825527791565666355198738479765627291481017172754081132402289918044922191330475592887108829277500890343075396239704227962439967717266599484634265532697662308326238587467203264960518293657545203012846150359215621541099700094892097021617991406924218627323608169120359604309267339628100254842798014727996775291767030417669621253164871525425137071669773812386151671041890867701187694916479172767370426337528785216238483215430636371842124810334283344845162572361262057501092004358065907456602860893911607980701128017403109010541561387141505645740778775058259652699372855600519059129347800817605161703360499343196435323504923794685805070403690595735432468579141917554895188398275001807538525150685602714156896154684249057051011980260709965031183199499453991381907840051727951948880886428474429583667645734091583332909008250629948785812728964040328883497134589430600739282769308067007637327700920460793773692364038297622587324889650906138767511342816934804941840894857872808520959110707189987040383481201908283358245997121124402548994813968977547055089115739814657017446925060)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [577748046802637118240106299522838123885438976511679041,51428270746474248069318212713136198089821965497667528626149995,2139393737577238715814478748438,3451287879315741969714001047827463076684352018973970089103854691916649,6277679483434107963406964144901759931525215611803435047935]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 5264375140121701680463334608852814125972362567876908227160473959199010916784292618586723341596221552990427713604693013763904306686364997855655356979564922633085738083703732965218959049729701406614630685751003867649425563444429211224444944846004442040947136101467399220509783111249405775680174754909446181824491475165862939425820385932706842034171249849837504461440233350206002597645813198969048722335880248291829808362391250643273396862364545811537835536607621227578937425971263737033524819047546315657053151589028925181301687934367397864745241706697264797082344552182482196220913123431219917576375839982428153032309568543757098383409379875157603267821954523078535182250078343856186751542549318492687058913573109537233009838080513175286432002248790402386512082868092201975759854194019974670469329350377790582259492883298359809405084888250463192400412672461721184630510277551973745288236626487640421906797100160248853151456020304707999552467361018972229116428690081790589977992489374359361164947915079107635291896821254983092222835037993150042853129157797315395856744975827457157281028007328547551607830147057453884727968496393982875969447661145947705123969204995472155769882704872906562736669700699409255419804969562327067783933680275168588180834511707953236311904320348907392403640841451849915264225129453877868245597742988674633838831598770723469930739891238126628433416461980591505214469694024339046117350948186748567360753139004403436993615387707538753007061535959648532672805568646580808189441160990531146617557328407396859347837390821403603840481918253403240256632533522797224080970244505970615299623330381281095136578474478541165379005401859988779998207368627055925421553816605966383387518853419139756958058433001502632836633464936555110036609900180843141409252324837833209916322953628582552769934757168591268946105532773931473508148289531116341693140520812999496202461476210523347465698105815434130666585554217945419512602058987593034184086751238826975648970277626262635886464137250533394552520182433824509420334984132385440372031494747272707729534895919863901649801321114341062471325196914503151251093318071324672341859612292485556379539274649863135586677820733445479025036242125700771748020698667930335382724932472338601897352298506031865377435229570183169577981925428282971105432076779291524547226954084721352209022153524265225748498991035616663267382130165513525434201102239296801511455003707678890353444582424380644750738406108456563280732342132141850648028289950845891686094204339323467775350817257845726360505885918095358413651919562160564449427659834088471393587566710643429552029637642179447914144497303021070611699025041860107830771765334694688265082573121365983664368270380128097747075612287740562061132025282017824218225596206)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2535592584787088871020418604032,8921348997653296038285826109001379711490071557,28272869480171506214433930695028032820827735200098058715704330386192768013,1248216308191407849131566924773330461427140997243968528,760352083533360179678028232888491117517066927496010777,51428246223531976634527463293937622762489057585421192537611308,577748046802637118240106299511957791508907313939323952,81852700807305400155085717122783060469222382804034,760331985611056513364896590795554037604437131185757258,2535609513438290658918225648715,3451292823462467741240995273473953353646296452186293124433570879020189,17363624512054903728274786174639263,11419370053895433134575256129735858643180854437,5591121481125565192408160508750261033560524087946289290433,92084773342574990000260674903659997586406249372870,18986524324537104825006063053315273,20690543825972941255351945378798795,1393952112840038257784442012179590720920812,93546542790319365528134845945595228580208612613359,18986563948289768514091893222939888,11419255708385106629939661323685032480952687915,1312286339351242786389959774810343915003194,6277865078067270490019607907145353431408300039736629960127,1372183347170042988195452352625968711867868,421300393807964546839285708478797001147498537962436079158136446463]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 18835972721196955360794965078656922717650277827948698967413923900921589059913704018289333400311381404681090092043136324854486391798454339113032137498322290348674995152582630150465409249864826930000006417897658335830998169814666271709086480336146837321447293253364252030861389647493207336402768938789751524762903663190026521284094910001745987432351057892808354450028470197006524088527717018071847513373418501659644901911984905673828907777699101151445373308250428670020637920564824657782249719977508866493408986963990541279118172467824438172272125719531406521126461975582412907443675903670471805534108651307634818460623022429602985926094229442224667544425488071989200015379096442229239668016433826914523417735861519357390998982441637075540966856797335122907647506685973499562025876253871848652440610102821687973980868091175569981838926000583639264293302385621557115881613819213609086336787036485752293296209127994199023091795489046706981931694229937236755830321180637091331636912836521257490611494892422815156243227034659061512497329829474065272530072282758415768346334354567368173326651433349885755988963986858636057630555123831330385456039416106779418985044738052099227231132729145356134301783725562817045766866505888785549567310962547986307305851538296760777143888926496350978071897052329765480799614573148780823612300882432428547273016747378661101081367562683506092877123755510984323518175436988200597043231808488846168563985939856656149091363114505082903702970196179046357209352884103684280371721520060085635360272255461225501552318466983818472329643199194568652601576137572798051161911321396973754498212671214569009719766400014405840744090158985876688817465046031368982965789676773554028504039467877141775416164478504626685087872544443086045310139867814528998058501404274055494860638529065506675263097328731452765427657663971362280524069107127166837079179907826122730575398820704901906850162966367801851741106394154304720896790041714033916572906917985486866651440641477576753717986363064733908411027967987187070641369620655162162007633171533406817102833790790996759690532379649582552634700105997436838461361172914756726798555708776561237814974836574708744266603683892733882684668616336632487014496630559679659477437285247760537779644878330192255568161085086903413699397423794965056802234958019375779828862262311543338612120778575440843775874217537627603905462578617190006701626746835619357767880917061460729915325084320896767190165645576202727576765406184767988511953501157434967732370178261502998593126634350397821670579114850133253572663936237770528780736913597581203805771451297497728816475484177498784393995737162958657405510631438670819901246635067568451076663799873319707337826306486871957532973207994271646540634477068889515866847896812902119321589981550207174476289245945745006390882472742894858311984581073308825295823419863125611897019057232386220578)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [766340951198710531155178797121332760559419418207362850,17282524590244245374035685891514148,6277847113288743005147363796234842039928514758506704052171,10304702155317857622291826936684492,573442739786697326801303899016552327731149538106416402243963844396443934288372838424882241879637414322175]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 192492502663951203852108913316279307654455604901659137652670000727216109717010917427675719735261542869927613674488497377118266671805014012205831769559992280544149175673674573234070566330724365723785297612049615736398284717521283126498278038863610397975085516745676605613486666012760646927768277948600149436500502950870668276089709056875801784744560937095144449958303602328626321533691219498970189499035653335820883573606115519747860825923148787010682282789967327673378555135234836819813189807031804550252715934915741794575839152342582911812564145508430797123904947075994389458059627657591150916935400893020845021479477614441085195536750020059559691597281740204217406470196376195998079617341589806950363008930004959500531484804232074315849327985466714620233039397966623303689553431737694421545016639394448037197870012467277614158632061909545888292608477699641259703192643948683994992995940610631070558273346831461743369767882444099622821894858746177026244600794881664262413041015756528366985978178698457186180055589577280426050044939357223802762969717746690891844635428354393846694804987163260305758886520937311909434868303851413307110976555943630169333872810973051895384169337510470300569720074410285389940147115510194191562302610991456457965401557458792625796662467445392882904312309804184121292347669163710072495401070581664082449832093361155841637561522046529364933882558484821919237608641996771727129590877272704189937616049836767931006992816854365042648633320915818332510146018158651837480049143893106610697224948115942789144964738470980289709319313648332579639482613151149216971641472966282765461091867224495731866206135313852546076722136018572313790980842084337666954712753816674507728950772994122640213715419150239286017046661456825890939551097325111683630136491773998270335929086715795240804434674460815014935670797643414504874623222819486637531471619601887285135327864720305267985135823043686245058697642013868630617578511336941408319702458574049034594966666407520139372252618928262072839096413113063913950949839504914748242624790023136583460461759612258372036918557919340083696700735609972787802170845611730519021028182380688056564279202640480874797313489241176349081317292084130636678236598421809148775966180777828597158706880443814957510137788803155541722260990515143885570699058138652455708461277337823224479037105659363245737632215924474284089574810218500806524438697944602703340403047109882564987088675435281315894869269677695981285876366859325170878883691312463287649801298157977939085019623142552678282453559248249092741301034968490817608064558444894116276990610413486230661222422228633884524933713000438690217881818454813358277124404920382897074048759269293052345330108896551540975760994570012473230746770315430163180110365048)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [766338758946254534800801491594083686134889934308548678,15659892200618332888075442234728520,10750206122528836865173670641527719105003921559,6277823168044891119574753969966434333236582765202588869111,47200642381771644265947864164849969108041096247817890173865117110402297412074865649200397514696284524927978185215]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 28412675909918568259891610562026422566845950099442365849438451272557873922861690330814396221959948517826270419862426412853719604681806634825465304503998381438823892547371833990888887897910313668377069113597475595133986303621866186628791611057814898171254435669481046004637780582031787710140621228810768110395553336300713112712328139527838171916835035941058833440898058153287736196603280352023528801620049586966839140335929795945549040866291391732866142104752040768918656028639814465318041568953009489600182928428768929055009077699130179139979974975272898199129041420473166445728976875118404221486563957362951778746796870992377816223952901683331528949434255685765246784062461510660493988463939162564799150093709171976440743006732462719393584201880508268187374909772223458240821932780551239143504085251886968568143024926724705128750597163182257919419051652935655698724760372553272139553863153908530950274857081176633472791566861642703646479910031247221114890256635483486933650111526181194962340844073529094583851591758215235180210020139506746465033755459455402611399815876145293261186145829772189614087914322286044079891312337854784099205284765882023396774488641970274577496565991991679126002550653224986923908778215043686477230498328981878353175549109600216228120503932544894967398838094707504049251647670795890511443768399795112089485046184285292677926559852704428570439101638836443178848586490515310828218330654911430602419523851584272498016028817691230923695736431895583880418260925776138366460627939576215189323339184856740522041689151167869976770000965255416180429139978660655574489913949475768341170354426296944313285160064098709889563266977123034435989273248905518907469380525228773566363370541798005983610725433759472010349827727377929158071461901160179270717752134815495744199711778457469043877606547492197749992752677151680810863404927781661281665796711688667418720139971078959952204753074648497346437963173759300436549530767086375513287754246255077715532189774477674627280529464739238001821370939572814577861965425825402405052226647903255131027155525745435291070308392949517834900759417354645381985776117402843313919880171061395111235134018483262763064657239983250744826126646456448752249714525548928893903933396284066846932631174219940959443132294678531897524334736775834934481526962376093986732644569685966331479240036384161708985383812878810703667579370603098627646467911307579316674202913107173972728037689869145986319041704516051380285472302603372588262391737630817144019575724055867301101176463924811019253994055823165303666722536670129705337333252224525277830869867199614742350604728447330151773086147957908015221666349876859466368497563655941338107295927012185207298560247273083574711816090204079937145747900339335391059193501557799221533474506434198388092247196336084428341827286132303801364083438955199598432108055427096584937888)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [160191203484556350753141254933267751480,618771585400389436901155434912266017609941148667999130858029261373,93546141175434701734834467386347820804771098698430,231610794210491506368273972379843820130932408722642806551904695808311765377735,377250230859136385934261711845977453969979043655133165242723311415834223715018,38772015054234786629683601366116060296390888591158861564682959,51428270575842469071084462179676291812708758881404186359276281,2268179401676156648467712320263,28272990816390571408730400102433240961156863524120860760328349415040000876,276875449727126210991498093,276875744929074585868608367,233350577761484703129805680,154872425232500838457456273921626481521,252572549191592286850976845756143903605,3723869934872201469844639753078,340167534774928725387124614559383565658871410494419798786403288954703602557827,28272990806517544064803163849503425865813247291905498263742260400859259842,3763488853013203726672420578243,13738309959871053131176156718894502260033332167,28272990806517544334534352759572972055311898513777010337769131694331929596,2069074322977712203740831099033395656008703]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 50428010896113714729405269898595664390811682098361107329624936217988455638672418424225806828011192838000311424657447509256123755484077712945598559139023266871407274709407650891474528576697714311931391144568225543441765730516480030365052000788858725417595158515095715064708675307425657636575185350428127917518859708439615946806594370989540232745169239384382729475373032684910167889966663316689962290628999759072934620041818102737038961655574821418209669701305989541870975579818819616323233577295343143113759938721199279062590581199009699246418404334237105847568538338908266510524191457605459910672361601079012637526013244006250608597168389269503978902831193144394310596313883556768668335216312901249079960830149053213540416856378185329237168953214989185294045289390783799269909879197157950392380783466912302891115509041955361593397298555754665078815094724522610032538969223444909140666409832143719962386365276669543433039195232394189461081562995465957219479405898486153190049357255351597574530604765059573184116093867134229656068080964578216951393980748812082278229542755674397823854155478881563459894737296374803842642738607595172154693829691614343407700035856021956026639057781859253110645456930126851824454681813631610825427840191686364969446072782624780779627305396727286469796323212012573341058059037431688510469667234136761644357982434326138916111095598925796423963770371373346485790685975615319088892768641332791696858771913017085003889580652089430336576326974028950436258336177756313084893976200037021656999519494513676374089632236575573447916925316282989965790481117554586036270104915707061686666253454827269240133543820791379122860010022102421614558546281028499910851946132686121869803752149117382160106276721204723197029753536193789697906236981732445264265386635478835191844994107229972883613180596122564958553805764353276259043167361072168706628440301589334042520633573259317654918237462794368441291852683503032440684150581058565069433347601403336015203189974336911733646554394434210809168638717338148971190391388013311523431576294718851177113062951170494250286280391628134965262089623011478190137401299331366311157063552809918334550807825380227581575243637811896906472092591625542663350035261073931751468189229803555882855498902917473629008479486746943339948994137339023958260811447824506381361342782304891892711997423167584465101991918932155567790457604448128608292026890320612235986120034285033776212142264368285247993515321977730272453755157350648091440091543972736316099509456446269128026955942190779288240907275242510400472130330265469539632606820554483332091578426076783074408683299409084123935297648218741482795229582879872298487799098221531638019094046268964525511694858244659245954654018215924976694139826839052196828509772249228600027280024361641227146982127103902967139828866822067296037759571336639061449660165315880150890658777902549257159288)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [93544713905961930206521811260604438140029204997486,153191100055304266384025329263376997369353737053405116860301117694170147841205168662324611,51428270743478168686819464998856722348651240231807672196048267,460792704320681152433880120313085388023790840204923920600095565211,28272950358366003109038098984423580338622843840206204168544068666244703743]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1283850384909184719007518444583511537612419780768429314943488354810657957443734633954343554297715741257576158678868291781703555033278429845088944582883545245225248550502758147863622850294955682791018296093632043958871101974158909351890467592635735705522312044985708450205276111076676086531612670335683679986992627284132036705605560402558817849356320983649484138524217706198490066407337832815748921271493415697071591229683035601130276069517675922918764456124036133943003738048009713540964094582330298491946118572283463551572051299683068304858614163494323628519036418182441974252250996476082061998234825792679194494188125408954999742121517520768419454504350980219539545852279217705981090634714667638542395050087720456599870723387749565737527697135733478231512792192306918911324901045499464237792784409260056592283554636622227669838444574823441803207860807397670995520591877881152564510784884987092217162905404409276849461740367687446449575850804371760601440697414767709243214304934734015547037898986022059653962083809317838921116531687898279314715349119165301769324558888227997115991757284261961550380160353137827198210433690023375455918854483672548434810034744334667604193301680903149690474860218200587273500357458661086563245743358870680101819410348686016884277899950708617071200528029119143814805668135166056730093010766109397595265497088811318476151612152988552261267228500252974906027828770671444848393252952990762193270759343318969836930452438447797713484092537112741214538076519787622711580597587492321029907440092548823874720722293723539882312942328075440469395325600215106481102422854764750966297789126455973030561857570590036758322203214841478886055357049392841314074618435178802950500945131088648871897544484698171534330910332535028531312209987399111179199629569914408896825692784656518506574684146395235330816769112832617823044208929876841841458024170376777030431810409248887162216055375904755934917547507422527480325640092303168098297729193201860512655263476673153892551301982542782330170843887857696474274881635738245222006544430072185152425010655590258625636996879639353127703255362362579028516185096386535815068783076061258639307568145797658240206146401086739051184934248441742028508019985470090053407608793498234769688616955984569294170428459235694401336178894038751701428362077476742917554895007798843056712691391925316187977815867451755368196800085741778775793546598898876998930885080830753678089271102822494114669356505389699261749968920405407256093451997268376927831256664130712371864085486189674576885909517051923456335012942908025482461324064850164299551949191892756710486812263823802950460766008321847486511195821347158627844267544699474883852746560161173233308597859039800465049083459751244785755142496775625389835904759434262150362785566458012794435222897093)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1393924860745101127125057337664342158780121]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 218 s11 9728 (Replay.Compact.unpack 218 9728 535707190866789060961651501420929778264185802023959662989268550622602921889050326034180564309209413073078223066287727404469995488420212407066918170313710006578811743801905216376565296370697665956916296516497530753122911829092412119883318703851846904657143103381182528509094216695240460755464585103794553740719631794243587546561337843005090117109401789764398972098303653431967105832756032053170215971381043608191999807937541608821141146713496629509725443230182285615776242039979030635538303195755939328990172677220288040859396097476507923963486643702381805065864176281854624785415380035347483830151594851649911816124907039007768178018077381606511788612154017679230365888846587179343741648439173995379694207607261986788928344120833706546710411710999296536058454983877654840577816494560579054777678154900438643043604362309421595728899163100673845224269106679014960160052446848923699539082108533866218917439821295954229011249838411153518495335899477413600981186409858287352278497098937876408903416752506784534282263171218462689976244730810805838025724515463535724913165157789252123476523183864868424295188965409311241973280137678227358478832511686523100243703667161403209162606344047352)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195437020166249654055335600348100830455214353635980562608947200 := by
  have h := step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))) 9945
  rw [show get s12 9945 = 115792089237316195437020166249654055335600348100830455214353635980562608947200 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have bit8 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195437020166249654055335600348100830455214353635980562608947200 : Nat).testBit i → i=41 ∨ i=44 ∨ i=53 ∨ i=157 ∨ i=168 ∨ i=183 ∨ i=186 ∨ i=189 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195437020166249654055335600348100830455214353635980562608947200 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195437020166249654055335600348100830455214353635980562608947200 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195437020166249654055335600348100830455214353635980562608947200 : Nat).testBit i.val → i.val=41 ∨ i.val=44 ∨ i.val=53 ∨ i.val=157 ∨ i.val=168 ∨ i.val=183 ∨ i.val=186 ∨ i.val=189 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
