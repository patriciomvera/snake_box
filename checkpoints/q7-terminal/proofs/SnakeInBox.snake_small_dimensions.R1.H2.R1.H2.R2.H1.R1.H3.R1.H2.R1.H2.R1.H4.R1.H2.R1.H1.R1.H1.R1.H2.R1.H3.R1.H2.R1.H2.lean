import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275109379))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 2348965891) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883)))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 7147429601283)))))) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 37933755179011)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 7231862348606289805445)))) (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 109410601984131)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (.fork (leaf 13745036271621) (leaf 40133852209157)) (.fork (leaf 40133852274697) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404))))) (.fork (.fork (.fork (leaf 79791760605869320014209030) (leaf 84122371432581)) (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 7379454313395251101828)))) (.fork (.fork (leaf 7379454317793297612932) (leaf 7379454317793767399558)) (.fork (leaf 41232558546947) (.fork (leaf 41232692764675) (leaf 41233498071043)))))) (.fork (.fork (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827)))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 24740957888517))))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552835717) (leaf 6346382602072256233604)) (.fork (leaf 7526974222789667537028) (.fork (leaf 7527046286980976582794) (leaf 7527046286980775231620)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 25840603766799)) (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044522893318))) (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (.fork (leaf 7600842271574514024582) (leaf 1187857))))) (.fork (.fork (.fork (leaf 18143082831885) (leaf 82208726765350394861289480)) (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429036952849072140) (leaf 114909770817679)))) (.fork (.fork (leaf 114908697043081) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (.fork (leaf 12645793161219) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (leaf 82814444134824463330082835)) (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 116008477155459))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416425328771)) (.fork (leaf 116008611373187) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 15944596496403) (.fork (leaf 29138736029715) (leaf 29139004465171)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46731190509587) (leaf 46732801122323)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 117108257235091))))) (.fork (.fork (.fork (leaf 6641530511650192507012) (leaf 7822230220957885309074)) (.fork (leaf 7822230220957683957892) (.fork (leaf 7822230220957885309060) (leaf 1237015)))) (.fork (.fork (leaf 30238247673875) (leaf 30238650343447)) (.fork (leaf 47832447000599) (.fork (leaf 30238650327059) (leaf 47832447049751)))))) (.fork (.fork (.fork (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301523) (.fork (leaf 118207768879251) (leaf 118208171548823)))) (.fork (.fork (leaf 118208171532435) (leaf 6715326495144419672198)) (.fork (leaf 7896026202252887867526) (.fork (leaf 7896026205551422750854) (leaf 1253401))))) (.fork (.fork (.fork (leaf 18143619768341) (leaf 13745439023113)) (.fork (leaf 48929945346069) (.fork (leaf 18143619768329) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 101715094462601) (leaf 119309428007063)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101715094446217) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596))) (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (.fork (leaf 1269787) (leaf 17044376608787))))) (.fork (.fork (.fork (leaf 32437673631771) (leaf 50029859676187)) (.fork (leaf 32437539397651) (.fork (leaf 50029725442067) (leaf 50031738724379)))) (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 85232590957989897410068490) (.fork (leaf 102815008776339) (leaf 120407194820755)))))) (.fork (.fork (.fork (.fork (leaf 120409073901723) (leaf 6862900449933387776138)) (.fork (leaf 8043492070650799079562) (.fork (leaf 8043618171440365453450) (leaf 18143888236565)))) (.fork (.fork (leaf 51129237069845) (leaf 51129237020685)) (.fork (leaf 85835946946058649289785356) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076))))) (.fork (.fork (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 18144022454287)))) (.fork (.fork (leaf 34636831121435) (leaf 52228882915351)) (.fork (leaf 86440483642843358226989070) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 122606218076311)) (.fork (leaf 122606218076303) (.fork (leaf 122606218043535) (leaf 122608365592727)))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104918) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))))) (.fork (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 18144022470681) (.fork (leaf 18144022470673) (leaf 53328528793629)))) (.fork (.fork (leaf 18144022437905) (leaf 53328528793625)) (.fork (leaf 18143888220177) (.fork (leaf 53328528777241) (leaf 53328528777233)))))) (.fork (.fork (.fork (.fork (leaf 53328528744465) (leaf 88521357598865)) (.fork (leaf 106113677910169) (.fork (leaf 123705863954585) (leaf 106113677910161)))) (.fork (.fork (leaf 123705863954577) (leaf 123708011454623)) (.fork (leaf 106113677861009) (.fork (leaf 123705863905425) (leaf 123708011454617))))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 8264866511433774596240)) (.fork (leaf 21442960056323) (.fork (leaf 23641983311875) (leaf 54428308889603)))) (.fork (.fork (leaf 23642117529603) (leaf 87650737709102135901454371)) (.fork (leaf 91820295217283) (.fork (leaf 94019318472835) (leaf 98417364983939)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94019452690563) (leaf 124806046703747)) (.fork (leaf 1351717) (leaf 29140078338083))) (.fork (.fork (leaf 55528894275619) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 55528894275589) (leaf 88255274378863047984037892))))) (.fork (.fork (.fork (leaf 125905692565667) (leaf 125905692565637)) (.fork (leaf 6641602578041397330052) (.fork (leaf 8412526040113757855906) (leaf 8412526037914533249156)))) (.fork (.fork (leaf 8412526040113757855876) (leaf 1368103)) (.fork (leaf 30239724199971) (.fork (leaf 56628540137507) (leaf 56628540203047)))))) (.fork (.fork (.fork (.fork (leaf 88859811084653856798556166) (leaf 127005338427555)) (.fork (leaf 6715398561535624495238) (.fork (leaf 8486322021408760414342) (leaf 8486322024707362447494)))) (.fork (.fork (leaf 1400875) (leaf 25841543503907)) (.fork (leaf 32438747504683) (.fork (leaf 32438613270563) (leaf 58827831877675))))) (.fork (.fork (.fork (leaf 32438747488291) (leaf 58827831894059)) (.fork (leaf 90068884478223274941366282) (.fork (leaf 102816082665643) (leaf 129204361732267)))) (.fork (.fork (leaf 102816082649251) (leaf 129204361715875)) (.fork (leaf 129205167055019) (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)) (.fork (leaf 1417261) (.fork (leaf 26941055131685) (leaf 26941055131661)))) (.fork (.fork (leaf 59926403964965) (leaf 59926403964941)) (.fork (leaf 26941055082509) (.fork (leaf 59926403915789) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301)))) (.fork (.fork (leaf 103915728511141) (leaf 130304812916909)) (.fork (leaf 130304812884133) (.fork (leaf 130304812884109) (leaf 8707655931444491223180)))))) (.fork (.fork (.fork (.fork (leaf 1433647) (leaf 25841409253391)) (.fork (leaf 61026049810471) (.fork (leaf 61026049810447) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 131403519221931)) (.fork (leaf 131404458762415) (.fork (leaf 131403384971407) (leaf 131404458745999))))) (.fork (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781442908838841073806) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)))) (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 62125695672337)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 106114751783057))) (.fork (.fork (leaf 132504104607919) (leaf 132503030849681)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))))) (.fork (.fork (.fork (leaf 132504104607889) (leaf 63225610018867)) (.fork (leaf 63225878454323) (.fork (leaf 63225475784739) (leaf 63225475784723)))) (.fork (.fork (leaf 63225878470707) (leaf 63225610002467)) (.fork (leaf 63225878437923) (.fork (leaf 63225878437907) (leaf 133603213598883)))))) (.fork (.fork (.fork (.fork (leaf 133603213598867) (leaf 6863008549520194945170)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))))) (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 1515577)))) (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 66524279136281) (.fork (leaf 66524279119897) (leaf 136902151184537)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9150418326558640242840) (leaf 1531963)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (.fork (leaf 103916399583387) (leaf 9224227823600260169882))))) (.fork (.fork (.fork (leaf 1548349) (leaf 35738222026805)) (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 33539064504349)))) (.fork (.fork (leaf 68723570860085) (leaf 33539064438813)) (.fork (leaf 68723570860077) (.fork (leaf 68723570860061) (leaf 35738221977645)))))) (.fork (.fork (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570810909) (.fork (leaf 68723570745373) (leaf 106115557187757)))) (.fork (.fork (leaf 139101174472891) (leaf 139101174472877)) (.fork (leaf 9298010295745849426076) (.fork (leaf 1564735) (leaf 35738356244527))))) (.fork (.fork (.fork (leaf 34638576148527) (leaf 34638576148511)) (.fork (leaf 69823216705591) (.fork (leaf 34638576082975) (leaf 69823216705583)))) (.fork (.fork (leaf 69823216705567) (leaf 34638307647519)) (.fork (leaf 69823216672815) (.fork (leaf 69823216672799) (leaf 69823216607263)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106115691405487) (leaf 106115691405471)) (.fork (leaf 140200686117051) (leaf 106115691307167))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 105015911243935) (.fork (leaf 140200551866543) (leaf 140200551866527))))) (.fork (.fork (.fork (leaf 140200551768223) (leaf 9371806279240076607646)) (.fork (leaf 1581121) (.fork (leaf 96716463925156082222497824) (leaf 106115691421881)))) (.fork (.fork (leaf 106115691421857) (leaf 106115691389105)) (.fork (leaf 106115557171377) (.fork (leaf 106115557171361) (leaf 9445602264933327044768)))))) (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 55531042086981)))) (.fork (.fork (leaf 46734412128261) (leaf 55531042021381)) (.fork (leaf 97926681115943860034904130) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380))))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 125908377215173) (.fork (leaf 125908377247941) (leaf 125908377182341)))) (.fork (.fork (leaf 8412670172896167502018) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (.fork (leaf 8412670170696942895236) (leaf 70)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 198) (leaf 5839069255)) (.fork (leaf 6912811079) (.fork (leaf 4899528711) (leaf 6912925767)))) (.fork (.fork (leaf 5839052807) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (.fork (leaf 14430052551) (leaf 15503794375))))) (.fork (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 1646665)))) (.fork (.fork (leaf 48933166964805) (leaf 57729259987013)) (.fork (leaf 40136939708425) (.fork (leaf 48933703852103) (leaf 44535120453641)))))) (.fork (.fork (.fork (.fork (leaf 57730333745223) (leaf 48933166964745)) (.fork (leaf 57729259986953) (.fork (leaf 114912455614661) (leaf 119310502125765)))) (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 119311039013063) (.fork (leaf 128107132035271) (leaf 114912455614601))))) (.fork (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (.fork (leaf 8560262142083443753096) (leaf 74)))) (.fork (.fork (leaf 202) (leaf 6107537483)) (.fork (leaf 817072465783336024931681452042) (.fork (leaf 14698520779) (leaf 15772262603)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13758980235) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (.fork (leaf 70730204155725631133859978) (leaf 1679437)) (.fork (leaf 51132727140427) (.fork (leaf 51132458688581) (leaf 59928551710789))))) (.fork (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 114912724082885) (.fork (leaf 121510062301387) (leaf 130306155323595)))) (.fork (.fork (leaf 114912724082829) (leaf 121509793849541)) (.fork (leaf 130305886871749) (.fork (leaf 130306960629963) (leaf 121509793849485)))))) (.fork (.fork (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 44535523139655) (.fork (leaf 52232104534087) (leaf 61028197556295)))) (.fork (.fork (leaf 43435743043599) (leaf 1712209)) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721))))) (.fork (.fork (.fork (leaf 101553310987325458780586000) (leaf 123709085556937)) (.fork (leaf 132505178579145) (.fork (leaf 132506252353741) (leaf 123709085556881)))) (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)) (.fork (leaf 8855378520966094717072) (.fork (leaf 1728595) (leaf 63227757764691)))) (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 102157552558725185994768402) (.fork (leaf 133605092925651) (leaf 133605361361107))))) (.fork (.fork (.fork (leaf 133604958691475) (leaf 133605092909203)) (.fork (leaf 133605361344659) (.fork (leaf 8043744303020015894674) (leaf 1744981)))) (.fork (.fork (leaf 48933972369429) (leaf 51132995624981)) (.fork (leaf 51133264076869) (.fork (leaf 51133264076821) (leaf 102762089264516544363790356)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 119311307530437) (leaf 119311307530389)))) (.fork (.fork (leaf 121510330785989) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))))) (.fork (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (.fork (leaf 52232775721031) (leaf 48934106488855)))) (.fork (.fork (leaf 52232641372183) (leaf 119311441748167)) (.fork (leaf 122610110881991) (.fork (leaf 135804250415303) (leaf 119311441649815)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122609976631495) (leaf 118211661586583)) (.fork (leaf 122609976533143) (leaf 135804116066455))) (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 53332287348821) (.fork (leaf 66526426882133) (leaf 48934106603545))))) (.fork (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 66526426882073) (.fork (leaf 53332287332425) (leaf 66526963769429)))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526963769417)))))) (.fork (.fork (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584074776)))) (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 136904298930391) (leaf 123709622509721))))) (.fork (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697)))) (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136903761928345) (leaf 8265118743802991411352)) (.fork (leaf 9150593986187843240088) (.fork (leaf 9150562459341049888920) (leaf 9150593986187708924056)))) (.fork (.fork (leaf 52233044189259) (leaf 51133398212635)) (.fork (leaf 52232909905995) (.fork (leaf 52232909840411) (leaf 50033349713947))))) (.fork (.fork (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)) (.fork (leaf 121510733439179) (.fork (leaf 121510733373595) (leaf 122610245066955)))) (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 138003407790235) (.fork (leaf 9224371956933029675162) (leaf 1810525)))))) (.fork (.fork (.fork (.fork (leaf 68725987057755) (leaf 53332555816989)) (.fork (leaf 68725718605909) (.fork (leaf 51133398294557) (leaf 68725718605853)))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))))) (.fork (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 123709890978005)))) (.fork (.fork (leaf 139103322218715) (leaf 139103053766869)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 139103322218701)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139103053717709) (leaf 8265136760400524181660)) (.fork (leaf 9298167940976811344028) (leaf 9298154428528259072156))) (.fork (.fork (leaf 9298167940976408625308) (leaf 1826911)) (.fork (leaf 69825498701915) (.fork (leaf 69825498701911) (leaf 69825498701855))))) (.fork (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105785658228184424664186958) (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982)))) (.fork (.fork (leaf 123710025195735) (leaf 140202833862875)) (.fork (leaf 123710025195679) (.fork (leaf 140202833862871) (leaf 123710025162911)))))) (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699612375)) (.fork (leaf 140202699612319) (.fork (leaf 140202699579551) (leaf 9371954918371161194702)))) (.fork (.fork (leaf 8265145767599913156766) (leaf 9371950412022486253726)) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051105))))) (.fork (.fork (.fork (leaf 70925010329689) (leaf 70925010313305)) (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 123710025212113) (.fork (leaf 123710025212065) (leaf 123710025179345)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123710025179297) (leaf 123709890961617)) (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392))) (.fork (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)) (.fork (leaf 9445746397715736690848) (.fork (leaf 9445746396616225063072) (leaf 63228831637603))))) (.fork (.fork (.fork (leaf 63229100073059) (leaf 63228697403427)) (.fork (leaf 106993846205060452603936802) (.fork (leaf 133606166798563) (leaf 133606435234019)))) (.fork (.fork (leaf 133606032564387) (leaf 133606435250403)) (.fork (leaf 133606166782115) (.fork (leaf 133606435217571) (leaf 8634112179769926238370)))))) (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 59930430971973) (leaf 59930430971941)))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678058756990325784612) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 125909316706469) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (.fork (leaf 61029942616135) (leaf 57731273252903)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 56631493189671) (leaf 61029808136231)) (.fork (leaf 65427854647335) (leaf 108203214782563847118798886))) (.fork (.fork (leaf 131407277777095) (leaf 128108608413863)) (.fork (leaf 131407143526599) (.fork (leaf 135805726941383) (leaf 131407143297191))))) (.fork (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 62129454243941) (.fork (leaf 66527500755045) (leaf 66528037642343)))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66527500738633) (.fork (leaf 66528037642313) (leaf 108807456308923179341512744)))))) (.fork (.fork (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 136905372803303) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (leaf 136904835899593) (leaf 136905372803273)) (.fork (leaf 8855486620552901755048) (.fork (leaf 9150634525732254580904) (leaf 9150666052579047833768))))) (.fork (.fork (.fork (leaf 59930564976683) (leaf 61030076604459)) (.fork (leaf 109412288176133265261609002) (.fork (leaf 131407546245323) (leaf 138004616011979)))) (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 138004750229707) (.fork (leaf 131407411765419) (leaf 9224444023324234498218)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 68727060930667)) (.fork (leaf 62129722712109) (.fork (leaf 68726792478821) (leaf 59930565189677)))) (.fork (.fork (leaf 68726792478765) (leaf 68727060930661)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792429645)) (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (leaf 110016382146554406048989228) (leaf 132507057873125)) (.fork (leaf 139104396091627) (.fork (leaf 132507057873069) (leaf 139104127639781)))))) (.fork (.fork (.fork (.fork (leaf 130307900350637) (leaf 139104396091621)) (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597)))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 9298240007368016167116))))) (.fork (.fork (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)) (.fork (leaf 9298226494919463764140) (.fork (leaf 1957999) (leaf 69826572574827)))) (.fork (.fork (leaf 69826572574823) (leaf 69826572574767)) (.fork (leaf 69826438324271) (.fork (leaf 69826438291503) (leaf 110621361578709332567834702)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 110620845065368920025317422) (leaf 132507192090855)) (.fork (leaf 140203907735787) (leaf 132507192090799))) (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (.fork (leaf 140203773485287) (leaf 140203773485231))))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 8855513644349823500462)) (.fork (leaf 9372022478413690945710) (.fork (leaf 1974385) (leaf 62129856946281)))) (.fork (.fork (leaf 62129856913457) (leaf 70926084186217)) (.fork (leaf 70926084153393) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 132507192107241) (leaf 132507192107217)))) (.fork (.fork (leaf 132507192074449) (leaf 132507192074417)) (.fork (leaf 132507191877809) (.fork (leaf 132507057856721) (leaf 9445818464107210014928))))) (.fork (.fork (.fork (leaf 9445818464107210014896) (leaf 9445818464107209818288)) (.fork (leaf 9445818464106941382832) (.fork (leaf 9445818463007429755056) (leaf 114)))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (.fork (leaf 7852679267) (leaf 7852679251)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (.fork (leaf 7986896979) (leaf 7986896947)))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (.fork (leaf 7718330419) (leaf 7718199347))))) (.fork (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547)))) (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243)))))) (.fork (.fork (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (.fork (leaf 16309313747) (leaf 16309182643)))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 66528306159701))))) (.fork (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (.fork (leaf 68727329415221) (leaf 64329148571701)))) (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (.fork (leaf 136905641320661) (leaf 139104664576229)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104664576213) (leaf 134706483732693)) (.fork (leaf 2023543) (leaf 69827109511283))) (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 66528440377399) (.fork (leaf 69826975260775) (leaf 69826975260759))))) (.fork (.fork (.fork (leaf 69826975260727) (leaf 65428660215863)) (.fork (leaf 65428660084791) (.fork (leaf 140204444672243) (leaf 136905775538407)))) (.fork (.fork (leaf 136905775538391) (leaf 140204310421735)) (.fork (leaf 140204310421719) (.fork (leaf 2039929) (leaf 113643749955258445950943320)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 136905775325369) (leaf 136905641238745)) (.fork (leaf 136904835801273) (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888))))) (.fork (.fork (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)) (.fork (leaf 9445854497302006923448) (.fork (leaf 9445854496202495295672) (leaf 2056315)))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 69827243696235)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 67627683504187) (.fork (leaf 67627683373115) (leaf 140204713140467)))) (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 140204578857195) (.fork (leaf 140204578857179) (leaf 140204578857147))))) (.fork (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 2072701) (.fork (leaf 70926889492573) (leaf 114852675792889672658419804)))) (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)))))) (.fork (.fork (.fork (.fork (leaf 139105067049149) (leaf 139104127525053)) (.fork (leaf 9445872513900345131228) (.fork (leaf 2089087) (leaf 115457138711704186634747998)))) (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718))))) (.fork (.fork (.fork (leaf 140204310388959) (leaf 140203773386943)) (.fork (leaf 9445881521099734106334) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)))) (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841377)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023743073) (leaf 70926889590897))) (.fork (.fork (leaf 70926889590881) (leaf 70926889525345)) (.fork (leaf 70926621089889) (.fork (leaf 116061638510497148122693696) (leaf 3162371))))) (.fork (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3219847) (.fork (leaf 3227907) (leaf 3252619)))) (.fork (.fork (leaf 3260675) (leaf 3285391)) (.fork (leaf 3293443) (.fork (leaf 3326211) (leaf 3350935)))))) (.fork (.fork (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3457285) (.fork (leaf 3482023) (leaf 3490053)))) (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3178761) (.fork (leaf 3227913) (leaf 3211535))))) (.fork (.fork (.fork (leaf 3244303) (leaf 3375377)) (.fork (leaf 3408145) (.fork (leaf 3457297) (leaf 3490065)))) (.fork (.fork (leaf 3358995) (leaf 3490067)) (.fork (leaf 3211543) (.fork (leaf 3227927) (leaf 3277079)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3326231) (leaf 3375385)) (.fork (leaf 3408153) (leaf 3424537))) (.fork (.fork (leaf 3490073) (leaf 3244315)) (.fork (leaf 3375389) (.fork (leaf 3440925) (leaf 3473693))))) (.fork (.fork (.fork (leaf 3490077) (leaf 3522845)) (.fork (leaf 3359007) (.fork (leaf 3408159) (leaf 3440927)))) (.fork (.fork (leaf 3490079) (leaf 3359011)) (.fork (leaf 3178789) (.fork (leaf 3211559) (leaf 3227943)))))) (.fork (.fork (.fork (.fork (leaf 3309863) (leaf 3326247)) (.fork (leaf 3195179) (.fork (leaf 3244331) (leaf 3326251)))) (.fork (.fork (leaf 3375405) (leaf 3391789)) (.fork (leaf 3440941) (.fork (leaf 3457325) (leaf 3506477))))) (.fork (.fork (.fork (leaf 3440943) (leaf 3457327)) (.fork (leaf 3375413) (.fork (leaf 3391797) (leaf 3424565)))) (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3522869) (.fork (leaf 3359031) (leaf 3408183)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3424567) (leaf 3473719)) (.fork (leaf 3506487) (leaf 3522871))) (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (.fork (leaf 3473723) (leaf 3506491))))) (.fork (.fork (.fork (leaf 3522875) (leaf 3350935)) (.fork (leaf 3408193) (.fork (leaf 3547567) (leaf 3178821)))) (.fork (.fork (leaf 3195205) (leaf 3227973)) (.fork (leaf 3342661) (.fork (leaf 3162439) (leaf 3211591)))))) (.fork (.fork (.fork (.fork (leaf 3227975) (leaf 3260743)) (.fork (leaf 3293511) (.fork (leaf 3342663) (leaf 3162443)))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (.fork (leaf 3293515) (leaf 3342667))))) (.fork (.fork (.fork (leaf 3342673) (leaf 3195219)) (.fork (leaf 3342675) (.fork (leaf 3391829) (leaf 3424597)))) (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3178841) (.fork (leaf 3277145) (leaf 3359067)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3277151) (.fork (leaf 3293535) (leaf 3318163)))) (.fork (.fork (leaf 3342687) (leaf 3375457)) (.fork (leaf 3408225) (.fork (leaf 3440993) (leaf 3490145))))) (.fork (.fork (.fork (leaf 3514795) (leaf 3195235)) (.fork (leaf 3424613) (.fork (leaf 3457381) (leaf 3539301)))) (.fork (.fork (leaf 3457383) (leaf 3178857)) (.fork (leaf 3309929) (.fork (leaf 3359083) (leaf 3309933)))))) (.fork (.fork (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3285391) (.fork (leaf 3309935) (leaf 3375473)))) (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3391859))))) (.fork (.fork (.fork (leaf 3424627) (leaf 3539315)) (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249)))) (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3506553) (.fork (leaf 3539321) (leaf 3187075)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479))) (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (.fork (leaf 3539325) (leaf 3359103))))) (.fork (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (.fork (leaf 3473791) (leaf 3506559)))) (.fork (.fork (leaf 3178881) (leaf 3309953)) (.fork (leaf 67) (.fork (leaf 195) (leaf 1138823)))))) (.fork (.fork (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10604306462) (.fork (leaf 11274616839) (leaf 11275395112)))) (.fork (.fork (leaf 11678048302) (leaf 12214255623)) (.fork (leaf 12214919222) (.fork (leaf 12483354682) (leaf 14227767303))))) (.fork (.fork (.fork (leaf 14228185172) (leaf 15033491552)) (.fork (leaf 15301927012) (.fork (leaf 16107044871) (leaf 16107233392)))) (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 17046683655) (.fork (leaf 17046757502) (leaf 10200743947)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 10604339230)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11678081070)))) (.fork (.fork (leaf 12214951990) (leaf 12483387450)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 15033524320))))) (.fork (.fork (.fork (leaf 15301959780) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 16912572540) (leaf 17046790270)) (.fork (leaf 83572547584016) (.fork (leaf 86871082516496) (leaf 92368640737296)))))) (.fork (.fork (.fork (.fork (leaf 100065222246416) (leaf 102264245534736)) (.fork (leaf 116557896908816) (.fork (leaf 123154966773776) (leaf 125353990062096)))) (.fork (.fork (leaf 131951059927056) (leaf 136349106503696)) (.fork (leaf 138548129792016) (.fork (leaf 139647641436176) (leaf 86871619387416))))) (.fork (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 100065759117336) (leaf 102264782405656)))) (.fork (.fork (leaf 10201194520) (leaf 116558433779736)) (.fork (leaf 123155503644696) (.fork (leaf 125354526933016) (leaf 131951596797976)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (leaf 92369580261406))) (.fork (.fork (leaf 100066161770526) (leaf 102265185058846)) (.fork (leaf 116558836432926) (.fork (leaf 123155906297886) (leaf 131951999451166))))) (.fork (.fork (.fork (leaf 136350046027806) (leaf 138549069316126)) (.fork (leaf 139648580960286) (.fork (leaf 94569274638376) (leaf 95668786282536)))) (.fork (.fork (leaf 100066832859176) (leaf 102265856147496)) (.fork (leaf 11274936360) (.fork (leaf 13892911144) (leaf 116559507521576)))))) (.fork (.fork (.fork (.fork (leaf 123156577386536) (leaf 125355600674856)) (.fork (leaf 131952670539816) (.fork (leaf 136350717116456) (leaf 138549740404776)))) (.fork (.fork (leaf 139649252048936) (leaf 116559775957036)) (.fork (leaf 125355869110316) (.fork (leaf 131952938975276) (leaf 136350985551916))))) (.fork (.fork (.fork (leaf 138550008840236) (leaf 100067235512366)) (.fork (leaf 116559910174766) (.fork (leaf 123156980039726) (leaf 125356003328046)))) (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 138550143057966) (.fork (leaf 139649654702126) (leaf 102266795671606)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12214460470) (leaf 116560447045686)) (.fork (leaf 123157516910646) (.fork (leaf 125356540198966) (leaf 131953610063926)))) (.fork (.fork (leaf 136351656640566) (leaf 138550679928886)) (.fork (leaf 139650191573046) (.fork (leaf 116560715481146) (leaf 123157785346106))))) (.fork (.fork (.fork (leaf 125356808634426) (leaf 131953878499386)) (.fork (leaf 136351925076026) (.fork (leaf 138550948364346) (leaf 139650460008506)))) (.fork (.fork (leaf 14227767375) (leaf 16107044943)) (.fork (leaf 16643981391) (.fork (leaf 17046683727) (leaf 123159530176596)))))) (.fork (.fork (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 139652204838996)))) (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376))))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.upC 0 0 [8, 16] (by decide)),⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 33] (by decide)),⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 7, 11] (by decide)),(m.upC 3 0 [1, 11, 35] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 35] (by decide)),⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 13] (by decide))⟩,⟨(m.upC 5 0 [7, 1, 21] (by decide)),⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 7 0 [6, 5, 15] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)),⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 15, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 7 1 [5, 3, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 13] (by decide)),⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 25] (by decide)),⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [13, 25, 41] (by decide)),⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩,⟨⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 26, 42] (by decide)),⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 0 [10, 9, 15] (by decide)),(m.upC 11 0 [10, 9, 3] (by decide))⟩,⟨(m.upC 11 0 [10, 9, 43] (by decide)),⟨(m.upC 11 0 [10, 15, 3] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),⟨(m.upC 11 1 [10, 3, 27] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 11 1 [9, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 0 [13, 8, 28] (by decide)),⟨(m.upC 12 0 [13, 8, 44] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 15, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.upC 13 0 [9, 5, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [15, 12, 10] (by decide)),(m.upC 14 0 [15, 12, 6] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 30] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 46] (by decide)),⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 11] (by decide)),⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 7] (by decide)),⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 31] (by decide)),⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 31] (by decide)),⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [7, 31, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))⟩,⟨(m.upC 16 0 [17, 18, 0] (by decide)),⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [17, 0, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 24, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 49] (by decide)),⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [16, 22, 26] (by decide)),⟨(m.upC 18 0 [16, 26, 50] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)),⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))⟩⟩⟩,⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩,⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),⟨(m.upC 21 0 [20, 23, 17] (by decide)),(m.upC 21 0 [20, 23, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [20, 5, 53] (by decide))⟩,⟨(m.upC 21 0 [23, 17, 5] (by decide)),⟨(m.upC 21 0 [17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [23, 17, 29] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 53] (by decide)),⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [20, 18, 6] (by decide))⟩,⟨(m.upC 22 0 [20, 18, 54] (by decide)),⟨(m.upC 22 0 [20, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 30, 54] (by decide)),⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.upC 22 1 [30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 7] (by decide)),⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 31, 7] (by decide)),⟨(m.upC 23 1 [21, 31, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 16, 56] (by decide)),⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [26, 25, 11] (by decide)),(m.upC 27 0 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 0 [26, 11, 59] (by decide)),⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 1 [31, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 25] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 21] (by decide)),⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 61] (by decide)),⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 13, 61] (by decide)),⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 31, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [28, 31, 61] (by decide)),(m.upC 29 1 [31, 21, 61] (by decide))⟩,⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 62] (by decide)),⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [26, 22, 62] (by decide)),⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [31, 28, 22] (by decide)),(m.upC 30 1 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩,⟨(m.sepC 31 (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.upC 31 1 [30, 29, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 31 1 [30, 29, 15] (by decide)),(m.upC 31 1 [30, 27, 23] (by decide))⟩,⟨(m.upC 31 1 [29, 27, 23] (by decide)),⟨(m.upC 31 1 [29, 27, 15] (by decide)),(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 0 [35, 37, 1] (by decide)),⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 42] (by decide))⟩,⟨(m.upC 34 0 [35, 50] (by decide)),⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 3] (by decide)),⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 51, 3] (by decide)),⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 43] (by decide)),⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 44] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩,⟨(m.upC 37 0 [36, 39, 45] (by decide)),⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 55] (by decide)),⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩,⟨⟨(m.upC 41 0 [40, 43, 9] (by decide)),(m.upC 41 0 [40, 45, 9] (by decide))⟩,⟨(m.upC 41 0 [43, 45, 33] (by decide)),⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 43, 33] (by decide)),(m.upC 41 1 [40, 43, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 47] (by decide)),⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 11] (by decide)),⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 59] (by decide)),⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 59] (by decide)),⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [46, 40, 36] (by decide)),⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 0 [40, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 40, 36] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [36, 60, 12] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 61, 13] (by decide)),⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)),⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [46, 43, 63] (by decide)),(m.upC 47 0 [45, 43, 63] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 39] (by decide)),⟨(m.upC 47 1 [46, 45, 15] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 47 1 [46, 43, 15] (by decide)),(m.upC 47 1 [45, 43, 39] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩,⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)),⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [50, 56, 16] (by decide)),⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 49 (by decide)),(m.upC 49 0 [48, 53, 33] (by decide))⟩,⟨(m.upC 49 0 [48, 53, 17] (by decide)),⟨(m.upC 49 0 [51, 53, 33] (by decide)),(m.upC 49 0 [51, 53, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 50 0 [48, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [58, 34, 18] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 55] (by decide)),⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 60, 36] (by decide)),⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 55, 21] (by decide)),⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [53, 51, 63] (by decide))⟩,⟨(m.upC 55 0 [51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),⟨(m.upC 55 1 [54, 53, 51] (by decide)),(m.upC 55 1 [54, 53, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 1 [54, 51, 39] (by decide)),(m.upC 55 1 [54, 51, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 39, 23] (by decide)),⟨(m.upC 55 1 [53, 51, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 26] (by decide)),⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 42, 26] (by decide)),⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 59 1 [58, 43, 27] (by decide)),(m.upC 59 1 [57, 51, 43] (by decide))⟩,⟨(m.upC 59 1 [51, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),⟨(m.upC 61 0 [63, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 61 1 [60, 45, 29] (by decide)),(m.upC 61 1 [53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 62 1 [58, 54, 46] (by decide)),(m.upC 62 1 [54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),⟨(m.lowC 63 0 [62, 61, 55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 0 4 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 1 3 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 1 4 (by decide))⟩⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 3 0 (by decide)),⟨(m.bitC 3 2 (by decide)),(m.bitC 6 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 7 0 (by decide))⟩,⟨(m.bitC 7 1 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 7 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 8 0 (by decide)),(m.bitC 8 4 (by decide))⟩,⟨(m.bitC 10 1 (by decide)),⟨(m.bitC 10 2 (by decide)),(m.bitC 10 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 10 5 (by decide)),(m.bitC 11 0 (by decide))⟩,⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩⟩,⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 12 2 (by decide))⟩,⟨(m.bitC 13 0 (by decide)),⟨(m.bitC 13 2 (by decide)),(m.bitC 13 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),⟨(m.bitC 14 1 (by decide)),(m.bitC 14 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 14 4 (by decide)),(m.bitC 16 0 (by decide))⟩,⟨(m.bitC 17 0 (by decide)),⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 20 1 (by decide)),⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 21 2 (by decide)),⟨(m.bitC 21 3 (by decide)),(m.bitC 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 22 2 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 26 2 (by decide)),(m.bitC 26 3 (by decide))⟩,⟨(m.bitC 26 4 (by decide)),(m.bitC 26 5 (by decide))⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩,⟨(m.bitC 33 5 (by decide)),⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 39 5 (by decide)),(m.bitC 40 1 (by decide))⟩,⟨(m.bitC 40 5 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩,⟨(m.bitC 43 0 (by decide)),⟨(m.bitC 43 3 (by decide)),(m.bitC 44 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.bitC 46 3 (by decide)),⟨(m.bitC 46 4 (by decide)),(m.conC 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 46 5 (by decide)),(m.bitC 47 0 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),(m.bitC 48 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 50 3 (by decide)),(m.bitC 51 0 (by decide))⟩,⟨(m.bitC 51 4 (by decide)),⟨(m.bitC 52 0 (by decide)),(m.bitC 53 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 54 4 (by decide)),(m.bitC 55 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 56 2 (by decide)),(m.bitC 56 5 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 63 0 (by decide)),(m.bitC 63 4 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩,⟨(m.pairC 2 1 26 0 (by decide)),⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 0 19 0 (by decide)),⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩,⟨(m.pairC 7 0 41 0 (by decide)),⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 26 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩,⟨(m.pairC 19 0 38 0 (by decide)),⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩,⟨(m.pairC 19 0 55 0 (by decide)),⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩,⟨(m.pairC 21 0 49 0 (by decide)),⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩,⟨(m.pairC 26 0 47 0 (by decide)),⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 59 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩,⟨(m.pairC 26 0 62 0 (by decide)),⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩,⟨(m.pairC 28 0 59 0 (by decide)),⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 0 59 0 (by decide)),⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,5100507138,9395474435,9395867652,36243148805,37316890630,39464374279,43759341576,39464439817,43759407114,39464570891,43759538188,43759800333,28589718409231,46181904453648,151735020720145,151736094461970,81369497767955,310099059052564,327691245096981,362875617185814,433244361363479,327692318838808,362876690927641,362878838411290,433247582588955,433251877556252,50583172648991,59379265671200,59379802542113,332092513292322,340888606314531,464033908625444,340889143185445,393665701318694,464034445496359,393666775060520,464035519238185,85771840229418,94567933251627,217713235562540,94568470122541,367281180872750,376077273894959,393669459939376,376077810765873,499224186818610,23356280883,27651248180,19596021813,27651706934,23354118199,27649085496,57720213562,62015180859,62015639612,57718050877,62013018174,195732667797568,230917039886401,160547220000834,195734815412291,178140479787076,230921334984773,195732665831494,230917037920327,459649822396488,477242008440905,512426380529738,442056560644171,477244156055628,512428528144461,459649820430414,512430675628111,477242006474832,512426378563665,24430153810,398961164933269543421546580,58794086485,63089053782,55033827415,63089512536,63086891097,34536232497912903700571,204530908565596,204529834561629,239714206650462,169343313154143,239718501879904,459650896138337,486040249208930,521224621297763,459650894303332,486039175204965,521223547293798,521227842523239,486039173369960,521223545458793,21745864811,25503961197,29798928495,21206896753,408630210234900743977504882,32174977212080062009459,208931102888052,195736424386677,208930563919990,477245766996087,490440443531384,543217001664633,477245765030010,490439906529403,472846644777084,490439904563325,543216462696574,208932176760959,204533591281792,208931639627905,208931637792898,200133397287043,490441517404292,486042933760133,486042931925126,490440980271239,490440978436232,481642737930377,552013629591690,427975384820241810414702731,34536448719079703908492,244119770468493,230925091967118,226525971714191,244119231500432,261711417544849,525629111111826,512434432610451,525628574109844,543222907768981,525628572143766,239722258862231,244120305373336,525630184984729,552018464051354,521231599505563,525629647851676,552019000922269,525629646016670,31947657375,33021399200,31410196641,31409672354,31408623779,33021464740,31947067557,31946543270,31945494695,33020809384,33020285097,33019236522,26576785579,22281818284,3664450022650534889795930886317,66311590062,67385331887,65774129328,65773605041,65772556466,67385397427,66311000244,66310475957,66309427382,67384742071,67384217784,67383169209,60941766842,56645750971,302267762492004626020765884,274910391472317,266113224183998,266113223659711,266113222611136,274909317206209,274909316681922,274909315633347,257312834621636,257308539654341,556419732115654,547622564827335,547622564303048,556418657849545,556418657325258,538822176313547,279308438048972,266113761120461,266113760596174,266113759547599,279307900653776,279307900129489,279307899080914,261711418069203,261707123101908,560817778692309,547623101763798,547623101239511,560817241297112,560817240772825,279309511921882,274910928015579,274910927491292,274910926442717,279308974526686,279308974002399,279308972953824,270508584964321,270504289997026,560818852565219,556420268658916,556420268134629,560818315170022,560818314645735,560818313597160,552017925607657,552013630640362,379611858025047785011482860,3723878398533908715133967536366,290175846595386507745562864,374793864665728548109258996,295012731564574974149791990,3367337155829698736959615799543,1851340786573205404646491160354512563736824,311907879299243541086212346,23909610725211147211003,2416152829,4026765567,6174249216,10469216513,36780085507,38390698245,40538181895,44833149193,3490025739,4026896653,7248122127,11543089425,37853958419,38390829333,41612054807,45907022105,120960507810074,129756600832283,116561923903772,116561923379485,129757137703198,120959970414879,129756063437088,129756062912801,411265404080418,411265403556131,391706724463775440139620644,391704363136410020340699429,391706724319651455163306278,33650680691584670011687,31289353326164871090472,33650536567599693697321,33650680682787769553194,394124871286943072905269547,33945864629959086248236,191337842970925,200133935993134,186939257491759,472847183614256,481643276636465,468448598135090,472846644646195,481642737668404,226526510551349,235322603573558,222127925072183,508035851194680,516831944216889,503637265715514,516832481087803,508035312226620,516831405248829,2357267556681259372349974155582,101210296640,2476167837747515523381427867969,110874169666,37635807919851809476932,2079965361398734984301899256134,302263925118842116449866056,111947714889,86177911115,110337102156,111947911501,102821105998,110876397903,658865096222756303902982649870322852565329,114094936402,4209126706414113260082641113427,29856974723800339790458176694391124,28558900489821163078034899138744661,25475964284228668315065503156441432,473913975381508598435877209,494455678061052546466845019,2535607095586705494856107430236,24339961177119318538449310005236062,23041778044314926414897535674814816,2535534551182010454857556201825,2416735834053376898483818205538,2367220645020199975997378335075,2535607095586705494856107430244,2060145022143449308805405741413,113021456742,82956423527,2981099858849717077200128315752,116241895785,301056917940763964056211822,24989077512599129068293972283920751,696978715322273208257674721511243397075314,85080409585215455019622469322819801462,5709682305685905030576451060872606052309700983,291385511383846930658562425,36750364204313750999419,20771653705709708026163038458679676,228513546299462681098326398,461828554846805749273661824,85080409585223917500413821525277938049,278084965896596592349352323,3268312835528038054057002471813,291386101679666085457367431,126291426936989628764777006963582243210,3050355591687630447788254073229,102823137679,111410909584,84567363985,116242747795,102286266772,113023685013,102284235158,110874038679,309521760167592166357209496,1709784646780773366659653855012440492937626,113021522331,478750269027835068952154524,484784271504135513069195678,3723878398533872666537954611615,102285480353,3819501137640591779,301058098658518453699350949,3070237586602510439716137669030,309522350427382525748711847,3773396000105323967912179667368,2535609512110016986025940717996,2198811231504886504404969623981,113022505390,102285087151,2535609513438380717716632736176,37783417958417406103987,3783299521305122794240196153780,2535592580064073812629827588536,170161387127468202615645079795671437758,309520579395827449621615039,470287788290532664729211329,105505984962,20771653705709708188292620749050309,36750364151517326021062,470277161668759962972721607,67797605706495997883648211980384342475,84567036365,3119739471842978618173023195598,3070244840157428127491185906127,680645826161727554313344698854611398824403,1992894264339822927009259099388007521128919,2416744297419774144189433156056,309522645683402684265075161,20771653687573164220604610439746011,85080896402656397139494066357909393887,105505788384,3723877189608053071708579172834,309521760077484981921518052,309521760077451992008266213,170161387157184808187556202357419348458,102823268843,461828407236833154376339948,3763492480381354750471275680237,111948763630,301056475002715806500065776,4120019211105230444883934450161,309522645611327497235796467,309522645665370692764242420,84411008364206417289128929221346529782,10304702166201142054406405964435962,2535609513290716715134036709886,3050424501049752422387882791423]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 90267984865419857288209883958297708230752044551321894049192621301651396853385889742175302573271887985836312162358748412110185170957973952911691029410772483486822776926012972591182806757271317177576334257166401280441317324243653600674824518552835482891776956180444584046359252415284576732615921315786073080621305412997255594482289821033032521096571454029207414716298124216672728996659792572149301531192715023187433833656079672867490906107300113857442246371074760814467203017696710551422129178971584324128253146569043725907708771265910083616762611693390348230657541238536301784938787683122189843079950346633163013613249405744694089835967176333306242727661797187580802511522256336978114984708625073459074581646119796384686372664248991746130224057060304046712219711441290853861794216168937087986152468506902937157652385389080640327299056181248317745755225417634870598460324639474393928923270588815274720178724898819446921156598010413759721951559446686254109687328234057708285582907742415085134778852248584661347687849367497799084595085700578927093932699927758918636591839749667147416689384587270698749216870390740825818318196419945304316880753417677956171697189107871612888250405191552575445420796085040620497411272261948997082141774350959233606489438023609219906990393430241506761846551026528765543998084692297608752508338177150630358044236179568526416172577532267980328102011518418642447783304083660442070855810107256749697113918030031881832924692237930338698766693935477142365829750282836715159606808204243142023747108147036037661426689571999004021604944576458674384875625354532953612194202179353030543721147750861985167559317353604911474643790696083770204524463514605166317375229820166973932909479303419857774751329736928000885605905167877435148034015008097357933723137020798812276276598623839331613418992245691057250343150645367233075943568602042714928908317136573975725286965409677539057492188325924770593319176791672646093769570796912494526886136893910727211182388814537265262830589025747293710664741311496776499316161365147055982183577238680013282421390437558990695157741925685420810608955727249363222413410340168957321311603749877688506918958934096891110575943071896464624253724438314664188017497121042086266892402268126455945518881898201963186138984826876619813461581750843790166931874801333694022954953968969454626437734732215637129622828712991892974301619594838732635566945661161706050513599364224733204693763327733600847961308201951481002333862751702023621110298266934241774947766488743573656823737938997823034455124234613789249294032824031534390018147115501531902321068842494714104186878459544398632149978538406974219378233250287324586493470320805109598937122753720663766318571847191790223629454479287364845813264831118868583984943207632925319337371540929389886863721670906307322948981677281351437823865999666137072068626833030862111488079535953622824900583770447875588072020587671240519864219880744009674731535208584616723061673384026987585545178722716584159672406572822318211788873320218588662950608305306108817663188553914649964479973419436060955127142433779167466403717905960845990136552876675990715207714560640260192982975526586443085496309009650713157096003414953080453334290774130849705883620793285148535655903385580441478218211147337393950176324127990159745644183324395559654522899479431628901383096729082547061605382469691581700392291603852736594916692836537179693286576137241790763275654399139983220651627624611650462837626993518459037719792998270599132393096962341316499202502740227915905750431653699236332105634237779492851518956250685184707847292649612680142398613583139103610900798328777187633381934682221872800368891229483114606798786811349345694357472782550882029991222240461984329384948486809828250162070383995734666046729325896629718037460217925424862099134800602944991265572221312796194185216218330205914528798678363565708393901991887424288003433821161275109910376756690648872854187504481205799483203722633443049574804557004782477894826307974223361728493338310229397321635313758796501893104840216803478248147317058037925810957924545069140913776085031376410336434096894157985009084610449344759965018881069332918251278999518563610223472821706557298583953547143810236375688925342922034564054112826188414809412333179426089037757729004797048349112116346217762326845420884743600423323695605556290987227050053934794105482643232039200729482554958899987205130110119808786215705786065499109109658550274)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [37783526058004213338625,3773395998924588214412358717956,37192671763905632932358,111950074381,4129922732009881355041239863822,102284038671,3773381483992414502928971338256,25151356591633120091278263918105107,3783299521305122734857978090004,284130628156466261864092183,4169529558678970041954773570076,83493556765,114095002145,2674044785940832235261180187171,3080149578991026791500423828006,2228539926482603772240298644007,295012731672674566863458856,3723878399419406515654096589353,1881880445346907620353327534636,2535609513438380752900200043056,34536232493505190302258,297430878405763610013012531,3773381483992360453135567819317,2535592586705838537843216519734,309522645665335495506235962,2535609513438380695726400180795,24339961177118580650671964993720892,309522645611292299977790015,3763492480381408740881655829056,302266581756288516842918465,309522645611314291016176196,2535609513438380717717438042693,309522645593277903078920775,33650104160455031427659,23204007592449161808782309384983120,23203690671332491853376231406244436,3070237586602492414317411734103,24501695551654658545891650421953112,5397395638355251557166957296275062692178432604,25151356598886822673028006196384349,4159629665732441675994727584350,99062551135,24989077542822864908519858592584288,70456386216624323759461067773664432740,23041728506159402222755218484400741,372358007887384040822149735,115170382440,461828554846790351815905898,3050356800613450082208637424237,30992789678531565930422283925426799,30830530399284500837729454481379952,1938453072505124126963317885601132298506867,479948568225676996370371191,70452816175774495827795735522111001210,479958604479581744309408380,70457359891139638563532955323616924288,3060266366442401038075685769857,115168023170,3060294170850303987673679401604,696982703006230821012279327862065770959493,24339961175909507221069350174233222,116242682507,85080734143412216007620653001469497997,3080135061992547499192057729678,5397411943328352264340736648421506170493899408,3773381483992360453135567295121,3060338910847023991884305273490,1938453072505124126963317885607733932200597,461828407164757958756635292,1257893376615039338133994246817,114097164962,115168154275,3119720129029576518541408604837,2535602259293131190784249074342,3723877189608053071699988222631,27585315141253940271372237661835945,2773151319101256880726643184298,3723878398533908688737902826157,116242879150,28558900509164714169729300489081523,459410555597551108461859512,3763492480676610742045980365497,3080101211478870072072065389242,3060299007143878265344639767228,84566512318,3783299521305122776637540635331,3783299521305122741453168022212,102283252421,115169989318,3773381488715303467134850044616,84567298762,379621450313938518376616651,696981374102783336583550534367036677165772,25475914764209097614608468057952976,23041728506161468258095874416710353,85080734083956028483959120700346536661,3060318349957280364977865233110,77103986340849304360926141043612717784,3367345621852282965716307153625,124241644672736649911964044204494490398138194072282,3763492480381408725488492253916,3109780340941191465814249509597,3763604910925408868345191469790,22717170333585490824875045145940703,3763492480381300654490599133920,111947453153,3763492480381408776077034001122,374776154674522877107835620,3050424501787622185336264856297,33650104151658132509419,2476177510334501825987165655788,3723878398533818651929728488175,114094019312,113020539633,110873252594,109799772915,24339961177119318538449306784010997,461828554846790343225610998,249922448552422044946299815446302036730,372366714822651027402134267,5397335743342004957008384139956039195459457788,3070273863969513885511768937215,571731539559820266956078559138598772413184,307104349844871064906371842,34831632655246777520900,1328621887211119427156409596727208405373704,3050424501049698372594478256907,696981373615926283982748220930853237166861,454574557099129818909020944,3624823851101936661010415194897,3733767407458171298338078069522,374784271350003903954096916,189424401348636873194902144500269454109,680645824944624516937202231289189549871910,10385851611652834860714722671235885,489630011036498777707057968,10304464406751048211630740917883699,3466348180898822679940456747829,9612955464063916838501131592525276676139279777032563299130,3723878399124258614864468775741,3783299521305122770042350179134,9317956058027188911068416241286539404453251273538647954246,32470161148251430589256,454574999821002989960434507,379620269776376397172642636,37192743583977506771790,37192743713720954688337,696981374102783361978372380764608531010387,114096771924,302267467254038449236808534,4576057476125528920,127895220419994674564521869248765150071068923040601,20284846164662158320711406885868380,83086161844304760257265753474571834207,3773371812585659403318149387104,4540129834176254818,32321614270791040504676,696981373615698460698393135481845781009255,3763492480381300700669818606441,256314707179050564649096042,4090308651047825020622488965995,304684726309254859926180716,307094610216265481500693359,224887063195659512342090608,303476393019612087007187825,270826244341085788651361138,3773395996563116707419159270259,3763492480676610709047746138996,436437274973455094019986293,470287197922664710911759223,459410703171527897864082297,3723878398533872701722326569850,10304702164986902995967419068748668,680637185043761743939122031412482794525565,4129922732009881355036944896895,33060384698677232178049,30507259758095331026126583596061570,252571493743627527547370546258772759428,270826834600862953365214085,374785156793719442012574599,3783299521305122770040470344584,2466254643221563339705142219657,282920816586794545225929610,2515763782460643896209788113803,2377097571032919162774279689100,2515783127635229215284381619085,2377133843235266624495679705998,301058983453581488350827407,308312538371269263399064464,278084522940468074709783441,2377115705658155273129506902930,2218658173032152630233998300051,2387030109256473972392024347540,2466258271770738309985568297877,2515764992124405432539136922518,170161387157173928150219454293667484567,2218641246004390487587191788440,2278072040624234737382498505625,170161387008599358048277781373330396058,1393962083348219515827363953236592911717275,11419337388781563633290292646589328093164606364,170161387157173929478096797224603489181,2466254643222374020623417742239,3763492480381408751883483222945,30108185147923100734370,32173968282603196322723,32174472685761461818276,27451601799733551109029,34535655966782998516646,33945288098829449794471,26861594246142497985448,34535439789602838221737,27451890065298370401194,34535655962384952005547,29517817271173190390700,31584104809011551474605,29517817271175069602734,29517817253581004346287,25385530408289024742320,30107896891158669956017,30108185147923906335666,31584104822205691007923,26861305980577678693300,33945288085635041661877,319167042423477280056841142,360275537912893099765470135,340930363831959589640278968,442483380261475680100225977,336094069753274360757031866,336094070185633119124132795,319167042423477278177629116,319167042423459685991584701,355439244338615427194229694,423142632912737698656752575,423142632894712303955416000,423138205676134613663028161,309522350535479910311269314,253902021312832249476518851,406213243949297436000261060,372364058473490014717514693,454574999821002981101966278,379621450313938522672108487,374785746963422407639733192,1198400920284492276967687263177,3070244848864345375677988148170,1257898213499503969488221246411,1267801729533547841065361478604,1257819624170995367112986006477,3763491271455336935668464653262,3723878398533908715125376586703,3763492480381408787059264885712,3763491271455481050856539722705,3109856503562975099229216084946,35049271596843900279592537636475859,67796956609947007405797159546214552532,696981374102595161235098419262847787504597,493256788495342665231176662,493257378863210619048629207,493255017607924786206938072,4278468282136083506145896502233,4090253029095270880087980479451,4090272371908672979719595070429,4090301392622498481251604567007,4090301394983969988251246466017,4209078345839049337029869605859,4209138803052015969734732485605,115167761382,115168220135,4248692427096181505826641581033,4248709354123799555275068380139,4129915477421837873158001595373,113023030254,105504936943,475112864947218479671546865,475123491568991181428036595,475121130313705348586345461,475123491785212348228244471,106577564664,106578023417,106578547706,106579530747,484794307758040261008233469,484794898125908214825686015]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 11508711097580247370340306854272284308735156454508018527962322309954378721717503739531964833205776182110925256325003925880673271686545959589565261116217567131754226749470700031399923146476202096370764466010990880027801270676863523905181871329934725813694411879498565938282152437770028809144789673593359940769168113842047443963821997300483626727639682142488450110753621819077205384581948086074288036406799872991471249035403309955077277014540282446036006107649597091897705638698336925690744638415455719886809393908839232079243145913796247250914639368382892829903220636076033083766068669866361117984797502840998469513682856561123149425379941584999637418848321060700732528266759026627161361143706446517049744529778530312634957102738248437122585098575599817258066559405862667074811768165093387241109204107540102684856542383681483753155684706813078651648145256747594344950683499902445383731497214307894612375901710145636400468028145835346064480780472840622622467418627582314398492039502324121715236179027478321479400342975281032381296004058638189483975283339955912071141405327075674032389968964314712969810010091243366643429983346892082893630843063789548459515797259309691118300891762599680135740713305732909323268157680801519733993190007550847790859744453802817969353161213440058873552250805651567918031528884024060007410065295942349529139379967704308188819795708572662606834213639536930161003701018190981709701312264014159359256812848868432426951096310917288914282444113808163652135681812690523127160258928860515246887026694361871246765800690984115638167320337383141935770497543904439029864783425425716582657292174241294891706938589850661791782468749164745592874460763083222723082584269113810675650095710222893303559481488761120241580855269426928090330206898105149881275137823871309138335416213226382247094326784705326060279249149364934858341724774011452325446134080154617757198475805563185641100365165779073755854790031574395750751550276890027012955209547929435910747193294297202161845640057488352126796106601015368070253115278259988177676016341949564887486808002064167660756170769899279204349900849670965830719420151281171270826690195997478675697444441325043794377709535386377208014723545153328874042113056220918663277327157289564936677053267394793621983804744101128031640332888614915131394591021864191027698504722660026559081254825499817174338793720731932634683310114452958770951552628510356013842508851771235468260998355372657087893248661680770120945036530199877031212548425539693454529245620872442701245102416002621822122952580902610258351821339180651584850423082723459178447171082129713066823849695311381732186145434810228666377006747580310445127697418546442202116513787361194552226128416901825639746851629186697359818654416755509486764098512813015908491274522451510727822495260360975163040622117984379738056046254607286866176123408447277888779397143085288021973422859394698967673067319606818802520696858464202295178660074449416224564546065713334081093084315907665864139796845311848215121929726358569838325521657121444387624682617825112459509413947369029841924137298095645040036284410378290704724806356238472287222271904839696597489255167674184193358506593397781569687268349748927131026801752365312850498487271900690873056327451427775641833169518509490008625538936479714867259470379828553373074887515715683085798556981091084726160536872697546506912423931222766170840934924468646315230601925955383772726252896841581390968689097800137863647218982953809781622412896599866317960457813812688511714857746750951042812289522841651112592412551690705000639312032433587587938726014393107665588575888643519420536391734883873109148722415290949606380337197456431856787258825370764869886599607265314965032120856617385667861165053476233346553571323422938477006716339462562244480644511969377130697421074611402282369414221865192688900624442641905158653524965805658700043284331363484847484438750778608190737844473047081175200595433917389157836230935613892857788536034929636269860739577517051572552533469319809903156923973421841397441692870492562052922184242598753834765302)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [108727866368,489619974782594029768020994,489630601404366731524510724,109799248901,282920816586794547641848839,282920816586794543883752456,282920816586794551936816137,282920816586794546031236106,282920816586794546568107019,282920816586801150348760076,282920816586794544420623373,2317687329479273182044364215310,2317687329479020958471240487951,2317699420803900981371137692689,2515777080644479513137025127443,2317687329479345239639475885076,2317694585100622522853365126165,2377127796244516922344565117974,2456355958758781259940256551959,2495970040015913428738102268952,2317687329479020945277100758041,30255578934535570723866,34682797512225863111707,4863988760683451422,25680894517037350786081,24795270626727871910948,25680894486251025208359,309522645737428285192541225,39845561740338169025579,20284796639806441709928712057918511,423138205676125801732084784,1267804147680352996499180033074,295012731564541987458782259,494465713594297782285440052,295012731564574964215747637,24795342688717003559994,166173459780896683451945461498086233147,3723878398533530386369204687935,3070237586602510439716138193984,20690504242117781236707057311421505,2099749430075310915933848212547,302264663006639271734514758,2060145022143449308805405611079,2436534410725430145565474788424,3819512132756706378,2416735833167861145145346495563,2416739461273719756116578145357,4576066273292424271,2387034944959824488510545728593,2317670402008789161868189242450,142242811982918922467914589701793059923,30831778316589461103425851427263574,85080734133505068915752721102109676633,2387034944959824488506250761307,37192960029468036306013,3070293205454462146271476520030,155537688445777277236064237862169875552,295011698492852656843920482,302267467019820483630142564,26861594155954623845480,664272391165903886098524722651838063973482,3070244848421623515705372251244,2416739461273719753907621893231,89161681022840688581278618384733022614785442124915,268409573888093161519682677,147559723886840094999486426362498258038,1049896470536797712518548264058,32764300128355721909373,37635879973039207879807,3733781919438559667073521161344,303476393019605481078002817,268409573888093128766493827,20690543879171728120658977415763076,2466254644403037698934866973830,411048357058066173695497352,166173297343346817027320409715485774985,297428516934256593191146638,277154422952952319775224271699651990674,2535592586705838537851002164371,373576969906822835255121044,2535592580064181918812093322389,309522645611320888891643031,277153854956322717085961296525457659036,91546621085,85080409565402373451361176314947867814,3060342538067312729345789695143,34388838702500582397096,1257869190129599562512445379754,10304612958346393861710747389564077,279811905220486822755186768686405522607,83084944444126711705341313534976758961,30845766654107052020914,304684285551311819914482868,443691420259010822885676213,25232525848965277569521101042521270,2218658173032206673429526746295,28484961778804815500473,291384330143556117121471676,304682365432396758633714879,3842681951956134581177951196352,460609592719251970575701185,203120789155166516396070082,10385851615280202687426567234557125,203121971115918910366684358,2387020434898185801986774013127,3109856503120181183861853426888,24989077562165678022353925388539081,309520579431788082558932171,2535592584787124932813792482508,164843825948712902804893973393164375250,680636517184281176642360187802761217316052,299846662153940440689710293,299849025048558531348534486,2218658173474874488003027539159,3921925832277013384419533460697,82955900122,3060299007143878265346250642651,61149356139072222536005628373580256476,71783180105351551290357731702549910750,82955769055,275660472618516384740185314,286549955535124646797251812,27451601799733551273189,32616654085183168976102,9898816217095866442381053704082665,95841588458,3060328028448395935792596391147,25476925075615843523729095710905581,2228553227175809090344280790254,3109858921414632362678089487599,3050424501049698372588841571569,22717170333585195676965467746669810,470287197976725500236961012,3724005335744968292979558847744,1125473186273193690495435806302118689965776031868654852,309522645611320897482626310,20447055915424219487700910005818632,380168002392596665094567311982422365111180523290694927,2069121502376488532258625379062502541661460,4107742508908418325,18662045389796671148174191923303702,18662045389798590186051595368928535,45677323562231731524274072920384882694458347558173,2535609509748491449034037269790,37045314008291889780000,297430878459809005101585697,5397357526731373475494443725714463767805498658,2347405144715234018562703365411,295012731672674566862411044,2535592584787124932802786137381,25475914766627096899847911732516135,696981374102783328122250460749541778822447,696981374102783328121069797064632454518065,75529227005228871135702049142757231277619619600500240580482355,2297893588806168727225953850676,309522645467177112707241269,144902403650779691568502618205111719222,15172906370813698856760166757700921,36455018197933184128315,2535582913380531969391189824828,11419293828651806578139780986464524385821922623,277154422952952319775224271699652515138,35126023839124121130309,32764840562511371801927,20690504250582622634824543488972104,309522645611320887280112969,29518339723916216669514,24989077512599129068293971209983307,2535592586705766480249178592594,170160494612241415298551199362852590933,914746799889189085788320324952080806712662,11240887867063642683024572968393436269821302104,295010370201167567220512089,19554590255807385621907232716494173,309522645467170511610942814,309522645467163914541176159,25151356650877569018342764038395238,309522645683378491520423271,3109856503562993133419739551080,10225193418219527299371861103900852836386578946086748231036,3783299521305176813237878625661,11419370057883928557015418172918131317833733509,27156489905753658496392,680641837260320210849177688211651086849419,680641835962245996215470781043838336505230,9817300338970560732908300782048657,309522645683378489909810579,373576969978889226459944340,696981373615926269470915442552304879703447,10142403264407387126731452154549656,696982703574168047623575859793126546118042,295009779833293012843763099,3763492480381156550297638573468,67797605706495997293460516603259196830,85080734143412216745436372754323117471,37192905966481298560420,5665069925587676673362733793092482113867027898,169496610751428859611387561612028417467,4090308651047897084812523443644,85080734113695610434880810926968804799,85080734133492979066594167933251491269,58490900147502390790198005455315539400,1393965406093581490570422784974870319207883,85080734113695610434880810926969329102,2535592586705766442870347634127,309518217906306064357266897,461828554846816746537981395,1393965405119936693077053500644861850949078,290175255524937218701301207,24339961226686310250395827815454168,309518217960349246998615513,3060338901991577922423774582234,3050424501049752422387882268123,696981373615817302942164531988236096935389,304684728399169200084915680,19311171596153290128352630305920483,309522645467199112336872932,380830377250577804051322342,3763604910925408868330158855655,16771554335425936397353465943846618130168944104,9367738265731277411833979673708073549715410738048250156521,291386101481408735602808299,20690514167402745472228194331530732,35421784130496021435886,301058541308287839143499248,2466275195846841256856436086258,20284846164662158320711406885377523,1393962083753946968700366836637793539855862,36602375944750834128376,34093618750726335108602,84415389364675969903850071763343513084,2535602259293131190786664994302,2535609513438002344976236647935]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 14937269117054820028879914451904939910069027364798422551995879725657732352326642151481128887782233468970277931214330221517125648108160988325665705700808297861636058195999010525443752812150400596012477619046597824527686710056865105870093012143396453956094862345612403906870637809836027846212588059348207638641210503889967963260955890136679878671464122213109275641318176863886183267291698755370169209306103180861229319588975311651115330001486213092904112016562020118163743989070125725634146540134484264422525649825367772273476396176772790509195952091802554534449967686009250937523355310616053187759553274704180630181103426489487938720807083718886639374274870913986483305975422314169738835419406541151338933221087959466610126184451518911453103803424743732304081488500344787672023973317812806283189264339840400294846703206498975085612936094896003264851029826164872797182086422075019365204160650944514784353677300631210223382270973973939040803754173346206595161255661309364633084298127948743867923892519479084639892093737163872524455277583931160198027508498765817253398409649112128775543013574935739391297078695353911498587308348261658924457854963432263439977887451120301838955135948841753775685122943092009203715384231528505351918497864810038765181740073966760441699787005643334960644247816323992217961641662616555935670646568309843165064922619176612400287873406632355465977183023511349367221233416538631293929854190369468026747484991469004256144904441323284978831820826329242899430251515922373249505604916652243372244124068462561938412513423951478204573393128771033391009765314003930078344413406983494547832026457398211353980080969330625432007924142619833515336521118760842454118956472137852334364020853172917760559844911235653863250170648796998204646889058585377633721434155155226510665066097180664293597398899938579526918219195061405411758652177530872900070344480177757432443948517037541872076924601533361290023516689975285273796823142175801214088447771944593836446987225453254306371845620333910230204831492417788722937386409150354262271950574726404402285018524973281176106888374089659669450743647835334913820251393963282101639298470394028041352557364532291098990820150229135037170975332062423741744594501675213982584189083193404400782987793744077729115873085802282666960146216946583856844163644198112028731725681032659218114191084473581381421467030936441589403189068722718300083700836417509894453040971170237559158261787927118736803660504081913202048597739740202588544643903749989966083430776602715661597094174217602665974170372107108521247669952374273091999111974978249378728473510620196615303735382860066612502525560330234379161827175246892313929423693950928483405809189414426282147417994269526272607714157153953274077988506900566677743527576983392417270266004830164802812084551710451180553024425756920483567509030160107363323094301018114599429850706282255779381132009945387468022737240376749438811636203464453089813219878345100111286604077374677271885213691328836273331860420522700268947788486543488036154811345298714991149760528974328635095209127930218679547834831760872086639616935678022519373828721071851361650164654098294895084457442065592283333732632959280489968922955942152440830574741675804529212660934633256545658022344133922698851347197721026032377360441024487347702207456147770318105112515532458434297870712670849332962980608626857154576494799650622655256597740109195920752605669463250360828796528780242554938229429588197848465825507054308077195582583174615356092148291036421435717095532337192576421301287200792713149434450701427899390820299093681401888839635784299170271696331119680107820671859336597430554078444635582760450481238663729456527342831307807415341216577305182771171705088694941717556310017789091094568328842128381697723019960913006)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [309522645232919560387008000,3892234614885201898028365321730,170161387157184803759653009348942370309,3763492480676610735434146158086,3050356800613450082206221506055,3050424501049698372593137063433,4050661917871631396599383660043,3050424501049698372587767830028,18243686561005654557808087485114705637470836241,2535534551182010448260486436370,309521760167550372834743828,37193104124837518546454,304682365954746121257391640,188758245887610907264672341348112569883,3763488853161210035830299432477,1344948793871870880750821824228132903982626,555407955725550533873889756378362844354084,85080571794990405781694210867874371113,2278081712621087464774601807402,1393956101173092447338212323479291717490222,2466267943767591037377671599664,1393949454384046702456116168666933955401265,309521759789204022328333875,261155133526676654541411893,31288920883831541241399,23204334450932379557535878146889273,1393966071437894677935985379602509270881856,3783414369257986177419018442305,3783433726238289540885537297986,1236242590072362054636626701689802761447978099730355794,2535609513438380730910772794963,32617663014660034664020,374785156793719442013099606,2535592586410672580881959851607,170161387176977338606549291504319600220,24989166711981803550128392893142623,24339485792427016597706669793252961,309520579431856254428026467,2227012519653604516969650643044061765899876,10142413177601617588666006243120744,309520579431796873013663338,34535439789602838320747,30506011840789780536712617361970797,2377133843235320667691208152686,299849025120701881922098799,295009779797257610433042033,24989127097901136677734560738088562,1328622551581698688971666662986171261654643,658843159579349969531205120253056537892471,549939509884731427354822205739844720662138,577178715886279451109385750502753301632636,3773352469772257303688146196093,83086161844304760256977487909752542849,85080896432393560500852723380489983618,309522645683402684265076355,3050435381382074904257051629188,3050435381382074908655903446661,1257898203758920411675060115081,10304612959555172107361791234578058,308309291618259886177228430,10385851615279612319558610195355279,305893801954896804196718225,229723357652873638582654615,32617194543530491057816,2515764992124333273786539579033,3070233959825051595825124316826,1663987281658921707677504771740,44214974365898902536844484252674918008472383723166,2535609513438380704522493204127,74445287386268799915788224592718534304,2387032521352242679496432883362,2416735833167915194939288622756,305895130138592277502957221,2535609513438380717724418381478,3050406367162404153156858975911,1355848464654430051047490749235955831674536,3050387024349290319090063021737,2535609512847994848568916416170,411063852395152285389952683,3050387024349290319090063152813,11151712112846314364934975364545932863846323888,3367345621852282959114673985201,19554233678300153756698561294374581,125627218587289243271293650236764362422,23041778062448813709110373809428151,23041728506159402168703226862933689,2436557382677474330519436203706,10304612959555172107361790160672443,3819512132757788348,479958309151519384916858558,2535592584787124941598610724544,2535592584787088910602568505025,155537363828188413600471696454991484611,2476149696628070683185024571077,2476169039441184532649277724360,9087618902005669670419954672146122,302264220284781517201020619,2535609513438380704521687897804,2228552017806835285576793921231,20203587744205802834995450542724817,2099763938661282206735015778003,2505877189469289026185352976084,2535573241236087292592080787157,3377203194720630711663431947990,10323656302032421206964781290136159345626901895274025326303,2476144861367676229619079419616,272040631477986096472168164,31288416254140858668773,302267762492004611255801576,35049241881443712377145271124760297,30992779768966032055331598674663146,3783451845220452324605416937197,2515783127635283258479910065902,4413800345921787635,3351078359224915701,3070237586602492420919582201590,256318840042486368486102775,718433657341229003593612147203645829164448965111060217,170161387176995477069626962895728023293,3070166259093691409269766526718,374785747035484401603122943,1252388662049933446952602922602210836879105,295010370201167567222085378,36601619197035313534727,17687925161664587275744380991051529,74445774203715786664649797383481399051,3050435380791761079494198990604,170161387157173927707209366148486534927,309521760131528181208061712,3723878398533872664338930374418,37783490022612004640533,67797524626382444011397843746247808791,3367337155682124784364033808153,459410703171492704633394971,2505882025615091074130676815645,19797969284462789789188843412526878,3070196483124643542324197758753,20771574459410206693942106596316970,3060342537476944929570284115755,24989077542822274594695097619355437,10385792160306032874741118528526130,34978125583382422361907,19554610058014967276708547072890676,27585225986602111447124855753578294,34387757689040325973815,30507259758094297918360070739728184,37783417923231691839290,34388009943404070901563,3050424501049698376993330566972,33507511276721658901699567054591805,33832327020619486815331351280916288,256319134469677043489347393,33060384707474399074115,30831481242412103922122629107849028,2535609513438380711118757664581,1355847134777367443422545482879348780570438,13630789516704225927292148277974856,18243947897864018181826231735253868529550825289,10304058361208794047365393947498317,2525689059306924797475139557198,4090256657200949340478120761169,4090301392622498481252409874258,3109856503120181183866148919123,2535573237251068084749592991572,3208861485036234814373688153942,253908023169185270478725872963636598616,233348511491954676949620570,6179764410997578072222381822612488046439408677334033405836,411053226980487224038823825,93547479519619024027074812559664612981931777464221,4209169021769278795304881493919,76513318816,3763488852275532122114085492641,23123185018779166221138430469642152,2060165573882382757501375748009,204721233303795697521095585490130474922,28097985792701426832835749326319105223581865286741051519872840025185656767683877202577218191662425016805225360255636266948590,7725359005363503542984521723832179903012775146081234376822791866135040554491659423123032583307591139874969599]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 4877662193398087120564011176412321424721126242251469260586161196460368219728670618070062494194309493282892455720116941153569872214542129889336889494280124816097487251978312846808671223981008949218345131149301019847765947387382943023541427361603191803359022847359055510541925009836825485928745799508173016873319663974206541977440348517827169315866669788633394623332212294928676799746546862187498952675547527232374594654087888944679109500644523054539186728450139895343833732388253352486593932231160903351776926894265751447284709251845554071928575559670749661259484344280302970202980497377679749627366802469723335087089005759174702886741744202688137018029298771548039546697753822613947437592057959780670260070547823441561827647107389767270842231712160199797013758212479890694291242875744336060708126695705132801877842338766240060166902897464977157136924531925090329734048655014479062707150669402366160649320273480002013965411105658117199711159199103620894583337549801115940364478744648537439555216754448805764633099531352881802714826553571631123874431874844134601179460492630861031610031356188580138083609968534858800303070129542371227541279068369502224111445936227795037054422135393624531212479271401947592260415937027273126854057534789340398541399057705332578233601858762726734179274570907590279086600356385550315270204161689283648616817774867036384098413777308021148585306270329077011588466871423296084405628844367185749347758205585370526626372536271804456341440130108002632066872121354811682068504136782820361451275210355435505538719670583014511799523548100575359585513716719000542759812239653292791152515564077356680802944139968188664765707093411812781842525127018001271800176015752541197052056240255509590596708354314922321294136075219986684138351125062896482300186593684623106915970626430006812847604131844152931804225647614807735998028251117242657371638637857665838008936109201433467977122313086561377262009211997343788573034540741299307809069636570242468028776875596062364104991187858733359953182364561837682920340898308619004050723474564749385002818686989192923591839073387780940716069539780149659842871536787847750725710451780157702363717522333696288406500294354415716287034103369808211828594017994168025539290347181181836655524337054909339148017852071861727367302710138933362792346908033927212864105931074485219698895700046601022630112568170236963187602570686111225299955518256448722255631716420609313042225938614785401673237236309887675520933608973585268818639301306678204284543823916804650814287692211472605683410388006847504125093242264208146518672390543062710326045555013870782770626627425373304870162543632285081339981737993429288592274899686454479992305598556403953742056317021878300478522404255378808567277644730728986814059480445694199922939789079369914999506106400865678285253719252733608784111229078568810298792005081365927188614376328126115530534910276176352850979107028048117930076329489364392255340045634393308480317778238204629582647796666204772914077366806130384747800079489226423367970694371109113281091499010779667308421069596808305516309416870977581675151497112277001105456031624341247429924962715542790090308660364402176687044680046886166576603676290650293149115558093005749610758229581395723340879993246859701580965871281197673605073661520004538518706886116322480413136422606753645928983357762869505174899955209883725377928404460454803330673198084844709267018642061836859202672668503919265467023636560598355334334166360408804)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [24339961177119318538453712347699364,22717170333585490806856248589949216,3723878398533818590357076351315,3723878398533872664346716019029,37192869922289237236063,2060165573882382757501375617376,251485055405562098671294817,374188634443265696016867468384467647341265594469390742,205375867702510262222590531748359707035,10142403258360396845410267945540005,6277856101159507720085612164585801256620694073374663416283,162184396411408589521477366148541585885,27585225980556892053241351174396382,3050430544645670673623737473504,32616690140372225661410,35422018535405181606372,30698553024673011177958,3050406367162404153155515980263,83084944741267384262372136243547478509,61149356139072222536005628373580421614,3060255481682175350000681490927,2060165575948868422932451564017,2535573240645683378262211828210,2505892904176652344478271347187,2307798318193863359834839325172,307104349556640688754137590,307104350637504599325022712,307104349412525500678019578,3549205980934085115,281713661888798176281106941,51652612997558112590334,2387034943335700362080709515775]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 18489963696782310007901311170738384625708125583452554968739830599129359915505088432006759531281188674827433952756138004055385539165295569489958920580453600801463669911952628544729746676353443399235598108033902300015587828851640598941772674658915176624441287198477043724928323666085738632580931531194153107821351518140088360801672454910463350914466152989618884731266952556232389670320215492694738979098789386906765518884647383553614044699923317703536333698852344457160240959843111623843957094176412617423705745448016467350023365593364992486927853494941400695059984695723209264228084979279434238389068709488798345422324580567378373968409389600157645378039293401302442946394342279177058482409565840249635656529359449747776144171447141109042655433728852774364341728816974076713614899750365502875013245669230177380530399905598340873092843873628615522822269189986943815910246463247907918703337409018425420883053230846073625327068051174298635753071510884616385775018391966939126970250659782463680203500392807484755403985648345101339895739690892049808594678632425413533938024095826243238193288397534723319309802741213753292681924954394084006316914945551412388288792046829793462950183327809018983285857933871899382929894784935231428129746761390817874459439214451545218312110959064261705178034923756390218623566094215701453407938153106711084769210012758533962822846710895506700883175034001670317772758601535141800343862960729513384280918047649218059068501721139184849596920667244791989514665869967072547580870702294175019016451819038230511878994405455041619420901765643332436494771076905897730033296887106840395320621992121648105583604354928566899197431922546769880860911530383950109718779201478962522518560649635389531975960916460553630636687603608701497916391069880905953799757994392425485245101277697369755800693128030469410325000816602051402107604407096125013786939759419149373146338548223572096267986174215605956700499446599416415363160073936217602788930117213081032824904228383223825146954642156038552241127582587517740024037387349946820362339984153474505904417551848291541542917070613482797160398629821217179595334707833848365026783439881724309009169600213139201512071648074619507786802375337112502619559429112471412238444191853877121636523262300691852466418132630763453493362070738912686462158771283311709637487992010735222456849795210653286964938744462366195111663924132863757410227848807532246330205686416356251830537339459626106974721826392755345303136233061226005914392023123941857359552059478676158719696744812390543418426389772096804567887118916091776511294773876710922618618704100473035503902136413527653131553483331987883675116855394697891794262736349722721912991433691224557757056574311374580840565718820689796881009416135401297930911295287006210551569632653506808232154385562165628272267303330584849197995467281471315061895652247626505337249369503093127922440)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [35421856282648058960384,37783526058003408853505,37635411574486292732418,309522645467177113512548867,2387032527107626828292907342342,442483380261466868974721544,276876482798848542256011785,379621155166037737070303754,459410555597586292834474507,372357417537512892522469900,309522645611327484350405134,309522645611279105838258703,309522645521233511772428816,459410703171527889005484563,372367600176287969400625687,308311652801468337530280473,20771653702080126085675614175762974,499298908349725261288806943,264782796915679820830972448,454574999820965605759785505,251485055405562098671163938,305891440501511969968036387,2971186666095715317053902723620,1393962083591499466954381300473822895675941,3109852876490368361153159928358,1238086335987229865071686883879,170161792736032894879019378615631747624,2525696320241621097392370752041,170161873895369779399574727617863227946,3050430545678742395942117087787,3050435389646198234874783767084,3723869935610413561351290264109,20203587744205210467511671060601390,1109328479248702872074074790447,4129922732009214690340228733488,3050424504739029172934121658930,1238086335249071865143640234547,23122858178429835316226752189700660,10142403270453049909069244167625269,10142205132339686487468421257009718,1312287004208619690570958978662070807173687,33832327020622881016240913838643768,23041778062452503310179474363816505,10385831800987052239343518724790842,10385792185695245956060604315507263,25070296340730316931745904729922112,10142205168611741242949953351457345,85080896363065285472934564519535352386,83086161774936595842370646887915395651,85080734143368688774363780433075673668,85080734083947566003203784101304638021,85080734004719403193737504735049456198,83083646350101410149633312073175145031,85080734083962073113039159651401112136,70456386216586847059251190246918003273,67131287827721168169719828957738572362,83085512351595613066579389929799948875,15612209523925131172426983630989572082039036492,150908519295942633622635095421118501153317639133773,1248192555934793988723529972610682611881254232887859790,305890702577699229794441807,658865096222756300276205136945853451868753,696982703573979861394791368157268372232792,2436534410725430145565474986585,2228535090779325331316591237723,372373504827760416759913053,2535602256193645803446979041886,2535609513881102575485661977185,18012899311112706976300097765579375,281713808976379604833344223,1743228743095197694121862142694,204718312676495752854967586570556578536,9902565438211332559882379250195539389446363883,461847149182795861154798344,4732914998774786174646131221491353115488847136833125292827,696982703574088819461061451322748981091115,2476167837747515523381427542834,2268180609716298287802381245249,32616942341947599756098,766329988509161073952658888526851013346195812656094019,1677063050133865967326420423569042050390852,3070244840157428127491186432837,2535592584787124932802786138950,150907894869622587603185731867889738111368883313481,37340497948865331534667,272038565226472660842093388,170161711725256063757795003500927916877,309521759915322405422930766,374784418923954293264587600,430393531643407235837729618,372367009952535204732902228,2416740668871193653455987448661,374785747035486605189782359,10385851610443466391306522017340251,461828554846755158048349021,10884075942557275600637191778385363013408660320,2525695110135119790055116446561,3783299521305050719057461844846,37340209683300512242544,696978714916476429529413804364936370363250,3783298310312817347042902776692,308309291618191715114621815,299849025319003227543575416,36602663981590121454458,1306833179064121069555352740368888683043709,229721881895328943919569790,3109892780634776616443053677439,11419370053892349831959965959295343960167553927,460619185008155899154176904,30911541116865416832086569659440009,23041778062448813961316353404705674,3763488851832612035582506212236,309522645611292308568742797,83084619905766012650048404194295683986,4169484819863274087598871452563,696981374102545613409348063619647491840917,24988770498633535441563695809600407,3763492480381246611295070231448,10385792183276066169276841876659099,379621450331966117467986844,165508034357877941549331317120837098397,160191284663678515975019082395018632095,631635859755516942799583328910709858900896,19554590263066253201888247389887394,20203696714369596246749858442812325,291385954105731089848114088,2535609513290770771524779252656,2971186667866800910915966475187,19960089892662723320120210279308214,2535609513438380717723344640951,2535609513881156653874959260603,2535592584787088904016773520316,170161387157173929478655243578397432766,84416120086088964778120943507185507264,478753220615010640693238721,10385831804610435407199247631424451,473913974660849086315436996,10385851605610567035968202602879942,1257898209957062497617000045512,11419293828651481980339825567451012876098345929,304684285785520993186749386,83492838347,1393966071762502398335646880875913449577426,85080734143383198392956350007671036883,279811905220486822755186775288039218133,61151384419650298246720488980674386904,170161873994436420517592073447528209370,151133585647605209121987547,30830500685095895032000235791358940,2535609512110035015828619402205,309521760167611957567560671,309522645521213707139390432,309522350535468914121022434,3070273863084070169973710461923,3763488853161210035821708483556,309522645665370679878851557,3050387024349290323488914840550,1393966071762423160502168637379269750954986,20771713134087657849712969605028844,2535602259293131190792571591661,1257898213499792219662293146607,459410260377623521054333937,139590177919436654624849254991234444822585609559027,76740610311775209225770364081886170601430213737395414565133300,1393966072005891313579466925963280465009653,94767848438,2525699946428766116524559080440,3367314186239072009213235207161,4090275999424091667344141687803,25070326067008033251518654437792767]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 13588746537790599068828967099629011101434158416352436017766404335122551930886987322418459800090169762957366972309814616446530990105893189408592576896839994293808205670981126558301765484002858933326286193027137721141690157891470025687358670304643396278310795634438564692324302543454756929884516797905902240494246502735631147096337001423337007242026314279791423961199746971411715628912528352979119327210969118386169062079246348463258606792899228830654436510319225913945656738460098873674074549648860877416987526163411636304900678568828622877747084913150484911888520675146482591074881269630613124766842966059435818745552800416733848921356725684898236698708232822656528303130245111884165457544258140390653242521244649840991252390953332611521998423735748838144900012518502307827994112075196673318866618578162302758567911100456241534827248499836266900907521891905120284606267012628222549549859748142007986736707432327198315340442682852360858882715863623347379427989930654601445523200146501380290351556057628442929767647289159956393775079234409539663665536855326176103237716680513335275680630565426264681886318889680177954912244659985711498747714957969604541603581960902762621748560247383913839858199201286420684759217396569132545005976629054948109601824579248425917302278590031625505041127563183896863527234383702220998647290001522037232713904734441667812299412724964225103299565645226846720415854671757488850629951318073876352069080790838500946833096241700633183701053695202777000202782908974126037223272476940914086115372667852161708791782289477930951695157709792036191901951163432405623594285713686293045022341166799387675291600087829528302780659876208544142692776279182634943270970351723119176876328314538551917266006086923206068828676708553330486796972150060084860892257054469980010566193334033305025261870148364931764004791119876859343273922926034453216387036370229148335565494300875988904326859672958208725780924917267512094829026325516757357512337124685845318034562924506185619980317539740684994110733189536992275900871458295820979141163519417262826322601697895564926930864970440364487519964573964482906758113868508825419318283640566823928841804743496496168758403476617655995543760977699870645696521809842135886982221333723561797744114188539442796796608820976117612786950837938984051995542726435232327753193398104598548451007796918619873745167575884298817112856626433888151086908512852631544031840659450980804525082594947092583829751150010276148824319033724756834119476600521552243043503969451261896046825886180189958643092120872289271041364550056937661486399601845578510047399719891719298626316818207043793042769957205690224136840061175655354772977918556794436104557294021096524013192331464943908751315272566655296210924820422993616103079798407998329200642670730714000511827263905694861887157251392371821105111372267444767519937600259289293402073426730339153399726144946557283190761015417901722872912966139903827290307582264116194815774092180099116560270464759527508017422070915224273069816535960981381469052240191492247257902974894851243808690912117758628586303777695866314808222322559553743419851230701734196663268475021804912611785794508228572209888216616970847921029860763555537987119026282259136861391147019377925136307925260340441193780106651076002691126682299039046850640934657353634854487020926023101472962520024454089274647258343345731815478085008294208760883633694226214425852907576971905851659826603278577287908843191809687553670115675351563591985934134882024816039778080954822372928452360984954232674787230635906)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [85080409446566170472139975737039690756,3723878398533872686337485446150,2535609513881102575481635445767,9991888207700448399218985484857600946503326729,914749455099658364286264472475621459631122,10304583310648117730904779124874260,139579116047406914187329197901857014482057622166549,3109815400085126236027799542806,3109815400085126236027799641111,3050387024349236269293706845213,10304058361208794047365393947597854,374793864827864733374979104,34683914569881133915169,3783299521305122741461758975011,3119711666549271614484414110756,10304583293725074915864007892966438,2466238919954514436863683599399,295010370147117773816503338,261157052420405884562349100,8631517783028411697799302080512559696896656133698898566189,9219996070721983798225603072662782355120187185826428492846,17039163288443426074002181167300440294481140784,2535592586705838537842411215921,2535602256193555731454431829044,11419337386788614432134642272376348019573136441,19797969284462789789188843414658106,1312284344778973407633762560245868180806715,305892768649057673128713276,169496773129572119229179226379345206333,1355849129268467560011177539027400769412160,23204007592449162097017086804532289,1109328481019049873395005070405,696978715322154330954464206320450073664583,2188929476282863335793972485192,28042221911050895465546,1257864358263297914518566247502,1393966072005812075745988682466636766387279,1393965406418209002295562605060030373043280,3783433712218764044851245456465,914746799889189085788320324952079732972626,914746799240092536797842239712468429577299,3892286588954501474704605453396,3852672507697369305907833478229,3971514751468765812298149403734,4011128832725897981094921378903,4040839403409636916887861599320,3921997159638240410497545673817,3971514761209655621493510642778,4011128842466787790290282617947,3892286598695391283899966692444,4050742913983030149891693354077,3931900670211633643501377428574,32129000735384866431295449568910431,10225313145530185088350671089631660221757669095337778945120,502896506573474346670940203944431533044548187401165922,18243686595566799392792119281109381603924319333,61388733837823510241228125707876979307671086898278,31885611839484597423848291916749927,7493605794662014926089875229474320819128343656,914749458669699214114196137807873013062761,33183686025096262285889276093865066,18243686595566799798841288312948624033281416300,13630888582133171227764627208379503,914749459643373729428114477731924622384240,914746799808108972233562450759506815229041,75530207811355952999785152493060537860115417718559742342929525,7493731023891333137299940461641261956857011318,274499699350615443365802971245025959031,2466267943766762339862671662200,7493741914255329007830958923515170754182454394,56377825827973983313019,2198814858282345348292493909116,183777976978065778931407997,411048357058066157857315967,3367337155829698736953710189697,61387797015938465481084643223361701275150370086019,33102090922442304257551995165154436,61151384419650298246720495578549460102,658851137381501042017714165458304762813585,3109849250008075445639590812819,10385792160306032856728919042071700,61387797015943117941497542820394228473341380009109,3060305056791571720208559119510,631625222361400860412625312357990850501783,7493709241166497477164406695743588637710949529,461842574390338143584492698,502946052257235535524502683,25069929847608789446143348895849628,271840755442217187708635586353485257892,10385851610443909113157687534591141,25476925075620418874800293379218598,2515719046891646965199987907751,3723877189608089100496201882792,1709784646780773366659653855012436197448873,664292329748109851069134687919590429301930,372361697218184384223157419,642511599809138600658772494793726065515692,1236242590072362033366382571112953186400325769807600820,411052931922660649335397557,914736162332823633718355477418294997294263,85080409377196797426483078911920741560,20690375489098811951460039561321657,111663265045577650314176588846922341563,4040782583748739252703300099261,10385792160306032874743317551553727,2535592586410618531096072559808,3367314185206000234111855008961,156867889680276666048048673754070785218,2525689066538228616156698188995,20771693319791555742423152992591044,32210130306090624194549959415241926,18553633267885830609796099761247642013726656605062495232409691962699095267,24989731256170639568638525653818597,2535607091896906265157354626278,2535609509748563508813944888552,22068182769256617980728024725069033,164843826037883282476892970106532142314,139584067074203104845741877975860843308465526873324,2535592584787124941610959248621,229719520423795522978684142,2085376634133427448864734889298414429510900,1236260493467419358197374964259120757798777013348834553,3070215825937757376390993779963,274490611761449387114373338842778410239,31879288760580645821697,1017734208349350511941552503373588402169571861363629316,309522350427382523064327430,927939547840931902482632218132284718570911754818297095,111663427324661520451253970002671443209,274490611761449387114373297056504290572,296219591114641966700993806,85080734143412214383964900943617301782,309522645611279106643565882,37193104151254522699070,83086648671658894245569278919528193475,1851221156783989188807646457891859437592024,51428270740484649876042310235523498396941512038718414154276314,308310915688428876219194843,31436620943808122166749,85080734133488140559410610212701117927,3763492480381300654490329718248,2278081712621898145692877331945,144901268014102835470890397018098179562,33748837857489740603412924434013813099436159948287554340724219,10385831759876343176705040727318014,631603954388920033909855359428586725711359]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1789480342737046598947258238739232114042058102689600170917699242107206868564627226705409957591538170275850155293789352025678806790539692999274433411075400301766115483633278895325262867678482899146581397481207392665255475562356744119713903716712292938644288678422403518715371126139094447394369140753070848724442027143439044495971104519889387177453737099949584920560305224060053082444092408152250110606446346486149830242588663976136534262124704246897603820178555446723504000148264578072664415671253784374580610033433642915169814110170124018053866284067954540600959267168167758237028526029766159399134117928332691650774196675952227701603386070535382694990552109753106624562397782510728889442989992141831505138650954422908441909196928082975383825335167330911823511994730482220212618058639347133382198093162110309323113117575245777514096380720257878022181004292660574677872534290939439491244024399072982114217093410693728832464971172576307685998300351431996148535033026710892853211996975878016591541315548495765010051911096549131296884996277822179994227206190740584605378703109944987354185304607570895104735375716253024595783254162117900588706870221376465114866438693286405940955703807354862829615332337613444442907109209887568712483393381710866396674885137516898136908215909067399667484142207855351487956773635786061210247831093373679005980713802484010953454939189803494798506563696058695197989675054550568020197505171016856517948095470475622879663543203908117312117502739032486880984062964520813645625769883732151963091246872807952164968253566708419218319949757802208162974409309959172784796067867500368831192243392215119338471639543661044310330115110884513496285976629872648982845728011081466263228273194020060073786313045431466668283592735525640223381684938343782733480281054350775123294876852454003569587285435332476911760406252108282547063506525030992222232249542902765333316593904331419573797417309267693001650672448645315571345675249122321854873910316020435041729498674723612628922113517212062048178714951653423496826324676288531368859902323297239588803934852402129172897788461712794125143716049144141122302089403679180334378682794066296532710365267816159568100492277437379520312849552411452562281747304825468593153694273307028127258151221248519623640771901243320504750568263421867886980370485756354860028965800752130340187278433779039322109440221469403171036524198067221677866089797241672589248832691765035528304146056671260316487820460107697558658435623631139907741572039316963071584714330545228772212014228555463553607105424247015449404390384007777344328605649505236764384372497001062468508800543197345411682934258721487862553027886832129102676083346302788823742615164690469737051692218545018062160616431971569091208779561568644008612184606191738373715371015475278287337036065832118531188877771648938425268617780112234531392239966724507028750078673117153406600961671933222816631479541929500435900837341962847181752256910169901660220642549528787012989447969127603618926463684791727980074917454468034567110861641796300949216877804665223377492914508296016025092564779231771607156831418275460774893519924782724642136606425227875235827139241112680188172408490847519010318343383087241267825434820638929418738064122366750321356532983946855224934413041664837696713470191013521937276050605374648200125408460587173782306701742730720887666640983705678661216381648209864384596948864737617688661657690444232052730327273359228010788674362037)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [28558900509164714169720502517014017,2535602251470738818253036756488,10393312517625525645028862441986194550702743056,2535609513290428392381191331353,10385831787687244820025515302493724,421300393930570164727071781796739840806903296508910793666402885203,37634835038960754892377,2535609513438434760912161185413,2466254644403037698921445203591,170161386652043613252377372438112804543,220049294332211507429121729,6277865077702385697081249526755282998587507282447298371270,93547479508735971515526111304316860267813370339015,3763488853161210035821440048840,680645825918229661659851106907545137880779,46773628212513748399704158986458145880950144900813,2416730996874286876269943594702,3763492480381408787072150281935,10225313145530185322490860937498523927315396635496590548704,7552640922260075153513903722148384711084315606408388353774,4119731183410049236707577899337038049552083085648248119038,17530454754501486572843686926658992231437737731,261206932189061450054485971530370948868,299838398426777032959729413,1034570063735885040519894489866705799749386,475120244689819433395429131,502896873064084290810545749094833958756606878626815794,7601680779201560623214167455158103426857528876508799344471,5709682307679341326540522897577921457736130435,1339498958034477301999706242413053505904516,51427902905619803083103451664461403466163059304658972376473572,374789290035334453407752165,18421450109367996951436727599666511014476193767,70525884641252575978917860061091008819107863437296,150908653100413824724937297082076651910556578029553,4119731184140978319749237391500562366980346146493384826879]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 37051247884848399006666405220017316400262312715691606084311039829192575083311079821897876378739359796233492574521993368477739599564026616702838823980488166243282565704367546206511950799294687182106473480971337104643169406600630879981249465856439903614089052032505185704560982104700521458362127004083204693552850971388537019051029479458161354663024974855670617083776726499698052170750683151432082818146292394353383529152730778493652304888509070714265427497138617992643073447646248806468724323431580758148261146992353755641142756691391485268420008554436818438910828529143748032772355519374549665865674053519028906142343876651022110163758886423678220454922037909800872139363063821731393948832470701910988679036198844773687498130170056055759308175906885566702225702243562725227499532229013616950442883237540388644694620746496617805120767717449060020245608277109857378492681801551786529329947382689400722224684462555298080691801396962922664346418378037131382538080819346003296687819458618662654401231782502884171041139304202203745064622131603408057521548518715977926484062537365360683463065493365706102592565970750832148712238191117381338875957203699772486240488027295068723789197977306400886172969346871253492933017710322157317431425136975616826848273125936187876273968110156614865578121668814185863855479825477976641296762017896609691077515910691552781791728672786716344420625271412929378964414994937046901804051843616889609307450297989247860290258483952092784141456017025768947942685450124958797067264073622893909296587152299802628060936894227021306353621146141389597770798402671889761660677494509125140442010447040807776774574761496737834701745136605582169106386224062115855106552384770521935730719849962949567529456835310359120389710309988652973039737250329847660411449038526188630973464646504759799831045670736460170482971646323671263468367799688325061592787637128361030647689257936841136447249472184149645847646988147507258909275876950318032012297689332140834969710180122791276761411928093154499058479424924832928179005433070720466419446940687466881004617029514475613644338134578149027650714234325055612337684738625222002736023697469469908134352530074227685967579537459016635492045718723526032469426688768351844763791854416211991443171962637347335241935269452888765015963872917823986612321871057237235602310146803760461452182279016625488635668533150515404071470248463110451567887310775611634370363038381590209124901251082372472736869704751444153149832382527162387957193245240234494041073846122182476816545438847880397214233551256540685342579019824558356278850109002878602392722127036048290106131198000159358947529862298458995296645153642332180764134006570405762216643033023871118714121639379674113625288811168386001156773607531284826513713994979567045535177588746303847627815578609062508000524026728320015505667779239027070608866507492242940838473626610991130930061460408344128858619539359109330830375703406091980265167161615943100531590)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [49820964732647824172709642991090178371092645433971571143483429,76735950926670308411697885165700934310487121417098577856897062,766335471058186934636584694153985432776093333111873580,2535573237251068084749593452589,30830530399284500387288126004830257,156867727846897155285295531647311290418,3060342537476944861391972245555,10304702135968403554446448228343862,252571818856393613757007678943158771768,4169533176896058677164711747642,30992789678531565876379096182628411,1252388663348096800523136052688968752570429,2069085621009909248112654954242737271906369,4107749086650343491,291384330431837069465755716,309521760167611957566513221,3119749143987603480730615816265,11419337386788614382557802155046239100772556876,421300393930558192105703406648038572307352122346644987520612212818,1248207171085227671917806529496052273163764770525093971,1393958760278249887178221021078019966640213,3783299521305122723869572931671,10323392860145602209425796688877541794397277446549593596004,85080733895780679736624040538289250410,502895776268746819076542077066179230188908804988674158,75530207811355952999785154487308288673122601502321500041191535,10304702164988673883398495185707121,1312285674331507567761261495092185075556466,10437935793404823728946753104966368243311976564,9342595713991433340076454591501343916881284408352088203381,421299188408233000653961437453639889812238120067550927771008934008,4659265407189846846842608002952453046907842311395431686272,30830500685095894815801069962928258,93546855033423904722652987114241309635219910041732,11419293827322010605549227276090357240441348230,2535592584787088897419703754887,2535573237251068084749593452680,766340951600298191234315966486449768068492714935853206,18599518476948155170718102204747026318945591453,168830942028632609317078740050549940414,2535609512109836771668075192511,28272154983989957357637298917025570541125362188047086745937442978812305634,220049293773765153635180795,113643171509142219110277839052730349401980532433184,6277808190575933308404446383150664603127323082299695604035,459410260377588336681722180,147559967434218918583569497410671747399,93547479481514711795524708476846001986498041487695,93546140995724400983187529319353700881857415815513,135416073298304024536228196,16530282385046878003557,502896872974864981781589204472529964974764531283861862,93546854799281719004105766801893597602595667714420,1897351106578013047675065134843431709961479665974395612626834730877667413651792252,10036549595109872388946693970915414231153582482,28484637436072520851939,231610242070783762319628383709835044485588367471235643374656393023985552237046,170159358411083246166621293495095927288,170161792300235684367072180365832233466,93547479481507398039404638424436410551661383918075,51428123599955157754766282777992823466172734443965125563261437,170156843362574578861721909663309242878,1350400622902339853677484670033586063417855]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1632449805069180627665909839527234953745522089705113986936706419029764175592059870108246277874585498839934653657383095227462788325225326410920583648660443088607156470702031177493162690036308829685916676343810937296685130006299477935985570256105680299975010531538418069252539378079520093294210167488593426458605241920711965388494869254602541173992547937019060057393621951283178695319225007876141838648144122397574917969220082856179322016720600887236668431661500069177976822940390403502197466417075081962854617331091460755898727044129444608173491160633989973083874068907548830460611790278454556243402874313425268853745123889242158998737587802087680839283226377632423201778137330667989509952384688829947156901651520094617204717067082661588202130357230546934359145917769643557406938967797982302972959215454097885378377133873820229280614727029196424993110644830754089172823212477254816553563315825417652836521657485682246545475055932778529741524859669004094044093057451495498364880469461829629579014056924819784742294767960294608719648960099481397166172232948271451003440807584877502278941108667022423260798895737304990541673008638144441674003546345384658239640510443544246022248872869103552757117986739430522777748786707672109143083670271890089028411404781476986519868992108030792296287591855749179969095298092370443862130655781999215832867906813703585653436188932004880069018503413881485826315547380244235623186337687044467736730417895537250346905459420630787640141385926998677949365502501343040780919270092608947729363338435991266436400905944000463611003665314134671134636865697141588253055977670332646067362309078105748497754810791042203520822952135420202214441960758387962330312965691106752088741019142346085967816944427748558540126849982887353898184967112461256528927120444965195076393891667154938355647748250965020389583977735943139784813655883972902826947717818640138674736175860955651411520607928795080906654889701620810649634333161409496025916298507043015450795234969806939194510615469826962985805969473112180958092148507628646334760041651838421637805066954415940691604801311460734280677372349412090731926727369377854903107161536519978467156606903834299710364562578995326582339576898566249751462441523050811193500484198580996478079000665543391597839499305760253183486059550538715425869588615727685192317443579402127320877728969573818243810815775397760509561015058353009866910556888033279874397332319954484716473923162790280677842084034661658917973303283714842831606979102994038928286658193670495899097306727775367737313433158499136262918637972974861844153833471246190515322967106435779885406862011614109167400421419430199916738875380699945686154888960456339186791258999431113686312443508984729095233064875893689415033018507095472026602669142347899732207884996380538969006673308112525469617898534920651606381110268530136097171439801465031435235357283958287734550842464307465188452613189424564618379030344730551059339498258560409141923715682983352621339094164937830627690663123360426201171735290355327180378342381656417415379266838856638)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2248733440337309546491374829143192973845068,25475944474770040463735069931807423,51427804697198045662449224770770244466296322168710695603839821,84416119897857998064331911127477560164,51427804697198045662449224770770244466296321394062969440871350,46408252781406274257232352597420301046447243961289,421296576079446390066784054769991513588870949685422394035015689189,1043088755103483425073103117658790470673579172947342397997391988869064236523141296335863620607]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 46867093200369161259677736375508522516102805910149969332614943149828119546785389980190987629120953878526120708670661372988392894787539973352260301457104269290791618720805479415577146944035466686683447071840558836412495889502167859612749705125720129764964556170791315309060267138223898477862934622377881838650618228255666795919036158796071954993865783277961971356505330054593343903394311600621518062113015586670996890488101787770293240625511764806256453074498458522621308073202081131399841686025697301126123361199349141061623105924986230135632399348799838425746952372216910680709991034859025590486259055244096924978251776681021798557547498772926642121044418302448089358397091707872832537301836728911546439950831958559264171575442097508486660879204363877120365194132026042200713181824162071610985024159722289894327380514995709483547454709908288441081275147305034985720855349564663513286839730724371964224888184903433210798018235258715704869873178802842133298281744084943850288869954540180551410012175627717935042425239052202149213946628527532383958606453890453030974128940389882719178306324156245190988959342434499050891773469688586956328290921505531125848483389488102018858138758649163542194521367446855832690734676712210432039224901042599247154058257092313458020808946781803965237752417646956978806552725543239829110178237746667307664974653131152195823125269233697073505160577547256283373625167834289615622977256490112434003857319338899729248498758024892913357369408360559212680471771703623826024603772847240312852294456261550533856135259508371749392657527999486987612491878925976904132126968267765962304835774362155762648020578976383029250472985938268868228132137119339482215418311711562182228346851129342870901723436358347758984495967158942699326012014748552664577933902322335078860487544090921561805168772793769731104819484511426086788442515851799046999843018137811002954985092028264653781622765368778021856475309467348718748834478641755276318332837043095708174275127767166827301459969490108011060691659709600467243980218536052995646276147003230573776466873858910138707828278134978400863263346062143879727927495196836639351508841812353824982985678068562415555911597243182857235173754785940202211720759658038036628408969302983301059569841674341970065667191237469347206807939528530301715428551571477321398505120934096055478385147808729560699113361914060095400053214735464113234696694068769551146250923229434917825615667271013955752269844538979969932570174496085004275145713744749841641528892461084651546833842588412898429245423845319840219541452075381538298890260064790743425377258906920739379372368462345164542886981664028528226568716160529654054955579114631298012132205958214128168162730567777785362033956112264522153363538747981849566700492464761773380229062119106856070777432374242984529104142396806025315909)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [6277808190575933308404446383150664607702187670173702333478,11419370059878176119613181171767721653783766058,1125473186451626883978036085197965059662990455236404270,2535609512109836822241314645047,309522645521220304209159224,508494657050107162149857088442306359872306426662701107535371510843,4119731183410093930754780304719981262356803111045466104892,1203323530166581812970786720027760562676797,152369039439114706044654116160754972966050112676926,170161387038329261804240742037704680512,37340155633507915408449,309522645665370691153437762,272037974948632716422620227,308310325320560923475387460,20771653705709708188312407660307525,170161874024146981902586506889259131974,2535609513290716706329354675271,454574852247034997724980296,2812717047605735539791866274890,2535607094258377719380438393931,3367308141019678125708656026700,1267796893239991584389442708557,3050387023611366495348329325646,170161874024156646520579459808666854479,1257893374253856096694876152912,15416433952269241792575318232867922,10142205125085246017967721440158803,10385831759876785952599403114964052,10385851615280202633383372511421525,10385831787685473950608843332297814,10142046668760217489257345684218967,2227012523872751763698230002549306710762584,1312285674331507567761261332962598490219609,10142165514631209120506389058954330,10385792168770284481455795869623387,33507134947786305012361049418703964,10385831803404314033122381105374301,10142413177598518121249085675250783,10385831774387289934847916773254240,85080896432375420562882314982115386465,71786750255154611560057517348058440802,83086648671658893655237433166733812835,8609116776830740130399568658452653408954066020,61388778439314572971385400936145174420943578276965,18421373885451976025779508284618478049950409830,17039816640556232254009918674562183241630753895,927939548242378005763448175676059061773350761506055272,2466261898843615275038140540010,26861305925578472137836,170161873994436420959737380291680150637,1257898212762012445133373875311,4090226434055945436083524838513,154872425163154432493524769242571089011,155537363788557406201129184746605388917,1238057313207405113260661679222,9817854989305323991041999526208632,10304702135972683325216325318255738,10385792179651207171816620146730108,9817646992405739255553899744896126,27585344862694772468870785960682624,128619637832468922403444380767830605758676769350786,61388778439313906978183655429895133689000350655620,153830541060109398760989514632027625364134757082246,1693415217237803623514300417198781477168264,1393962083348219529120825458379667855910027,309522645611285702908028044,297428516934256595875505293,170161387157184809810473328887175849105,111663427720802332284543765438376748179,1393962083591657961967397510298750395098262,85080734004689179900673186410368115872,11419370053895919922309264083928953582079190247,309519988901836724865344748,37487819466751491220771,421298986486512778552197362265288354411835899787451027645480740225,37488107697127642932611,421300193038654023936016335273732043442255410627748088729039709638,3451292825471140296563271482432378626430944029400600050063754090423764,87700268370678623067624172194083964045949404456416,1897368296122273929243925982516551494532622303321962514919026495218442669149398517,127330231031355874565784054110613149166130296880427602582509999755988846709239495385163263]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1655652046585038004042145374182505125724407365625199723683795948091407886148023266502970929152472991366497394251879294930664074689081129243071800612528420890175433106065085692362430192965801423940306817969921566438557150665575879324256828376145363197108688939799443109008584039909253771931512225299402124587596803601746502606927495897168061549665797921623518440646814054387604145875302541720261345385269650604832665183691766802476677530957943913160650571493459477911547196362387663614177871606065392741421332982255217159910696408778436917974976138969748740479206209904378264701184084102360989714496046274387309771858854009275450407863406436575810124131523114873014906986204242618490711572183619161261243613437684228647873980406007199528594981297004382726934023156319790385360839360445821738045923497496889889238094149749650095765208509173660504508014003599861479799296214416223318768624349834475150239958826530715641710177864727518166289672346731464169484125501660014461664183187597203740048630775246371464417023407159375626232306312620280636378020474401168987179757854146059841850195958046996934708030793532182160162013943630756763971118141517209109764026510984834527545415224572303726670328601388994320183838509687190407027033400950958524062870923900430579910750857212329008871964654712957302748242524030238405607625750330144139391713285439049296016422693934433922875035876752079263504574367595748661820462296018914716442089179335611069416156187844666004781803177372398682656397379004690996374456382728578199055875844838430638783309516594292630256327472586224593660307477786639312860715815754289247958062862187928608492978736274153083672554637148917959354434818650420070714083016284411701997453332304201225068336404410582953628759480400598403141999800615418382208718952680735800012465663600297764276803424672218015004502872090841596435774014310643079127037248187164004567282902812281315851917882169334077451515662633240082091857774289937444917162915229799204591446666231902361213278209706875677884597121345417221521497326974042514814215406998091852776924590805912192762447949826232648169092097894531549504736169755348816732881327387084466235396118693890144171570597666002046939610347907967701433706543585277019898636212514232403617014226919170351457419254566361455599251679507760848760732029457536663949467001438190860564317496903300771247710878331337061275703050317545869827707389682458137710084904224094645807223020516201648649761680067901381180834695299727827579019246657903112026759236815670998371960442614124210702077574121508271499917274579794407478290832821196094178707187139594169766038722829523076872151529882399163704087092188912362384534916077835595809868551490404871724112535928466269865301670967994891927293008424270411447199618094495412053638909360558755375356732229657286817898937172079806800616237861596273536091036077649206482388700340629818137069612879422986230898822789387610359988648509381930582086983982231146162174040985281813002162165731884968783560262315443584586156481218248159671174421602770102541507453312036704464088339876086487617657566392162203196336211379113517315452623748577561136663628956)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [155536227834943719758981676160710354495,307089591692840209402734250,10705577402894659084896797758756486894868244140,37488107906035926083254,170161873865671311404612835625621792460,4468072241212073769,309522645611318701143828267,37488252056408374028078,37488252021224001939249,1267801731894731082500184090419,25070296357658820541500835599656760,11419364609377805867747980109156339576523204409,290166991455682784799237946,36602375751213432481595,19797810801536521955141172438148925,10142324030199653378431757971138366,25070296340731054747410672606914368,7493665687683042392767060768374501249753753409,85080409585223917352839868929964549955,93544713905959271507151229705352850466341238253381,295011108070930515604154182,3109852884902137712962876286791,309522645665322302977320777,64474454409112587928980013229250324303,2248670961509864946656350574660313175959378,82962296266054513417852209656301926385972104088198353982203740,20771653687570064482984909050488671,37486918601672763352929,299840464750343664581224290,22717259503954093552173531802117988,1393966071762314178256939151780277734614885,305891440447455566609852262,299846662856510779992319848,10142205128712466288752366194173801,3723878398533872721526152505195,286547594045645037872883564,1546354742123969439025365065422965484169069,10142205174656370341023099225155439,10385851615281973592885236000532337,2159197151871067814095174739828,2535573241235889101223127459701,2535592580064073812629558962038,2971186666981141018193452115831,199397830573228532811082386717214156664,166173459780896683451999504693614684025,70455412472758985807693058785398695802,162184396411408589521477348556355544955,309521760131525973862295421,170161387157170296649817633798845900670,3367348036162021218834153351039,5709682307680071572579706540964966712135362432,147561671156641343425593460808686708611,170161387157173923427276477686370019206,1383073043468622887177580922844172785035149,379621155166037741365798798,270826834672990930912225167,307098446130153936842041234,252573928226992393530623672071119349652,380830082102672624698435477,275656339322847180016232342,307103759801262286407673752,1393966071032097899204625157217247846213533,85080734054267234994841383487504131998,24340010752750362258767647353644960,81756933848534357692519516704634185636,1393966071681323177037031802921384016095141,253897314453056564189301571316102735783,13381361893834241782868318224381178522167584681,203120790380165410546001834,34481215554576197470741272996652971,256317952580916272591185836,2297888753102674166295080216493,2466199027173480712359175759853,373576822404947621430339567,2003742101964682833166003832573516513028081,1677063050133865967326420369519246767171570,421298183017490649057059564055671060755766984392757720902794127349,15416473547005324375427447540623351,2535609513438434789498658203640,270826244305052601908144121,81853548197480079039235432246383361744724508682237,36159672096968040818687]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 54902051497031172878567765406745965501491234447652657983623257679219451819716389852602969077643437627250280108605183421076851736659094985176718041350343010253618758144754397558768441941642016547026468666522980830597501215948375773644100475474754625149348931953837999202503331250134273199767242466233722390050133103204168206833622134228202889195306278446816662963083876467582671822663712695392801009616904816718566711655143623967600395951163784014112364984637475526478144150420874402279483384311055706936105941188060297678968674800222097546161656443311829665962730473034753583676414069029113585785430999285933134366951996541404615852183443217446244605650425169972955039471049487957635882854419016153132434041455372487972062493807471884078128559466789180396478626454731554328885530239877537134670793404574149524347535930965518593020608881022574862058062326487142956085763550530739378666896446205675224246305576408788014133193302622656604104997432929232333750250870227052565277875187357393897308078292089053379598599726963430681844286415065923277336101727420733440643499348642168665616546079039879028436978112681971148424246151164765208419369912605477715397728704577124376642663565720339115447617469778450125169616028919264605035548433240267131372409845595740758566494997309914876724452197240833723071394245266134409598404007555204469241823037201199612907450932765622268953717823478980467611567634033685801762868555986897566125019106693350044281809156055161099309601954804452636491820579346173984809908241124592835268440323615210091808821344155436112197806232906849734297716811072421249247653151796618288357924336741873648962638865561433277854719845533291130414997656135375382904779724658244103024920552976692579504230371436471897280564117197851648886473073678895408987117032742014293250152824338399278577887899214207768494082087360401233056443289986450582762779191475473485540184364307758884543202742102597737032834236778751543237585028161810364596957053087022359502654954881068920483063117415445832057644635057933514397283678510322389757231474913017600428436962405281587999737114734216229813223854732681338367927942514994261406656331679772468940967270308329540106766416819423105093194015188103994473809909659049833878796948697448815606826018765382820488440323365696941180582440474140395923803173660970057311512509064690299474358948442956200156012278519234621146709352002869831663776760372802786063250876441803222694416915466255582304117091375598488953086084451749697024861410788928516326317359058059296016318903219009657979879292228774643326865128116426853504209408794559003973387231189853824903732578766668468228338129091375977366343455279299067593890706466884395017810404510258403293429187693224378875558840685678635359951308669388250207634786613031061584440492724631552975036469951578090045964380417298787382909147080953834855422242380788150148926765467416196688300943380329147053442898702755360839894457644963382482060423448521217475321841374578829073110691641561871821032513631053435027537248099583276520336213897796982157789109459033155533887004834965745138221344484595211684708513827661554328624238165728248800032474668952171928749097572)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [147561914545556587245638548175702141068,7493540445160713799436724301084631473301104782,229723357652880235920861327,1238062155109366094078000539793,24340010752750362510993420037793938,20203617475326897377956381836191894,2535592580064181918811824892055,1257898212318335824243342092441,2535592584786602444881293977754,85080896363065285325252525538802051228,25070019022813980751505098938034333,27452034198080778840223,29856974723800339592255804840257702,991017908940453151090696271043806633404636,3783299521305122776650426034398,309522645683363088960825570,256317067137187540393175268,20771574402584346555100339992013033,93544713905959271507101701223004553440461232974059,37783526007417282210031,2535573241531181121590555879664,4119731183410049198585318980225650814966278724356340394236,170161873905285388086502094386868005120,19554233678300153738670968645363985,76740610311775209225770364081886170601430212764613495932758293,10750249688639146553718824698355012744261150998,914738156174817311092164833128885417814295,373638685084762028159941319873483383991739119931767231948512660573199369414938,2535607093520453959427827050779,93547479546857563224114814024438565137848651229469,549936186327894802680859423265760572123424,127326466650864416303078283106713555227283388343501164562364241222846693565404720295979303,5174099594354032917807671943572576848312838440,11419370057882630324262248054115569312860481835,229723357364614671102093614,11419370061870313955098728020074505029800962361,25475964284228668315058909844973882,1388516235275715175859053456339411617982779,301058836564314606005332284,2416744297862550051749986871613,305893801810869588326656318,252573766245130196340539482967005636929,37488324114027913455966,421300394004129966766758171192498341291254487147639201575126084029,51428197156736270746779013172609465147759153452822444888730047,93547479525074174829221323260233824160571943299528,1043089252366011466356780826303566184195421857508220941433301217084385833867060724359425337855]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 7416410908303129955896325824630260229724800808500035805173528348758295802085111305059907846965530398029072518085936895434415502119972877472737648435594362088927631661253437920793710370600720110681890850749161032058250675511877192196983083069989830845677303484625669732727719608788721080571453113396489084982718405392628946840742487672397352015726021753925423242938679356870361817681912950231290466023546139943371178504632075619181230185820260160460257034929605876839937467003951193536570664886698127887472200568693156665322996170006730588730347500549219844329178363149993725820472784940843917797781032495954927041874219983570959288145725957352346143974226911238377996585862959814041654774066281033358143730708431717423607321152336338094730750032585442710197161895085128323848779160954270503493856841308970302485833308561677513969336309089050858030101644673878558010941813544793821170250226078755586430089574333058224881392057087419971349209607992732299933174939584795283554615420639417265142139828813135082372440812058644450282079414738269933734067448421964428255455941063426043842502386097906965446645565601848535538905260823670575069520932654686007987406534608611295600158382869617047466827129028877510987102792238926585326425662052966701664124448403806829245045620865127434856276523124514682200584706152339906403324714756284617782429875517483830033857761687604101245419914299680725811547594763082782935589962944526093662601311300305017976552439214679056847456546007219782737593273278232240552330534875058715772169877101387145809346769699115424597572356995010605602040695667529343893964920516524975053875421050720981668986002796186352213125547707174337744048276977384465696854413230427916585817150603632212370002974247222340451201660589689119555457509924105482781086192905594595269600637636594434421434038751381071956047737730651374249528368450305060014421161410820147048308736812082975222365170240957921042175341285614728056873915473778799083219310236332729774187424941843564822322883058459649408474006056470315624321493849153368123705784139661120766053006969828360416566139570681541209148859526008702540667391978029346775727325061235996437385160099683667900740221304053985360613239456157980696449881876799058231870759582103681194330924217340474199339092976037280854013470117830531733266919132855064792226128420127372178999645795261648948438772649303959601071860569781042774630965023079404544889147651543590644091279265266555174696804326173087722357842584489206867862930426671429304472068983958906284596305863786202722388251925389534292387567440777387586779770052964618003250897036806995350601936128476154887273488604720443515720843180563049257088224920736151877568889027659212618877157984641220545634796956448767880725239926261738482703559048385853622149870394056480360477252275890693808655998292214777319443329276111033627219805209956363092241755123073212905819750025640099016051651405089645585805215453603905195368042943981364784016854798620280846784467126117894188909065766218197581617040190)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1393966071031850314826349607248140122204679,2188929476283169613557740907209,93547434923551875728039973032189835701319552477905,2535602258554342583554009770707,6277856081061585367431269675757935671780742141092085803733,3451236871687571942990599542338673295040951059631771889372981288151770,19148892559434211855275174723496667,1677052415984866083584231499855657979259721,309522350373323932762286924,421297580415724053397297141476432719917625914140549853615747935186,421297580415724053397297141471779691735918784535002860859295706104,231612230245537288101484495688569045803923160832386019663119509515695624727551]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 732881397114448470382905887140552634365586789547247149126463911936789370868456713741041121552069663565056006411934010505190322289075082376499962787884787548208865667958235581857698475336431214703044357835035026877709893007609491457251244267535480969516789946467507750900578806957244273439064783650095890666791403597703503026723756009830570627006752542407272681951119027863294164003592095540666002983379066311179781449455104561011517651227486910200744214106768707345131511096564735118132603213856113616926320694937845466499121107728116394305964186844726946627087080125840219242613936899387248872838526373236355422182163333947742612652398264807645831017154788814497304514884838799101910117410593149577553470918506353746820035028230096659313847280090569425067325453678274315510118902873765989097679684243071308593722838681722193488469900094173234110641673760429887314186884677825016292463014248687533450671462380068016216107287262623978263533991461723175326512676347492445585291474696873350870326019296792530238203952712342048670919572895534140954542323325247660274298475069932904207495924051634112905750195956916152185843795453201708490064711877729736017221207412477122337523385116753609497435356180362225201344171481293789746042169181758801631915710956840597123171330133949793870644513109963493606440653500882539935579299587312132454928713709690114461122890044864350775481087979548053548923270231115049476390603601597866385686891594658498666467309945901778860300848820626290826398405100619760021557493880277885108608856057220418320448739301931310946916100882371428342565023644578006077898279798614236730933590550417932705442480312207664958633189094117291934312177360155442563671726794641176073314317249197097227712566073324252554569817889002105539668852198322647106775315857836722237847814574012371448494213831954316808517798309569809764484037148761542948931717695378704825657482158531031782586092139489187741408088690943553288695844320012965038441821921236483189209616509424209866045133934983174509311435930651155658483722891231300747484738387987478032820760936462686205394955717073928393393321716923318250476841833527799943386794417492744473631852411935083189424348406265553381129155563921885027293279323882842371998083202253121718444794437602399307672894448215040249507223755153487195299764589018273086681297682279914481287534929587283626040969754113711616974924767164522240072379711846176173488897245251693650048456699851014780446588629401235230903607567783080668418008278914019843027328656922594268761035122905706043379508188957983939490076575940880408499170771008418665488839347098484951404781078256503498371511538371726015018950988228659187971080724931111255798603875852364125579941847003986365324411017645339886252487554908143485811429749991804649931180627058523467663262934286028413895276286073329780737601042909384)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [10385851610442729025953329240059076,6277679483434107957967763186169694850844992165626084503022,766318296317618352186177136418867468883718027443351024,304682957223349409549299186,7699760493816977412135149891628144321946313017084359093750,1328614575402259205255085142789941920673271,309522645467177119419149816,379619974628471217819823609,2387034944959824495108957679098,34535710009978527067643,299844891680778949317242364,469073844055673703655157245,1053687149162968495531895670782103626374708236669562367]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 274587079779385734000622810707779489872998873781962006294081057165600798094210896993963629218452376119179186205489812507912679545335353551229957385373655782461288468709348420669798166545603850213015282268480550574858075607691010013115778504450611480021167358210504634308893577372383302274323100105620379158268617360507315710178835072836043090004728189580600638045016911618431394551421805805575978932663540101992513570738472607674258352191411363366041481283193556710111593098313856659630607390608201591769585290487038422697571544450390693266198884942392213046340992807625049027215219174685855519215986912157747699259987025506919092048963709249119088930827928469558679982453330608770733880769599987875782455519715509730958115514590969147130729679101835301542609882040883738999247164244134840826053936276915166915257764453391597568164979115928253335056297449819979970713386526317431692289184573623435086268331807506454767476920803582538717944349887362250988076853665250323141676631236483574394592154744943206340753372226329375972493751054583222394124685487682317270684513509561729702494240218578045650403115216796980507738464207947029827296669267040872667938129932266841997621283214714124810596084437951993583983370882559248204674180659401256044738947626545255194367106116546532469933338860391548750750612418516281670000147478812362082976601545682844008046395137941376245614635711311362388422713573582191923259074970857081467078233896411007140843530166113032468848817527307349666161169026077661565638530634863268336093121306009372149909263307362887937880652521294615990097853395775982526867208923718821213531543145442334568054510269177852867807791787320905567185183640589722025896473162579303508167885550611662899548278715126443416071027869897435790412600719798683679020106688057948699935814045831280891197371577371944017795128502850050541280787329567191432800789290371647113597737661965397507623296555394516305757911828123783292557089070414340954108142297025445951763325971857699548645300197715818238136410871221532581688021139226730349599762033697183649808380871233869428704253744762943849665432184127944607607440964836040240273706808006814628503951662629733771849314343257707083245286562736118739109411433408160181899159218847018838549529685829371487943980582706693984107492023073576922198094486016172865239172569839149448003289991845128708818966936413032619461143110779190103625386283245834570936624626156647795933115400554508456258846487360585229335327598956048755299212087788687196977085358541163538701626435995402043883163101012244968846613658810428675004964224168805780925488053383227914803285580641669006518473921839641020895164429643418894078367881761792316806822283446448020884961116780948809293750294665814887200984280500948111809026496681715754635573613969203057480487534720993807087590382570897691656960)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [23041778061239887655308564011527684,22717170333585490824870647099403782,2535592584787088871020418608648,309521760167611957563403785,309522645665370679878856202,274495966981184685871136544758338825739,680604615468953804501072456292040583097878,2535607091896960301766819196440,309518217960358054099693082,2535573241236033225218302422555,31584104822205691112990,1257893368645937763517066948127,11419364606718619441972081553227552561374178850,11419364609377968146834271049928504317895257637,2535573241531253205581731507751,11419206664517138791893008950116418564679085608,3773396000990821726650061565481,85080896432393559910628975008767979057,1267801728500530170732697529907,309522645665328900048006744,1257898209957062497617536921177,33832327020622881016240913838124634,2337507670653596796545680420445,9492781785312724356031474748304991,25070019017977687357384608017165921,528176726389724575761953505603520090123875,233348511491945879510560356,64472426158248702742460201314458152559,34156647478486546852604745595629168,37488324114002411826804,295010370147117773814410869,10304702155311069094347716556533366,25232575411297546599930603275497079,10304702135973716342882254030089851,93544713905959271507101701223006282822718143245949,93544713905959271507101701223004481363075985747582,10385831774383895787981550281207424,459410260233473144847773313,24502240263407897550874485151182466,3050435389646270299072333753987,369446644592265,3050387023758976494331505847947,479174069358306724394671279733439860453005,1257849846726135837503725022863,3050406367162404157555710799504,3109852876785516261938224770706,2535609513438434796097339109012,2535609513881156653866368347797,304684285785520988619189910,30107896884559181426327,33650104151658129174168,217631442927400348351377049,34535439787401395220122,34535655960183509003931,23024130987472599821980,30107896891158667112093,19148337890964675408824519141633694,304677201370999989695065759,291377246143471823606787744,291386101679556090804842145,291379607488893422549610146,291377246269623190708039331,291386101247210526577274532,291386101787642481861734053,305886717540441754759868070,233350578031724848552881831,226094956790470441883152040,305886717540441754759868073,247854588057431904418541226,247854587985356718194568875,305886717540441754759868076,475132640253235043298848435,470296936974776526600023732,484804046810152076696497845,489639750088610593395322550,494475453367069110094147255,479968343531693559997673144,2387034943335610193309664030393,61388733712582317708855005364310489873602073669306,166172810664572085596493051637617929915,170156843362574577681022257516464320188,35421856179289668890301,37192905966481294405312,275659880251032605258067650,271852114730560518029569092108069678787,11151712112846314364934975364545932863573765829,6277856101159507720085612164546172667661647275624464559814,718433657341229003593287549416987118751438232874135240,116985694993074488074529166565475364553,1677063049808832362911214730312141564554955,35422018535405177450188,233350578031724848552881869,11419370053892349831959965368837373201707445966,233350578031724848552881871,170160738060650326441935155256257425104,111663751843220015171663143612746706641,13630769658883990516867259380674258,3931900672130203148748774354643,34977837320018503053013,10127233430914857594952662311560293748287610362328900579031,1677063049808832362910771954400180547759832,229723357652880225985801947,304684285785520993182592733,309521760167550375250669278,36602159508052907962080,1125538955943208975303062141538645805332286817480519401,3763492480381300654498920673002,3109777922941762106782305300203,93547434880005701160831852432302100800480444952302,3119760032732722245079463243503,20609245853104566476855253514071792,13630888574881387629948059094626035,13630789516704225927292148277980916,111663427582171182657481267800852016885,78749331284332803279887822553819789746561553914744459527696118,493266528664461552213307127,473923715550627485418008312,479968344648700631291539193,470296938091783597893889786,489639751205617664689188603,484804047927159147990363901,493266528736527943417999102,478759418901152393321524991,475132641442308505797406465,2270475617633979093232008626146389154606851,3852672516847945307928500940548,914763418403618190304482981030030631776005,3892286601499584646455655051014,914746801106202983025056790250848923660039,13630829135621776633729820454432520,111664969342447779731961811060960964362,111663752278976117483106659851211026187,13630829150130953333196330930286348,914762088850747258505439964583460107759379,111665293930341797132789188261496237844,7493747369409863513842288497882876810812993304,914764083017616077932471412492260095078169,2139948090149107247661582876749839974969114,914764083017626002004524628983155258076956,111665456209411159274407334344532438814,111664239264854285348659116995899567903,111662454066129125075743457971095613216,111664320344970261942849468713617600289,114735372272386810201935175732114367686189013675811,70709393678574596820704609122428107478815542609571539228700453,914762088850905768030140802336205757656871,4119731183410049280263054953145054281516055917312542224181,147559480438494057739522135388610375480,3109777922941762106782305398585,4119695259333535964383820913673816473757610841612644560719,914763418403618190304187743048457195073360,111663427819896780467443807188530507601,424357756946427689255055188,13630789516704226035391739112533846,3921997160671600378576918294360,34805288373654612761776108930772825,3109834742898240070094595469147,1154338820228115910244237041698154956631901,170161873994436414613859260551993438052,13630789468342470758209713135038309,345607657952213680777751642566505413172001290882783200994527570869178402942829,111664239245047244425017193807754833775,46493614582774980891508462002613186940633799399215185693775014514452639601,137388647656470295760506162023930515139329158950774,766318296317618352186177136418867470180772312312098680,28272990844371180389678948283223388343816221426363427106556380089064271749,3783298311641217184497502236647,51428098936341891913110030902627453110576040688657130616434669,1897368297448056340604069221920109996679844785957915595391467812366378173182783471,3451292825471924946255373947649036305357925291258042319348312419774463]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 179105859059883571292505155349077548690064660156623903710881762628303098425633451191777836694463259072834266524536197250840685049423230414382245694691273387467273465297183706859601463538939389523224751783552727242866560895643892804499645408940566696920956656586125727453550319341412962277261304192037635102696906618648663022815412827005878196011480289125095232331130181415370065111455787612900657453231958729684848081077736921934833603027739758152528240831733394800122422405661718002212571395561014598687101911221493115253481788762684529118754881553483834939687505610816162777206041983306764665267144046819928632959855375402046598305523230464694678952918270860759816126779309003288635629031419486741854686392737485240487480477557531654357785980621000980444619520342409767380700188149798667961902661078809901847360135043031070147526614347098121990457474877388773199799506336368191548613175693128442231578426508385110983506746747995635529211646004270114840001344790221851160251250220802754758475398751583424326725608867149278964670384415830888263737689275439460868959592965114884874605473466264008323057906482601638454236503441659436380257059175776273878873725825126453089040264078694912423725731735184338458216446461023827965103209636102132822102248010725711856721059345355203285017917467760853815027777277124384173612139103603312013813084290340534571999457678934447752557096251243012722806669466697468859589690292680206406307640988226364738129131011746975569464957807218413608547847751315862235565797098437390011498716420719697925191131659025753496732386364139009762756826346767708990079418486254178342896855803897108608913821558299924066091984313053500359912100814390293105737421430898598229662218793186878503974930267489186244165075817138386166004424511877655581753899083372172460480487132691232341105979455683988650854226507623535976638914691131305782480709305744079646609050650995981309785304628614467680682329548491572979757180204482923885104659435484430052104774284518826349042485846390188104869917921742378573074902166627663889031844945339539745982129463634177087343132203955202254296924214173256133519241768527678665950679489794329438773075941789278568795090672412763182588820612381643287368347330311397044343828883256680906903574860610386697837620240455866443002561874010955552903308399650558409944000009351589123788524225721755750112917419508593855107584521315733576643400165696813262420404832881113739214556049215913683765823837896318317435345749595384629878557497002597731377266375558682448097229182621751701256049788601584240374793954312956031367651309324295814330384041445456466943736238800636264593464950815014820856964000539986833511745442137979235152122047219201561509508212983973236878062865738389021807846652536206929368659496337851703918010435980170643651684959461231495465779676926393062522228201755568532301569501801201626174633570294661664391542352531860371565072083362444000127351492388195414149130727177526279582690673465643979974816980320402053860486749358430699934354274421362250574157636704090749454675588857147770914048645365900246512363808382569946390052372141575629086889368095723129995318047005139274649200583642893930946206782820456075816052801295387526878225494680607170522293286339409339379051315673218347416428926331519013108478510129600421831590474930038873780843400772819404799455471424744777532406651434837545847805164805945237583490512592636128761138893338772408695308407883518944277596532477302194704661597324205722725696213035142189697748291250325412199089232331539358699525822526156472075814540)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1312286338945485643501701921198131320729614,7356481485720707168132987560922963731900112355710663733264,51428098936341891913110026249599271374436495043480780549304381,6277844108440172352674563751171786056449767311825328582718,23042055367062242984571076682068031,3050356800613450082207563690050,37783417921032668590152,295012731564574978445979721,75110144357079076757814538012160077899,75533640721094802847192556043067568333264573338774775142461517,4090256657201417730233872265294,305894982618669680356896847,518642755003768170244354128,7493752813263039111475300768219974982939455570,424357755829420617961189459,2535592586705766480248910164052,4576211425201860703,93544713905959271507101701223006282822718143246439,5441882780582800120676116861285351378241007765,2535602258554919147658795331770,309522645665364093011079355,2535609513290716693142194073792,2535592584787070889605378650313,11240936858418666293953748052032969633069510859,143572851384055723412567124454508998866,30992789678531565426005931521192151,6277847119133723698409118792602698372913374352641509732679,10304702158944044785323150825926984,270826244899602522196095305,3783299521305050683868794794314,2317687324165944296694850269515,297431321127621364546646349,10616428886552806591494512167110823611964240207,309520579431856258723262801,2535592586705766436268445053267,10304702140810157419041726221693268,167497494628030843526889906401918759255,3451282952444899894835276277146410761168439673986904020340165607076259,64474454409112588224182001187087495588,3451190793743219347946514315143490929368350058310499068696340961309097,278084522940468078199452074,278084522940468074441355691,278084522940468082494419372,278084522940468077125710253,36750202129710532735406,2466261898843615275029819044271,93544713905959271507101701223006282822718143246768,766318296317640131587861717061730328472289081375502769,276876482852898336198144434,280504588657459513487667635,379611415068972046080717236,461828406966557793710748085,421300393734270055732999642738135571483760635896275342068273820086,3763488853160849721467804201399,2971207224918288568648252928440,10385831787681637027841506108289465,10385792185696278973728732050403770,34156647478486546852598143961936315,10385851606819492837555239128576445,28272154982344452898398800645640910778685946984446333563628211921539215806,373638685475686191548336461537927899892693585351939896500535432148367876993471,3060848108214357043193971983265411900602894985909239215963350721802925729731490240,137394892082911251868049577824541670222937361002945,1677052415984955215267060047235450716205506,1236234549672223827508869911079136830041354990489055683,7493747368080310880662679352639337445022544336,1393962083753352669225348157814283902824917,93547211562161028175344414271512174780365220524510,39881383658228796870613430416479367647,3050430545678850488929169846753,153552027870888401300795874,29856974740725743986933940524134884,9023836641491417616955254836820492286915566454601953718761,914746799889129648951284613637611675955691,927939548242378005763448037006222480137406120456925676,1361294976529536858080047013021757680988653,93547211562161029392378130639611159832523335938542,10141789177232341332106342524826096,1257849847316485728441354596851,83083646369913287367029703097401127414,309521759915375184396988920,83085512648736286509144013365801038335]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 3888054303354371959819478525706725221999130924070601256179834208117740336970083567233087473622455303497991421420487702389696622095143664390359616742273992005033444539359890387468739789930089174937289161837018607935479204134931161371288555613860609634105576409432620686572201225836742176363524413648639747307132012862067539822516275594025732931342442425237149147250441920666172812226024153822614879824544513760318162636339673556165787551905345638143616422279492798007726994130520579078788739646214682760010776066519803065541876675913380577194548476962847972583787908343736550076220542956971511140982050071420573801367612037253837564680732148579659307937573091364357536114798024409345148475012440267839663682891151816647467796430399051795139287210585654675231598892721120224246826861888934026725347062397820972078904474333112421816743723794320235316380875445282808819829756439021599275362347661818942638396374859843290184914740864265939741830799153080354788955638507872007223649067932091014577117023356654442705042359321109012370002772155394570344296935791575481391819623116100992494138454667519806497713450691715842921297527422004535776208543490740512111480794069577970525992796708018547520966552009697858714399669156151603427712921509342549537237092985094733498837890431683260351238462745502164327037557697199404548845682204151295876622097266780335521901748170849460807401395965284465467011892998697383674492716954290480339220484388993939970321026526161692769585209023459385816862979531270725052944633321301594055160995607034952209720546322665639203383772357006304132705310014455291944283260117685456100371354652929280184967804667086876502821991734580433751582536944410540655664116291862001995598093509197949012297578337224132403267397644634949921522258983642535358796517885332079507655565901524234342444786107324288397812451774190193520621682481210907182367791165154135555429678089536422108356900453806518190764889367380056790696045851411178029618712158412766275667358984578540120127916510891947537864987905981884680622782179785681128258743689619314987649346301719799799979801424416586660212748720352596320678712656975770311486082831850558517553415576633293944831885341690471696053998360275713213334398154640703733467940156539984993578633756555007023753688718082896706158578160220538501258194345337015572539910721979142643674728675402613656787712605485134185148882676351501803631073534946496103197240725528357302178088691099288575687842046479909865197190975312560581392677757618708052615763133794711300874622306147831924077280955657629510035547520427472143351607673174958604740103129350827191905969241170048607538075539000370148185981539305399304389481911058637487399126963363087346948224384565304374461209251226017469654854292703743290125547179940877004947196165826515011018037436897342097232200993553531238747025741316577682587200543749576334561334957847750359257921019491311163161606922334723690159708032185028261508265572241990382288301218955879751999293209929229890361613709827151120966657020717417114580608493089436939375305589775179624693754657044877348506041784572936302216772884956903216485221516115214974047675874502474086900232601386941)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [10142274488417794773575698454852096,1393956765706000319089577135077272340148741,14929656102436279525083733486219784,7493741923562440264548745517979175712957149706,16994082604698738451984910333466970234805006896,927939547974747280655433513662479370962976230299742771,111663427720855531219505499799254348341,309522645683327904588476982,34977837320019845231159,7493387986030963477222981437447633235392115280,25074467702492123420149672283566297952411087560943625130525956212711906690912368898655,30505942512520507678364206554198625,170161792696418813031591399460154126948,36602375933722696135270,290166991725727217152701031,307104351286267039396541032,33059303885329165890156,309521760077478384851759729,30107896884560523604594,33945864616756353708661,270826244305052593585828470,37192960009647294952056,309520579377813059704205948,850117508121090896478778133973230560469362655174931071,42076496920829020067550218250755890651065089657026138298470999011221090944,2535573241531181121590287446657,36750364191111018459780,3451190793743219347946514315143488935444870175895183668733510910128778,443700568943254684756488843,305893801954967172131598992,1295948129870932411318430232417375739130514,309521760077504773130826387,23041778044314926414897535674626708,1677075682668208464557948565369922405446298,34536232493505190310620,44215242056519685328851458433137442761523709424353,304682366927719370751423203,914746799888872134452489465996376258294500,766340221563206829940380081576651560413579825017795305,20771653705711035615192017739723502,2535592584787124941613913518831,27452034149688306283250,291386101481397707200541428,2387026481888719408314874868469,2278081712621916259056560124662,305895277352188710889992952,301058098604442265301824250,305893211515041625350091515,1388510917714734518782482415329369319027454,309522645683363088961090303,5174301065441922004403806398920305781714236160,170161387157184810844229622547298398978,421299188530871571021350096030590599491003594764879067359344866054,309522645683385090199991048,20284846164660239679069400882590473,204718312339696273065249588471487443722,2505873561363520493802665292555,2535592584787124941598879167244,2317700629729882789376825766669,2525695108216388159634749993742,6896603640647778808313998771925777,2505873561068372577628196188947,2466254644403037800099063542548,3109815400085126236027799712534,111662453996804482875762162576744952600,111664888212817828196907773556052210458,301056475002731203686314780,85080896432399606901702925328810685214,10304662541230402149902887970321183,71783180135056067456534819369097540385,696981374102783342633197795423546388788002,295013469470373315278418724,162185370066125327062785783724791575336,3451292818239919097399276833371977186059735417913408805222112134345543,5675490061373899034607966553053367546464126460850396202626587971990346,51426750328290750800766264127842966598866187942301900907393879,421300193063335584440760125770731907283236522055667861427130905432,20203726411631174452468219689317211,85080896402675740247773828800002208606,2773112635984218767575747277664,421299791304283650645304703404355408714370034472514173661464146785,51426750328290750800766264127842976502386502225344100100387687,301056917940763953852593001,28272990834492125875541328435015557765994365111240081257627359049231020908,210377887072715337828152173,28272990844371180561363351672560149834743821015181754783710967592351871864,28558900489821458297861330671678330,20528155833606477321803831685952379,301056475002632243613283196,2466258271918582579717083509629,3783299521304600310704133354366,2535607094258197599580035003263,170161387176995478250344712985709392768,26861594252739836359553,301055737150991461452952454,2387037363106611702114427351943,1238070616261937829774353150856,3909590726132741007,170161387176995479578258060524408550288,20771653702081897495618814194496404,93546854973527561598673256275483733371214898672533,748378731548155963617667630597172458717845322288509846,168829156612010657986584906906528265115,307100218566832089459209119,3451282952444777232326610024060100620076892831315377261867794141459394,231612009564958027054000193816101392120379108901023589221269163861159405958098,1897365582356136147753944821007051079926636356182384425323088299953914839934350302,19554471391804572695708851207877604,231612230569148806808874640400181496565346442496740854024605054145302533256191]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 223576366757477417241217519153067845255951488932872714521123161080501797868263102758188511764572994937813539467992426606434146509626295483188222104772010451097257439638656428965627672783728669619018764956611971738291861672899369210718427413260517569645718803494051105550918290743723224637589522055003936130118396382917997504107049541297841041790520439220313069240396584579874468381997001713740633264986574183287166162872892584062204248777497358415662530587690221113496680260578133001234695756871757141267061887337229197242108416691810751966735247897792326079294184350263974649229456933411161445060719444246609796764745122461468135574178842536790390193150325690415369442655286031664011939745742117885563558731268516138122090975723308738839506829713748629897297471364871667077032675002224693804952769891468741097954126785151171906198162190135661969101801480524151718063980452845079513267967795126389647760235507801263109561398837943581332269084378163989303677846471715427077899277275756012018297421101559383993085560723995762341318981107590981869667249351633714102772276642138695022294567007129032910865082919045188327041737286338290930354088628304023072227305728990625896811140437929144601069319320621481307748030446471279128953938920689179757648311947552886538262856459544078160973472473852310721904048131919894595774587772190438442984023042814580454826323276908769505854790442238953714139044664574011308593423324081058466361285698582592775740983556429861096354078992701419025701928004573587915416108354795240097718377070795333804817043677431078694267804803261520403592922472683385638081629448850180653619463635908833344831655281316266656909499464821576432726781887041798530529787568866869432163798894019471748609678650739444986780286113986504267432833743629668322617647762875766127972280220131521174656047934868457002636211917312763297626720172749062299876061333365521709662624498017099678695741659437874472016170595077781712738848466321743974126649375934933218380776139843152684007145051327045673910367601348579470833924647615258734253594438083670516224067404528831051539011779381944820903229920913819061592115166319059277580718636551964220128791587718200839887297165821687113067295643957343857223752753573901470638829163347706022208695155084604170456293559398645735026911729143548515021719046553857614707537800301528320394295558032788920689929624390044624394063955537607935859474924294016100040008001870277371316919425975650798869109605370495359892183183676072356669857717794276253119578085171601037432874384649444138727614721637556894799741703127125792734295713812904525724309976705429605427915483866798885919969761936315161346381302870928732488699233716124924144328847565710619905285197742261350484023532991321836608732545632893266049918406484525906515923789649765775224484426031924974374452932938628477442770849650766269185784350201660337520203833257257002324178898657281393693679483667896524847405653775690867463719211554461302588542406564991046154381589182698111679348383334079985355878360490119378571168286967984523785227262132840003071958681180613630608119975448686330716365276727888800694150555863038143811870664781788412545825096646619953128796231944460010370267346139367026258632514774464169745007052753957010277880)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [147559967404508357640720370813092770869,2535602258554666862520801965201,1274166737589523807325298773699989377135767,1393962083753946955408824675698272642544884,6277847108172461418430670138373318848007857479882464212215,7493605794662014836941266258860726495650493704,24989077542822864908524257444410633,5263476818994392836648084941240071403140953412,6277733361692101993398953504065556798438549418803108689225,2535592584787124941607737537866,291386101679666075253618001,1393956766030548583309242237212172351714647,10142403202745381798410467538679173,6277862073949227686876552544106005862745978756631704286701,231612340970125472276851914676307013026266903062506276992309193280109893924351]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 381269679507506376405287646592186158630019217092367870902402223857763391651656358959926996399270094126656582874072620743423423113276242721288621696774361267778739196191196201980468950007983616289183510813767537001373730666400814240066179792493558146649315699512003207600034875310752736685140368536067482006120053750033309497970126988429691945096371921324629127416453430901730250498658730839341803922860142345075025122353146923982986611808884578147081135011338146509697015326212549995406225879995065869348094772980459380065116077575433517514232313996286983761254029184936787834491887773246449424777410951373159445312857743398543581133381325596790707216937248512151587786156950496799010713998399836794556033652148505706603192058497883250073414648699222536653725336439173790754452236194682764165745846063226323437630458104499890826689095772037207467592314585998123800411561505499606626721212519167406107112405327396880718634878168204829908021351569853608411175622940781456341871793405896789216531775012993971160777760253430306064239526187250081061641826883159739396464551922551308586945942027005255979803406556157712927929768779236509620224954667480338509667009868340007841501950851666283402342835370202754813524703158831581784708512968638402809800457154986839271692682737181295323827558991938833074671102286563265773969492853525369203178835761528231822401604924461756280763496967985309062642551821070020928028895084644965441847649420564383445181681358493392264277085565907875992737352004494090105133455593729989227829924321875019712840707732142757650787995724190622443546638001607778386392294007820617799954503555210913618266460635271925749704068176784235242660007886779176399359063600300403077068934706388187894773019099460744269166571890013914637506221446414678480043842584456404413109011660669067231160154141153900468216171857225754324114865502166986227513056712567405053360317849717927001767007059179274198726560413960121286262405598432111858559742661471831094260539003457799080717247138354186918491196931829328573231369423272391041821045912617484774632796895941159252402544565903719119308787736196945700816029399290760531953954768744767432888490052871158251462639183215833032900206043423999943856612529011701171890674907841054515532526758043847564289797908895474593251871460584911919564884379624966308096797719007581100134497545311099973114598915882220884863546255610031001821733711732865452561348595266480954936534771947007250376233326502208313871166080940348721349990952488966261174621606873249677542112741823750830311783643962915312552880177694049118259285782832856133922975863392171318451535285698483220348836554804099097628469349927879978205220341124727425600200002023639278867327911491732358656922704207745683523066421503124882119129980484846914012953438601071124243573148175944844192354772238087576466065092332979565669888544715645861365310)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [83083646310483701671978161447878440480,28272990837787755402951603257360153312289274137299986454436822940889560649,6277856101524927877939964213614106524920538429904450238081,151550166658251634968401382553807140485,3451292825471606187182874065784846766322140741445454212423315453032171,28272909925031836967516921451405987414942449123193003907010502252605388526,2535573237251068084749324564207,17526121473371511968435389931468530,1388514241758398520565484958865581285848822,914718218972013301013981171988048269326071,7870416797987228882221728076183288,26566338247969645967098,20771653709336484908462598176126715,112908495214830159832693180036443190371576145819403,1393962078722730698813126376347743590201101,11419337348896609884677131275040715492691982094,301056475146855187855193871,664292331614111342855971296504038770423568,170161873994417072833907209801005545234,19148892559436278196847410905626389,278086146560290300984833814,85080734143406167983456963770077591319,11419310159546394814812980957511556349637703451,151990149131016641729432789303105245419704748373208050933183644771776449132318,4119725192348570301948671635667770800603336030606289286963,276876482798848541182441268,20528284579370858365524940661471033,19148892559436278196847377619531578,696981371668339543485387276937086462900028,170161711725250025770551749556055586623,1393962083591657975272223380766715958015810,9655496677275328908412272786716486,459410703171459715525687122,277157668168210337643746101874524075878,18733540730848741005447914184115671395407411047,2297888752659952308526050981736,204719610572299531364437101500917495657,2466267943767645179538373359466,1154342809940453202769648001584934373209963,10304058361208794047400582614562668,20771653702083520881148302171060078,11419370059878419617507048166926607540005648239,304676757531987801661159280,170161873984532899021816585006427158396,276468068732894526419563147248433855826215598829408160334955984766,170161387127454905317163022838173808519,1393966071681293516047655079942825895540625,1393964077190173592419281090404802507323292,170161711576683920953522628248590366636,11419337386787721639638307460091182028598556597,1012801297335673458017450860827024085006264,20771653705711036353817545027106749,168827047142359740221118980479255066560,168829156750672032531934756180455471041,51428221703620862405787030426618647186910826601488815372908515,11419359166854344964544528916396011971167926247,127330109592315314121736869628347247258937465934305392359181727489641071207948703635879935]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 43863136550037425904526663547391686773642647372491130323404533620757240226673748532929494370516410015709884402995864419410758420845914569562472176431214681243462822724271257628755973260869220914564533247607654628667973577197390277404519914415263650872863702475798658803262478639845402762860376044054354362597448086423384691626296127371143510894655282604015188677969250602746818441614751578094329629064611166117482978441905046134662906491129244199883879041909909387832736270525244532058650245728818385192409233917262347418514922046146328043746973397781981312746833579261551400386809275255652356187129537498457055105633225239570049621118440757496310764569466017004410119648009643107257935266353438362948022201416678659025084624264397361661564250192586643705345483517752053160478868601733466517282063728575690754227702151554399010934146417321181358733983983755156661004593172527382292832881504120598546520178061870665644294901896832852897180237285593263991892731698642431794547405435365354431782465978789299928617837094623485081966736688700788840628640637684086578330077314210623470459009566249826958972037063997170470970706651837304206585076643831336725533350658318847787841700072597276517532694082121894027535901384421911520404285831994154211275471014550892798448694025433630376974978247530750494293010887218235816223093663328848041591469134207625465504627291286759072627654441624064423809620312035148325683147398329662780323331144387804567364010251910847679031634311830947156842511441673033934639955813892013192523530678564823690865330165131139857183382423894572657217497884282241384402367081627444682617116200067052455213669277413002098918302782072642939549924873483826963629343743866317575572627038017161285084024479427479900299103742112034287083712650997826334902291479212378268808179878386400333839753797609720068378300518797450963561793948313286985878536004004487258434712353956517717599983041773783881399722498757889835837134903255162167568184058412125497842725061719879875120417416143247505776494755073997236353174739233476171161828054293262391866480430454191163420975924199772845301037468328724909296968811282731456719282255036013431112854033200803895945247747909987711415024011721961801224919009734833719252714298089559976286002206273774232217973423982609471537141573679328251353166861949699381337731487094174265618352478826792129030642935724593136825163731154096622450891045205541565274765924061207283643587243360272205350167944711248087249184464789217831102893186408952427129157851183457461768458019715002523648835733235828692557419177988283840483084805225727336062010343358642892285000924166298181683401425468084134352833248323252534411296406154865754153959279795264984184981340786305419037862152762229078875860931771258766308830349778718945877375539205717552028312784490573139096345218101562621437263457578524301222156420614679176394687539488703701068641577642094495745205946295088138824253996686549038498016962514468782336714619887609707403805815621683882692210116138545450021496607635640857772635606605)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [6277847119135150967884548695717859956878218233139239499855,9318638540931597531098306001391984717091457945559113021522,25151356629110853625134670737815635,1383031172137560086581685023543450877605973,210377887631161691622095123,42187652739787612981151192020068027531220257986044694067618427688144648545,6277847119135284946582970766896062747938097964794099186020,991013920445159495370690898231786398693734,28272909946427213696044399694599532871090386002630104655055468756380596589,6277847119135151076777565134337028548660537447725566703991,51428246223549516259867204036508052330773793943996531750123930,51428246223549516483048883252701723099707431189955700977482158,51428246223549516259867204036508052330773498309702592641284550,736405378849077439423512943475035046953245218783705551,51428246223549516750657825635069200798136050461736039049247221,38483035828006367829830495902728776155348396576089445991319115847396427690820597196438747258944369377195384781311]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1829128498649479310288702022364341758825228859634516058429018032613844900639652901188864075711731138583366230753567068593011460724919179423497889117781295198111664758249208809080463417962926290606524514153553322910951215966870865461178363465840788598798341817161379680156470232612449416946896918354132379726072596095178613163346812685446086247225790764526147071329834469357313275697890767303118492313902469224354871161107720959337356852813902753571264073319791136815145900492363508691301595960885690527010014095469451336490665496936119927261239311302232129230220501818956349266435225535806777986043201044673323655343814931221230135538057561065391155720894854876331475026575310556365307983635434876491936337671468597844217172276134955128043090033239623826976024897278819977909795062423904199128423606178384346669510837921976297543933516396794390231746075121357040459705860469938564498463835315637368637251877721690381047967867414982528343186307117569525082085427396605612004128737180682898705691490152139398237854623561891488079892315743909253794051965526851688423993115088925407826973560409160348557351743705105823423611367754903606705943965033232271275143040686571814443919766896534873946202821157255827862120315278450610527155604293502072597029672542341819230853926629667578386238268061203453860226471751700489575216086712646138648576599537780040015011280803745024262742361422393041118837944360896153817262782264517743722654045472096086932192107580356526649204772725286623817330004590670363854115539819299282250566042796657810296890892060728647703785116873171294481301702338209270189258007922527013251661801898802062331656341909231677350991721861137238283093238119206999003207219534606185472175352211306404607029833610480507393763509441059615796491777745435673755300792615226904362046329127174382639889588482122611299928897191943276979518798565714968237623069480454206832063216839191867638744741805063548675864849410473117724208065588107578147827629129519555413970304697580956765266297589096481731844366871462171484809051155421505757792779999974118915759726444860358315098939601171768489857335272956695853685221302969459331267881807218256566325339325462861627881482274053871203459073057450874502900906823114305049649559371496456090604978698243818318698831977602156024922994572944462760104977139918366587021927881228069685075537611374724373958342771767881469567913568479923410314371496828368111828245725306214438228413036084095832670914010213128702988646014016821342811505857334714524030439618231653277883510266881219371178600836451658275615458420143213364453106902224077063904352357449079823260436377867323623492852422912761619331283277732245417504329422427527561428563909049329633668658810940518860533689237736100289028523532441735660895911099792844783815511765489438082911589270545315957707622612532795650488958113948589956275222843145243506)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [766338759660052608384344323207746576767204490021354036,28272950386339580583501594491392712720392894664407570271514361580401637970,7601680777009263527600502527661880221238337168785766791764,19554540751509311605326355931347541,128285836937162638692668108178197494359,92816639198500367665961427566170694219709266311768,1383056422114210692681132578857584654170713,20771653702080126247805205861382758,2535602258554702891317820930667,34124498741913539147380996393970409061373223791551256433279100780544604796,309522645737428285728438909,83083889699401363786402350242930047690,6277847119134794264854388644366763977168175073941471017808,93547479508742617898864255077358516107291860417367,20771653702080569330045507106782074,13630789516705997463318542455978886,25151356591633120091309050243627964,11419337386788046386001949106102314921253682121,3451282952444286779875274767173136158381986554273972169566955122899961,421300192450175736243515013660802741402051289629728218768676404221,168830130167631724400008515026475072511]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 4402627347791912149337493778403790767620797525545970126164019666414222629598389145167769566890998209144944223109428053900806079746746129090019888462558900033613994572279271929908370680437026704022238602104927803054016977102280195346377202708445528601146077940403622791502276829323282816606188145887623052965920782992782089011393741056369702051039058776286821901011671570933930042146106696458070977661494111066600778793678458042870503382443926889855740346201237388038955389246938763211100307795535818078592220304253315101690649815263103944348327730122707228339023972411772142555779975687532075512140980641787283283811985021435592207735532720141915499184460736897519900017892081676461908222585284260186945071644793620275280926292897960232335631137915158127255207526914120024128699172727148580904045127835333307723014744446798354886278719734144454161202456450615111070152409053017523687009564066880898140856435244566936462905500543008038555384925686018564996322724895601819087611275941863172590272685878875159280081479261634627420229029157170279068796075415892399835464336668458684322220405408877826130111183944982238413492004509031634029904003007213372427384981725948063659460937964595659908244623088860314399028630824724344123806246844108631743501584526491699300767799305009462751789477437001478099446651761422224170044334037191340041748280702464489540010881027885166975706923053787085269245310992009009870314869025966444351870453754093203405588017878389978785062714893780000282679868580627618780461506995203232208163493088836861600983857316885867675060685959962342246159623681698755872717594400533830578504281673535249626285800104249764147107652690536879582129942759070977274750202951399015270845412795777529588239163462320161037983142180556074510917401777420610353437811797688370990606336517928993281065479442521014407629624225606638262972725619738428445017247003606139096372652123012837517629991774761233338198790840640049304717791549955628258174248673266308543423393879674082845772149953712020813216800988503856266015893032508329765674858681679035466938055779435885588335851949196964426235883488529550704176334423508001168540866619936995305179896751111235830239133663618376360196356724020743989472300683115640860449503600902168352216789215319888578124971802464399004005969558625040164391714390344870207637407327728259444166022195790210614065223907597520426891655776698988123037393286850401223812747881721722502775005353921115116765052639317596916395487712699772358859464902217964995190810004956309980029050977538004841579877452609644852904101302471355375475844739067832201745865257314876869795851558936898410845125192703044814403200153603805109006010276590712398599272689939907370103764592072846407372507968636046150849618402389703154138395970843126647711706279719873212043863821793062679383552612401132134917921137913147408902249219837979380008470201100)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [11419370061872261640904652997054414092800113784,766338759659987274169895503022761608842577590524755083,37340732067859855064204,20771653705711035777321604325063821,373571656650012669279616143,766340221518588974749684257403797409312100462711717091,6277847119133723698411777410903062635442159111892911439076,92815345858720038999825830164831100060781310295319,9991648609033807026233704894711163271781465380,7870416793151525603732425051782441,766338759660117942598793143392731544691831389517954355,1383075040069004451516948769074765649362236,20446580490834266680858313036840253,3451291182176882915976789745745176491508681067736686603186566861864258,421300393930573157882469675093920977970693940930332685301170748803,38483200977827138276907971544507760602980952750688744225382214985537005025609974021015592764867534452970149035519]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 18619050923775543529057667333909600059154416233464806457415171763991590083850847572202845645257529381252946987272998780664958506942862822956228864498862892392245738056692042045671603335062029989407265870883690848103097447214728034284133898438279217859503160649145224038587121423304483674978232429972577795461738709245183738822734285838810996185546088089367570216274151528009342672184057029592780738540435113791540196130600758170744163537856101551761733602629080798427486207087241299338961153672306825406789892017179449288720485513791686710659143333902640960587089899244916158118990886277286525254051006214655904823999364955446191449663398860453492816599596159329835276573649854205982531411214584917930726337194119519839092823610555167318965884514697985535726815202042021600792705086846887119713980384146567563166240068840951314870832381866871428886407366750134464237804160904585468882154908165856498006574408067427857431094717220644530994225258921648211960342637530310091092573277098332046987135264015696890114019685171512762539351511124887143152016152619303727635433831863921093984137980249578233723174031221544555774288774060013077114804475980207554023587716463671311512779944242146250028124502676582450003048331651072318055041059418721691285404101757526430382321911665880551099485196083002958044319458929968393376610488122019476176578413509424063854861026945195856540730770542090744256111733912083526647910830189816665985457542327314908783636484657524287598654192197121820745564497650347254224097872305061828959531723080302499194454467755891507218378762159421226393923387957931226490062393517811525568985914471497660665286431619800081833585508117556670689261356538455147842633204110876118748112460106438945895527154337986499105822310101058299075573882500801618339919853681640511237728471480487483911057921716872750958076189569337196699347955804744726666114564571171222833870384874417480781217204356778642485020841977714268390644176913343346375626548741853025873982524714314728419732751182958727145060104794336353016134830501212538033540662336180887938454519545802330104546202846014097664333771289863015149766234289227747920847586881179876210869164085699051185485648675221060426842515690817676294935800146138697961788713040136856805122131479921879391805021228873723320470556871880379118797805163602160480507365817890850863298661553293435567351129375947950545339342125963703628426582785100152741690209473929721077943322067298579964131341462810993175392785215872353078091049747187563791527561319806357074086193924863954369383247873163098660509084949600496127202602801236195039529210561738680433164813153413241030370997789293412122801728648986526578353515914618344301901140080365513483928952135364200707210993566222596088831068046340198574620136803192479710446381549615875370849987654112515619233503856445887485766287814645)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [2416744297419774144188091252464,1238086333625290016694536683344,51428123617914089205266063874640861698187571775207706467417940,82962296266054513417922992376711206276967438695475988973535070,3070196483124643542324197965663,421287938689357830559877219381131800185543227539743110201437241204,170161387176978552846058154226431049589,93547211611204230880196992043980355478842969603958,9220415127086767925682685063851021524909136660053728608123,7493731031867593359732359251044345037145816964,272039156062703967096029061,20771713137711483451064134688587654,2367224277700580879266473066375,281713662087026933195390856,20771544757314843635122287049719689,20771544757311301860260134815809418,20771524945434970015717219730997131,20771544757314844211583039353143180,233348806801897055453462413,233348806928121008575758222,308311357329288577345142671,308311358410152487914061712,308311358338094893876133777,281713809678923537602330514,305893211514931659154931603,281713514026615199984009108,252695161690665860503715733,252695752581001947557150614,272039155990646373058101143,766338758946254534800476943325026841582442653892394904,272039155396120644710317977,288967659384228521813753754,233348806801969641474506651,288964117032905617276419996,170161873845864266643525698949733433245,20771544714997274860269627260551070,170160494612280106091002273592901910431,1393951448226040374994222245899210830659488,170159439808151766927122387170843967393,6277856101158258774901343015774351847547924512340584611746,299847253152285948957179811,20203696699860567391509100359106468,19148862845247819802941181348036517,170161874024140930927484197805934002086,170160494651914735397178521224893185959,20771713100226813112802274044034984,170156843362574577681130343925774827433,20770990077954348910919051283546026,252573766086606163349544996113931485099,20771713103853590571646161568153516,20771693301655159348601949779148717,170159439808130006262387355836394782638,170159439540714407070973564272164224943,170159439798244619835272414693069963184,20771713129249887617045313239662513,1393950783936590746759344862837563031044018,286547593396996915873464243,305893211316773275550629812,20528066698296133391769594435485621,28272990844371180561345389450634674229723464993169356545108039251050545078,766340221563206821964687578399090461022318379293491127,2367224278143302737035502305208,170159439827960020171019030526900322233,1393953442635971234255861551938457771982778,162184964348595311136028570479129542587,286549217611318491344027580,421299791304238751852790571547925954641308102564644153508114644925,1393964076459937511161893945995532849921982,11419359166853046860616916118951880781259358143,15334700089085503278077434886143943,28272950307354558314006751157055607155551526272032061205123125024576683976,20771713137711778058537358756954057,766340221518327635232865057803574034952583662111997898,170161711735163216163099935720913256395,18824344281917985924757045023883212,93547479530520690030940470139637939089314671771601,6277856081061585367431269675757935668240192275630682718163,1043089252669538660284254314329896573088996165789034544079857846296876769994693592791752032255]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 120525261097800599645081687396225092572400103280794553375181540794626591182191736027503294502472992368517864136581482383172177450417084632783545316886036734286726268222964513886203201232860416952750014083854999732466914256716277066100298397482419769640146960903687057015268989930997055383160838084424647392001830990079293214277835564806192072796584354212169153023120499879569267843441064525718536291957490860732973363539210806476059298256442352353546748645968459344283875217315184142350855525939017957413041812275812360826547563283550826666350008082985989652803206464017462838928548067783267651762731776000973338083523783961660749699286560768250719274542250382071233150307571066138626684238513946650400109754843296922014726969402855271908561646235928430883248048734537607695631879921586266683320064902288179560953642188645078895400356321110564788380765970760343980824937910227402720298693568820185067584478906597216920770766276962045374529414306388698397402119584927744422144900962619804914408577746270152917512385155118558523338114874401185336884471459871860023698659221753572072155820465608829452896263280810082600310500793493214248480967821303159202345433109251227520887733870785783549192557353425558888400515055629104687044379534890897087587196098899374210086367169284808172702697421531024135486920875576159373359532036192600339698411839108065956477440653898979715021871223425498215970458100173439574371410516206470568827820797970198642648818835743479430599573446830130081069336771424588865973060419033951052831313439902252659049706059639374753957390214135298739304907413068279010617193466033259225235772945738746477826965587664000729675050512501205561564398896110364115248990249376608343984199408074612274460429981878960597403783183876796818778892323083605408222930232769095196124150143860007869583111486792716675510030159817173555321853548377348989737006835898087419541368476585725420556472426193072374676217232209003097849585484368842509084230478420553650225142941330211123177451725744655866515741859489907384446582489042891738227359579627213313795723499496688165346036273898124901628984059915603896211417627215520549871270544076529170083613509320124402951220288984795605450501347031356513899860729431300896119176905490429041890238906797190306958568942812550071776974710073866970946250676054940024997403054448118636020067143874208351911418480070756866308705913198737379272811157762121938030691732213274606067433714227207981041245835790064389945926475934354315135661766152287143264778042039737588174920828385576858546400438651828060837157534438017348712779685927715119048847442641123744060424297155283985984410948304677312943589441601911835606091058827551969116311049747970923635467603291622467954537444753325905435999309811565068993620199447242068246169505000539870429780202688863509704847720928030645658305534509452402327617782103693092884108349628256915139963099861397819971709010358612386579723339146228635109719709906000906390191146348106013566569401410903709796056631973105596799376006837292085055929628329552243681050925410284831146536075457843322364607197635174870947734984898471655070324754180700264829177025561037436429)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [20771693327044077426245814973644809,304682366459228466641190927,281713514260802380607275105,93547390327539895746149009457155314515799507747155,766340949771441055724951064355169418589091801024348562,170161874024097409155130092805839667605,9220415127086767925682685063851021525056710612643405021590,10385792160302343435849979581481398,6277865071854461261887840277046926729021838648205581926897,305886717540472544844005874,28272990747274558917360809192694296231694506553888048051480415901630382591]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 617631952481206826249944434465537628223986793321413037021389359546793960616409156487254207989408790971166027284301526982296023563924892731880718548330687212716986248713182974162772236506438771095098605719283030013559675245944377164165036353505949441987105675493433659497320630707881755576767144634346799351979322978412150200028553667614593816112962676394607427307723183252803048833930015285417906172447289005048608180295801797132848472378069015803228881656874591030066293276165748648588831427054521151603759971358049487713106223097955921923491846350329604345602378068249828218837432779920591259275433460225046472064641351005301521084918345667521530229964720858566098644177318518914664005919798767352338381628837852495170301241029743830274635211137225335546776611138078048977039155727763178932155051812622633425568714792759426223939759531550715539386511417811965605725061702270270683737373760701143241220340167815509459171167313900037465462346730178024553776190453245995368364164934656837449902655515202216755529419912237350515054194441939387741464214284692184685362363792712580382088523305173509410318543002148634072604726140780104657878425056317026866380749014793192431586980044871124021646596446174835982701483667958069971645039729741141363801537970270156005251900817277110922263735729199828400062194286121448206700461898419886370120653006172584940821317355126962824583108370901808295169582502328618418618653127794835089944627255494413216345846019288614598729829345084274453810752670515672332873017749624633853274897110485804351419981999399397700423893770121676000227235355631035647128615801515490948378526925223461302177731271987880181660223732054567249598121385074392987531561830207027118845858195575050637441553671741997917417765359296327103986586442361973474881716121093017969789575861615846474127259071945397730266113920901677144040548355625873140788126899686464263897957762909839187082778928409614715529409460194386616873295776760634417198997520232855898428090310406144786101428016314366574195064654884864039179241839131007341947277099023198391651258138677003548465905961841917915712098327478938204203990384913873865621167956018304767608565765234723513931030246741147966157702300133494986445135551985616510033871601029952882588584463619734777062212355894172629403712614968665414119378660080378976661201957342366289323841128653025459285637475465273612142874293823347813702443774165197236595218926848389193356337270195713324628149495246069653269026329148014661921677167262171487234212565802938202172191910244459702065782174425872966886787752938750575227281596715004146184995260022632029440819469839976042940078487587505871214431185618576256349994168208969990681240491792961796228574855471981292639568173894652808546126205360697406754107063725303790838528973325500038968508461674418933845501470787823733086241031324923091377285325640684544223245)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [162184396351992309980552005928030061076,93547479220146613247674690473043141750484487815883,3525793483219680904740319937229,1393964742047530683515466000483927205364431,2831217933944534472931341455904812344705034574911759982544751271033302871567385298,180778901966335336432766123492327703251,6277847121327403423880903073023387205953165180179913294550,499305107032317927720141530,3109858921414632362676747092699,1143446733721359466365405813960576661073688092386542300,307100217774198551819338462,20771653705709264727760941622772449,2535602256783455137083115717347,372367600248352166950617828,170159439808148143839174487611815510758,9168718792378057743943612610036455,170161711735140246277289280594693604076,742385840693990145313567302682274959266196385650852593,111664239264781741091790301547787862772,1245214015731974011324108312612143057262182946686812922,14006555826428095419675884380261888324557980411,20771653708127116943552111371895549,3451190793743219347948706969012897533415536729269596700150316697305854,1393952113407975449334380693694638156169986,11062084381884318655810318692397432282035143441,33748666179067911155993823973263368780651757125710914052342565,4169528340159654442132545782566,4119731184140800104371030197559704205180564569692687876912,93544713905959271507101697590915423095263379505969,9991648611030570191973540130321227653732811580,7493731031867593607325203254264842488843780968,914762088851024560702198030319227180467052,3451190793743219347946514181181128719852284927191984232348348882797424,421287938689357830559877219378473343787894003026364111962881573867,2080038451824710703395553803012014609482735,170160494651914740857973336560270328816,189996297810744137750806841790952552572136223427298591106994167801800953398327768334353398,692834154043572294673743887643200159734551650134734980074346529790,233350578031724870027723775]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 36218828619295805581559439715235345278857941979480533668006786809217631789687056025228007912719518244165024625440029165028291283987297827147534726642148447108227650035518941485160939812016973313215736387897322398926405755471486736295486123850967807585794843452813769939782676965658207353104827168001130699240257442610403601188861516068814570594379410823528617414976851257243800154718191287945104278487579339988002880218685392247992725205209563115447290788314313972931344635368602266268507292077058502972474242232229181521976807731208160983056964631471048711969225660256221078492678391770914653403779158256706661734242041818105622628746346352706149537000884442205113994330080080714352205328786447935386949851130865418192509990520286489126735440079043360452595647764512852458273780395241223631136110498945224845775593675716576023680578096712688659440746987059684620817464046973901045192443984630238954341068477910704703105865295456071789731268399840473968893608111540634226059105864619360511380675428862361141580257272880625318910794148345889866440760444066476827838456547742523427681061626495312001519970777324017745010824174430774094695559743344538472550136912962639453254936638682428276963287432437937103795513215451655665558993610425161590868927301644638618106787058571784237303036561131000637782571802795718574496922054265127958848301640421635628736152442504900575670051912604357750239617874349322800627802836807449626362728980984355039678318294279308359983927205386500409368133109643349885383447859195276407228340781411326462863979711609884295265789867942245858903521440106611731752394080048634823031833146679372934399969786560069117477746824928263497218252431080947347776367952712096933728693169436010677907689040583937690970591385110616502698539718278206728718518857028088078179585704010606549768605593429679423840008419430927039843309964840907810301503382572856857272227164679199570623008498441288518902048085483632992330488320638368878037551871670607985496764368686401826526206402039743109106273351718595642514824369411014115240915560176866685763602278090870589547523064134676303389702135253885071526895143954143911794654169411551890592994710724543479636152365907173601454416630540799201998391545167915211004444975344959964654449787312468306898871359828619799645890366205297313516844105577738375307946491388350609962674674186132499458690693063764202579657175417792839852201770330102142363609763072833308257574803413141944649768059222677097926502153720281393332470357602438938543687856697346964904426430286714496515267476629293547881619736335045837931089459909227395766978443157646249653768644140011834898617877043044947044286498725106224353609256701117749408364848700529798754620189337009337867719533846000805519735337610321663020185171770119336368703439658496649514995957348560608792998982118517992620638439203243403188708766246888782114060618447756416514413979811260240062708632697442525088520857372792353026880511931396804179084738516977106027133)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [93544713905962594739469293466448454670964300366917,914742812935180271199678609555346847581256,1393950783936590749180295699236970195862629,82964454214353806904394902180214062707843304039088575969412485,766318296317618352186177136418858614482609036063589874,93547345415675422063935841258733505860315451934196,2282725275165322634278784235042250403685566726109536947198855619223830405921555967]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 3702683177865887182364722600485597041118419735310940423244814159975785486121768651812537587288126633196395917188610371422419988686462234664410476018424691987189228823664333547559642759994398622213529847552217017954563537321456968981353070086049909309113205591711769437996400041665947866717128336611603814850003645424647534804663937981042366269269812121131269492326779726356817516682543930341067303004023112507430702788519676167994793687705318125902240981614253571693962105256398873236939021276085626428677979979672325116205109179427965371891457859758033826968201919741263501582890022532877782971746770143063900402848616797782721823288418247014099224670838827758891743569958384987590087804954867491137683091349274476634844750945342410169195463340650594690401528681027641688895798014152498994680470429020132374923760442701430881557117206143476344170009503454468255505967537634362509313344410399917298521570217682335072768401664158684892942497365429389883784946040812798335156813232311324863762162136633874578707483145028551885948538286400337834251377998280368766411343678125590290889083919970502493642195916179793640635464537725521250051363036799703989406136776592902730313210284581461103192230375584897805096103473250542722715343809371484207039525434611859022988028897660488121891240049040810362622311465556086972715924401504634503991861184352828211415350332303085113068373692483831408060387415101948459720083876593580024877610771436858386787360622246809557295176723939696112815478121448301559237631537477674815662736533247138707184868438082454060517184441010793463178315565618230031780324116482242811414787897754491996533687625453700916981302716913129148181837900645789784193166752607557872858942517183487224338751974924495499520955848160845606187705458560239680977059871399114652747551018071425514186022266775993047494131409041651009415857904937225643697608018522078710910223680315170075773737492433051093692643877802896615550039463698003945657321810998452812424955780606075985699263113818522655144114593940668049797077760342266455675446609528459785654593048845056476725348777590858799233842451890609045531256426609597389527578897139194724892959902385748774690187076603398562100815331640591859665812533539034743453661314649475607793845794634573941848832419012946112341042668422118091931414578549478089248012803597005008749730674779435230430384978730803388398844704839997118749155640479527292531260298071219369093125010411272067375994352760232244956055848901480883080023222989677457103126414146106583531154293021501970734910711112578624397444992573483217890744114267499780849748377890252347801226862785710314348908639876884412718255045527132846020847627313016497948513362313377281037433237269836423378462387764664483253122653462473087074479419068276753006281767920918693456526213545853907305106112990)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [170159764376221824788152881170965874662,421299789955534908047335106015766719991127019286716290247015974893,23041411575373391781799358620026863,140911798600256461113863753764304766960,6277862078334847772246122850164167731533561777870317996017,93544713905959271507161133225224177463590778750962,766327430881295744872957680266839868244608281108989939,6277772283674250161570828415768045643104834117374877550580,93544713905959271507101697594457756403769407358965,766328527007523743050146333030464405510916218586843126,766318296317640131587861717058099269747524227382036471,231612120114239081358397247468297932364516412778341041873032083158654591617016,421292559249266219501253185881334802107872937978915717364143015929,11419032459223543885144250192996419822324467706,766318296317640131587861717058103403313391814608603131,33507154756036302137985021613033471]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 268107366245445356239329681830377504217447259291951188769658235804157341917589836584062933086671184740785145870824324885712127625780870993024433626035395863832567546204094853159050478203560138407588067707246550525869637626401256055460784264406343391189663653715035868044713224661328153469508514271837758669046295272027937346028323538716914539894622523274888862316064220253161740777050344553562914401309886695746757668929550334830856030496584310048583910159733648472681672307376716135565076380188055342593192728790853679099687857120462928523130128017041394673949707359590267790139910114157986174745442418214370110286811112011749131026504814693673154989757465130909880025915364437267300139877459623538260607700205664323716107042484913739201242242377668192143652691556281143148037047726417962643235235098535735959875732428894174242048935843966811953633013919466296225739554023321844410570049513559120171371810561847622402283206240833441910382840095256244097727245112118056394857404462383701968907290724254541000734641757853578301822116901227015593512427662414694433779965315910448283769680669893001307307167008489046548378532234879502823280374655244351426930818560284899521303956436415364149698735016182856292950193344415868175195752886964846796558737849178465496198676080446516819222553939115587508694222590969213316755607182492631075598578476068883006612452076140176700786735222048566952750147714185486978796704242634111576532206766509925680055109596210984977170155048484348031011622367991016727874727354119652143615342465518714709039138603834532513845515823715869121299700152302504982318980849624213247214207487057558831529235417879929319264301831597444923279955341234845191574426871712674256877754302053010463778538951423556011937530938102083290331153730813908123642424249961591178858194624312473686206378219066313302558092010264681537902529898280927671902206919874170620498874882477021785075731946376902826275462498915421928536989359405743307824621850247388374043733274006627729749488124956931150387703292955323091421561368346957856048533660538054934800459659916798775373872332696331752454692534817812598514568935512329264271067145448409532639735076052173151086328448681187193580205457094756839221766133229206014024892081501763004000036723198617063062641170201769076772856371511486552936624589944425653931517563239532629517896301850548488812437486767721237432229357369249305216609072473017361773528145930509652921227564349843602858101685516819063779078192944532838016114256944149475782982441200393643799491217070832893867955533428462916346951794043370548594125954607435098027360837426708577809801987513153514846239337463992779845627740908162440632494691476261981715319323566202785724380005801681147685481446312642472810687308279228115216009596153338112673020237010787005477783004434904639195974389624728)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [6277847120231277195882725884370623581415952915437963888644,2535602256783293007496530380805,170159439808130009951880285766380963847,111665294049182833010825260013794019336,111665294049197333627226549042778261514,421287938689357830559877219382462001935093374163459453398905964555,10385831804610435425213651778193420,51426750328290750800766262131485815452336819750007451492993037,10142076378112234194503542774646798,914763418403618196356048036860492787238927,85080733846228018282989938826931914768,152003664029781983803677643153738128294788669294609,628634167647028998853998993999039622246447356843273857766920210450,37044431161999783905299,37045295853128239040532,37340731988683743578135,36750364120730999998488,36454639754799343749145,233350873179630049917421594,233350872963457267803637787,288967363497640644595435549,288967953919644155602290719,298639951637062676160727072,272041222350241805456656417,272041222278184211418728482,288959099356295622716311587,288967953793451003301087268,20771663611646397740450655239424038,20771663611648758923692090062030888,170160170064036441412307238702932052011,1393962078722730698813126250229359421868076,766318296317618352186177106595861962563081526374746161,766318296317618352186177106673234395610038510967244850,766318296317618352186177106595862552858891885080397875,766318296317618352186177106673234395646080502125742132,766318296317618352186177106586190260624032546555676725,766318296317618352186177106595862552894933876238895158,93544713905959271507101697581912349109190803703864,93544713905959271507101697587520159307599581202490,93544713905959271507101697581026671191078959106109,93544713905959271507101697581026671182282329016382,421287938689357830559877219365842351463241073092222727825146398783,7700023915606543242744521641509824154454256390735488010306,3451190793743219347946514181186573237317213296627778223963737231902787,421287938689357830559877219382461271164162785539138841106579081284,460792702800265982554192137378186624849440765525385137477965727814,51426750328290750800766262131161138423007157179805479031720008,6277679483433929541109162857867206293028443245653783398474,421287938689357830559877219382462001885556430516836217673732769867,1897312203697076290711644565170758467882132714528642418111479274103109234419746892,231605493615365758143511299454935838790138773839673211288289979934325407795277,7700023915606543242744521641509744364464573976891637024846,5136291128030886238714626251296622105329811044213073290710138424838225,51426750328290750800766262126130684854760502937707046482004050,421287938689357830559877219381129528169400103002498620826193938515,6277679483433929541109162857867211122533507580422760745046,51426750328290750800766262131485894633346799722681835618879578,51426750328290750800766262131485894675659793741061602713454684,510157839519902163818841212854907058928706757994610843957242808413,3451287879315741981690277240851514545355410921878913721328506472679518,6277679483433929541109162857807741643615024742060614535263,4179213021347038526003947215707419229291112691261633254360011149985888,421287938689357830559877219373156026146655118524082734561730938977,51427216218910353161127611841467966577688666331197721407309926,164178319564444616927820742484487850093,20771277303020580972360920670161009,170161387018521018301377924088099784822,3451264849884993283732530073888938529493696616251651999568619901995135,20771623972177255674516876769380480,2476109802076023389428216842369,93546721228952713538953758024637150144324640721031,421287938689357830559877219381132449341461355355305335613626960013,170161468148154593514837871467682875539,170159439758620867171709447248410855573,51426750328290750800766262130755113862102299121115609558534316,13884958791900658656586447298354733167096788223061151571883431634829523189900848602338452457670839,75530207811355952999714367776050648587543349451976623531149505,7601680775913181906546546002934304833847824420500763527363,1393962083753798396558595726045847886252228,170159439610042676048413630986271869134,93547256419612895078190844144684206265074428692695,6277679483433929541109162858114799130980915503148565448944,5621570168039597755018632522862968141346102954134109649502988141512955,59526160735307992107722536411865820166844231983867947832701376237246350104974831117789410868384665245143745710350,20771386245370815544668999317211407,16876985321176862428486895385626897,51426750328290750800766262126211854110884324946151425270663448,20771663593507787809532370331388192,3451287890363539121673223099502471107070359181904119444224335105935664,231612008917848541507476049946225749544318879468237706894563427616281825560884,11419342820671525217530767282361831510041184566,631635856185367139739608831080036301162807,6277847113288073982791407552992326911536521450719997249954,3451284593931008582881298312110020282588431256160888568513139217189283,70000434660649669589877853899952810278059601494693631128928272772168247004211949126358588609516194215,6277679483434107957967763186139868218708786622431052483025,93546141175434701410286198329503484530272796330465,766318296317640131587861717058102959042295773763914228,231612119763675846118260702846259416576486508842733587296811093284915214469631]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 4752023442470952682935940839917128333378327227412864774201744735692654616254778397619120716491069076451269533105326558591890109802692739109099509391010918643022893350715293246419558700702665728331282832873832930893963893875155371820709680952372873850350624586337023324013945387637320175501406231154081233481442851684267224608698271432347111784474827845713185527882147827092732495409388113355852203617102882503784877803352241440281386837918727195894478117369171209884536883608714939790075826010920197681563426888062067770205452264050372997648284436048097632542359577150455512322956945682855520204689188280298255493716807183024951501669660220306456074845025235213075303291771510429932152443738577456249773606243393398491791468930637558975028838116089640327372059017212724348309260228197710772065093802851373142249058819280562316832601259083038154995582825970993600650612992572920338928166715227332179379235091435919681957134749926786380988003230362417710886505876623053465889601384306294441440209391920926403605637737007906962443542212259179954808249850877315700603092494474038223723500066372919740938451734247508546338641581518980252224217644978458571723954365578075399583271406291619175124877321450620698522582646677943864572619808001377412642836175667528905193417290522457245889485700943962650459483074948191109013835837346823455683487107993958346555997965814798138648127969306768215736118387212161765644883214177774936153451423417815568044258651496778347491656675591201547216014168466691052918863452222987795194766303005646290032685385749279151862494797230260091919565788701970800388260103237471162712761781254071206005628592083484534779191223066661938802574947328197451318794280327549292773400412590496755956727920523559040303246017801006368634752813897280467845596427100663623936929721780853935309958900966588176945162745627441938245676920364465402483280539010662604020416771450881815712828986935287808723089629906575529183618888529824787708684013806610375463092921268382804458615881288808488471697392942260605655648466487372433164831197530288613467812619434243418584165697017082105281050287935940821671059842258534082272299712713831322411020823660117169000547194118748536993683618414704825909278314232042209165784832397020624278800280678407244658116429348927447272647240092605475746134519709667449075851988372413387645587513178994119859551627965984768533587828483468148441939556769769070158087822059575710179619207935761712546213742104293095563683860795536022069362722599626900511965631515443930286264169561195785800219641581574362352192700465158865242431845193009358251082109711068978428525766847718617119746187056136404927480025773983725021710068334721319006002724180059840897489459140165915836969046090217351023401894491690307280464076422136771769556621195770567086822767532690374780255210761927454231120857075410958834866899448963294839066346687844241618080694540983398968715876825477075668239321027768924687940775581257838811043126601907134689001381119486672083495789870690339608548260894946303557797834667706068792288892245845472881276161047773071398161026820742574872582312140357724677024676245705098716101305978294587598362285461234556089969668516927166900552314034484591665743608471957090852602218040764178238604358609489786335115922260891012065312439335985095802985977189183636726926471406201673403638054342770849022569460534666863541810979934474445416156931279764497846924046856650920126116830881212861325289)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [11419032459223543885144250194275470706484365882,8544966783033066837932321045562183765342375143480454101735057150239918564780873240543379908905545,1393950783612002820097995264681780341656140,93544713905959271507101697591800884825199947467751,6277679483433929541109162857847389574942716130451228904447]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 21419591167527633576138849129906085573534071556201933871765130899672919880001490011745616724851416134865046110504912894587248934548915920309583463716466166105372019357001999664332923199490878534113145991764336920325784220577388697346391346726681621269086154712264386835859747587935593278609815474225167817409462699752830704491676097563165591422176497607921276162617529098094517927538372793288123518400086139914300002875675576959814404136950108927767917086824100888700413627588327140579558031803454158501260626872170363024445166350756574810557734564854815860106979442248285446184380026070336691565752476499497329575543111729043295044138254326262710546288951833215015933903551481530235058413641638209834396265149924026491745916173282172029332467530240783116821031806108051333002449050146659951056629463835670488415550244659729359035083049505447056367071204557170408160625776085102027189411093653220907125181613014509186391346213865568727577185302763513742148323907744730479463440602720657915992804735028443703676902943690173749095435524091343625212654297209148464758753707945655209994255048989127046624861945987209255162842340741496183289947401291127706075044195042488924050952798136988979437879274986375315072749307205288100390887814714865877661868846429722658788720494716392128822544912866911524153857451765611499946110773951419514604591699240500449386406964155285842079059811522309954946763902306723306700482910987298976790699510699317375012215109476648459781139587883046009834831482446887903089869747471251652965704540167809560638825866239142793513276349219216712016809421300686240526370115398860144984175157564772179983403838094455620146644362416415689619919162172823473529617290788190524590946287707945311549413074829072032983354228737352199006677080597084595977837891131707248905937534495206253453428580684875073254989961940717410450608678338546986788469909337305747529542823913187210916506139756834447166966937411756129738961934074209166576949973173977833545572762923839382736112692986710186107684522763719633734181570732097476325059469629940504978725162876634077602994865360755094543422969043530830718116825911086293762036409581105170927104720499084016830944231737086350271569748625840332752698871237543472556337119154458717779953262591604873639107990895166998528168746845513520762421200975802049160239075680211418094855906810045089126122091178971167589164722213317685775138383279114821698807408948066448882768436582296446243123155663647082766121694092948640203997811038506889513008188902207753119800785791852075665356564292471505622879960075368365867012582065437053832921949162768571011172949745021160332579018793748264098912878455186547545266516430571857925842781171873966196533445439007436742776394191098538271257792336342313861973575354922842249743224600468569309714259358907075064033003119092437990204735301508)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [1393924860745061509417022728637258279079311]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 400 s30 19456 (Replay.Compact.unpack 400 19456 13744346648047848895685617704459734061446883348617001040805713228863035261683640280162232608617999993896538727047459582256590396799402745133558271937811019801385526516702019353207416058943932381080221549134846351609723629612527852737346420202804835808113369500464115479988852689172600232326809947583514431070681498800071803902571318978068059141701576330228817048775316188893404620850764139883194840890010913314714933666729355923798007614285125560757366871983531882315439440053848504474383066333669861517971963546694640772847746467307021652849332428387372127338772254406996111633063770298993466422304453393878398758397055500779933012849699062968786914713327676218898592613831396190650345579220937803222213823693505377474964248928758276766653507057858872328973853552778204056225190884730890277114163864280126276940070564703931076284329979067512560103248192067815171519231649617812006203708525909754391293356477470146777972393515435068664544727221061074867873631211414305532616935933979501514346551068436418311409053906037642785618687376436715249677954817261363357932427793295537320588612671538853962632102260402597018495911021925853917067556173079484165604520033965907659926971123209552805671574300612651833885036260062520423487070015152935808420988698488881929117637054309043648959379075038820689782363533482381559355398368547757474007278789320909150070131385197390161869817374866877230721735918447211783669653775535978551284775307470014781294949614105653156418203223715140238365820117152682590434434080064513422433216935968239948978006264470692805950421232288569401609922916201471549768396081225194632817288009227414224260743421670255849335280364684085483075005904190997059980035781347176669598813076572829747015814299105773050428712391577585326376772541389367501856784522834659537685072140019276011382685252182223274752246936425214836722502541546111452237534082523919227843606352497892594273687399123099218556661959560959825119139516827394308716767784061109288350345705414777049278652996849056048391664277603337699125841322653819110943588351005021689656612227104388110030504121387125590522312651649467376282949483551149386480243436361838020024280691845353)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195436917489048324696929757157417623654197006412751956651016192 := by
  have h := step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))) 19855
  rw [show get s31 19855 = 115792089237316195436917489048324696929757157417623654197006412751956651016192 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have bit1 : assign z 128 = false := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 90 = false := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 94 = true := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195436917489048324696929757157417623654197006412751956651016192 : Nat).testBit i → i=29 ∨ i=40 ∨ i=53 ∨ i=156 ∨ i=168 ∨ i=180 ∨ i=182 ∨ i=189 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195436917489048324696929757157417623654197006412751956651016192 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195436917489048324696929757157417623654197006412751956651016192 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195436917489048324696929757157417623654197006412751956651016192 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=53 ∨ i.val=156 ∨ i.val=168 ∨ i.val=180 ∨ i.val=182 ∨ i.val=189 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
