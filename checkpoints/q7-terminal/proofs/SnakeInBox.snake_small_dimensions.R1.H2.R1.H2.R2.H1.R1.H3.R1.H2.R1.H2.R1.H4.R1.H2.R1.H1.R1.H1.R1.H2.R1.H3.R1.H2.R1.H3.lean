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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 2348851203) (leaf 2348965891))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))))) (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 37933755179011)))))) (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 108311358775427))))) (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 7231862348606289805445) (leaf 39033266823171)))) (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 109410601984131) (leaf 109411004637315)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 22541129293829))) (.fork (.fork (leaf 22541666164741) (leaf 22541666230281)) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 84122371432581))))) (.fork (.fork (.fork (leaf 110511187435657) (leaf 7379454313395251101828)) (.fork (leaf 7379454317793297612932) (.fork (leaf 7379454317793767399558) (leaf 41232558546947)))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635)))))) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 24740152582149))) (.fork (.fork (leaf 42334217674757) (leaf 81000833945388945089052676)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 112711552868493))))) (.fork (.fork (.fork (leaf 112711552835717) (leaf 6346382602072256233604)) (.fork (leaf 7526974222789667537028) (.fork (leaf 7527046286980976582794) (leaf 7527046286980775231620)))) (.fork (.fork (leaf 1171471) (leaf 25840603766799)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (leaf 18143082831885))) (.fork (.fork (leaf 44531361882121) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072136) (leaf 88520417992845))))) (.fork (.fork (.fork (leaf 114909770817679) (leaf 114908697043081)) (.fork (leaf 6493974569610265067656) (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316)))) (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 12645793161219) (.fork (leaf 14844816416771) (leaf 45631141994499)))))) (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 45631276212227)) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179))) (.fork (.fork (leaf 85222151577731) (leaf 116008477155459)) (.fork (leaf 85222285795459) (.fork (leaf 98416425328771) (leaf 116008611373187))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 29138736029715)))) (.fork (.fork (leaf 46730922074131) (leaf 46732801122323)) (.fork (leaf 29138736029701) (.fork (leaf 46732801155093) (leaf 46732801122309)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 117108257235091)) (.fork (leaf 117108257235077) (leaf 6641530511650192507012))) (.fork (.fork (leaf 7822230220957885309074) (leaf 7822230220957683957892)) (.fork (leaf 7822230220957885309060) (.fork (leaf 1237015) (leaf 17044108140563))))) (.fork (.fork (.fork (leaf 30238247673875) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 47832447000599) (leaf 30238650327059)))) (.fork (.fork (leaf 47830836371475) (leaf 47832446984211)) (.fork (leaf 47832447049751) (.fork (leaf 84023517438318590189256710) (leaf 87421443301523)))))) (.fork (.fork (.fork (.fork (leaf 118207768879251) (leaf 118208171548823)) (.fork (leaf 118208171532435) (leaf 6715326495144419672198))) (.fork (.fork (leaf 7896026202252887867526) (leaf 7896026205551422750854)) (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 48929945346069))))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 101715094462601) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 32437673615379))) (.fork (.fork (leaf 50031738740763) (leaf 85232590831888008332066826)) (.fork (leaf 102815008776339) (.fork (leaf 120407194820755) (leaf 120409073901723))))) (.fork (.fork (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562)) (.fork (leaf 8043618171440365453450) (.fork (leaf 1302559) (leaf 18144022454295)))) (.fork (.fork (leaf 18144022454287) (leaf 17044242358287)) (.fork (leaf 52228882915351) (.fork (leaf 52231030431771) (leaf 86440483642843358226989070)))))) (.fork (.fork (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550765582)) (.fork (leaf 122606218076303) (leaf 122606218043535))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104918) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))))) (.fork (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 18144022437905) (.fork (leaf 53328528793625) (leaf 53328528744465)))) (.fork (.fork (leaf 106113677910169) (leaf 123705863954585)) (.fork (leaf 106113677910161) (.fork (leaf 123705863954577) (leaf 123708011454623)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106113677861009) (leaf 123705863905425)) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (.fork (leaf 8264866511433774596240) (leaf 21442960056323)) (.fork (leaf 23641983311875) (.fork (leaf 23642117529603) (leaf 87650737709102135901454371))))) (.fork (.fork (.fork (leaf 94019318472835) (leaf 94019452690563)) (.fork (leaf 98417499201667) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 1351717) (leaf 24741763391523)) (.fork (leaf 29139809902627) (.fork (leaf 55528088969251) (leaf 29140078338083)))))) (.fork (.fork (.fork (.fork (leaf 55528357404707) (leaf 55528894275619)) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053))))) (.fork (.fork (.fork (leaf 55528894341157) (leaf 55528894275589)) (.fork (leaf 125905692565667) (.fork (leaf 125905692565637) (leaf 6641602578041397330052)))) (.fork (.fork (leaf 8412526040113757855906) (leaf 8412526037914533249156)) (.fork (leaf 8412526040113757855876) (.fork (leaf 1368103) (leaf 25841275035683)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 30239321546787) (leaf 30239724216359)) (.fork (leaf 56628003282983) (leaf 56628540153895))) (.fork (.fork (leaf 30239724199971) (leaf 56628540203047)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 127005338427555) (leaf 6715398561535624495238))))) (.fork (.fork (.fork (leaf 8486322021408760414342) (leaf 26940786663461)) (.fork (leaf 57727112241189) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 1400875) (leaf 25841543503907)))))) (.fork (.fork (.fork (.fork (leaf 32438747504683) (leaf 32438613270563)) (.fork (leaf 58827831877675) (leaf 32438747488291))) (.fork (.fork (leaf 58827831894059) (leaf 90068884478223274941366282)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 96218878664867) (leaf 102816082665643))))) (.fork (.fork (.fork (leaf 129204361732267) (leaf 102816082649251)) (.fork (leaf 129204361715875) (.fork (leaf 129205167055019) (leaf 129205167022243)))) (.fork (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314)) (.fork (leaf 8633913990596238000266) (.fork (leaf 8633913991695749628042) (leaf 1417261)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 24741897609229) (leaf 59926403964965)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 103915460059301) (.fork (leaf 95119232770189) (leaf 130304812884139))))) (.fork (.fork (.fork (leaf 103915728511141) (leaf 130304812916909)) (.fork (leaf 130304812884133) (.fork (leaf 130304812884109) (leaf 8707655931444491223180)))) (.fork (.fork (leaf 1433647) (leaf 61026049810471)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 96218744414351)) (.fork (leaf 131404458745999) (leaf 7010555477762724118670))) (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 1450033))))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 26941189333009)))) (.fork (.fork (leaf 62125695688745) (leaf 26941055115281)) (.fork (leaf 62125695672361) (.fork (leaf 62125695672337) (leaf 62125695639569)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 106114751783057))) (.fork (.fork (leaf 132504104607919) (leaf 132503030849681)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))))) (.fork (.fork (.fork (leaf 132504104607889) (leaf 63225610018867)) (.fork (leaf 63225878454323) (leaf 63225475784739))) (.fork (.fork (leaf 63225475784723) (leaf 63225878470707)) (.fork (leaf 63225610002467) (.fork (leaf 63225610002451) (leaf 63225878437923)))))) (.fork (.fork (.fork (.fork (leaf 63225878437907) (leaf 133603213598867)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 93694038668630720082395158))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))) (.fork (.fork (leaf 1515577) (leaf 31339772813353)) (.fork (leaf 31339772813337) (.fork (leaf 66524279136309) (leaf 31339772715033)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66524279136297) (leaf 66524279136281)) (.fork (leaf 31339638497305) (leaf 66524279119913))) (.fork (.fork (leaf 66524279119897) (leaf 66524279021593)) (.fork (leaf 136902151184537) (.fork (leaf 9150418326558640242840) (leaf 1531963))))) (.fork (.fork (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)))) (.fork (.fork (leaf 94905178124557991190806554) (leaf 9224227823600260169882)) (.fork (leaf 1548349) (.fork (leaf 35738222026805) (leaf 35738222026797)))))) (.fork (.fork (.fork (.fork (leaf 33539064504365) (leaf 68723570860085)) (.fork (leaf 68723570860077) (leaf 35738221977645))) (.fork (.fork (leaf 68723570810925) (leaf 106115557187757)) (.fork (leaf 139101174472891) (.fork (leaf 139101174472877) (leaf 9298010295745849426076))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356244527)) (.fork (leaf 34638576148527) (.fork (leaf 34638576148511) (leaf 69823216705591)))) (.fork (.fork (leaf 34638576082975) (leaf 69823216705583)) (.fork (leaf 69823216705567) (.fork (leaf 34638307647519) (leaf 69823216672815)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69823216672799) (leaf 106115691405487)) (.fork (leaf 106115691405471) (leaf 140200686117051))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 105015911243935) (leaf 140200551866543))))) (.fork (.fork (.fork (leaf 140200551866527) (leaf 140200551768223)) (.fork (leaf 9371806279240076607646) (.fork (leaf 1581121) (leaf 96716463925156082222497824)))) (.fork (.fork (leaf 106115691421881) (leaf 106115691421873)) (.fork (leaf 106115691421857) (.fork (leaf 106115691389105) (leaf 106115557171377)))))) (.fork (.fork (.fork (.fork (leaf 106115557171361) (leaf 9445602264933327044768)) (.fork (leaf 1613893) (leaf 42336097181701))) (.fork (.fork (leaf 55531042054213) (leaf 55531042086981)) (.fork (leaf 55531042021381) (.fork (leaf 97926090784102505085681668) (leaf 97926681115943859833552900))))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 125908377215173) (.fork (leaf 125908377247941) (leaf 125907840311429)))) (.fork (.fork (leaf 125908377182341) (leaf 8412670172896167502018)) (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551))) (.fork (.fork (leaf 15503794375) (leaf 15503909063)) (.fork (leaf 14430036103) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))))) (.fork (.fork (.fork (leaf 1646665) (leaf 57729259987013)) (.fork (leaf 40136939708425) (.fork (leaf 44535120453641) (leaf 57730333745223)))) (.fork (.fork (leaf 48933166964745) (leaf 57729259986953)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 114912455614661) (leaf 119310502125765)))))) (.fork (.fork (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 119311039013063) (leaf 128107132035271))) (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 119310502125705) (.fork (leaf 128106595147913) (leaf 8560262142083443753096))))) (.fork (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 817072465783336024931681452042) (.fork (leaf 14698520779) (leaf 15772262603)))) (.fork (.fork (leaf 13758980235) (leaf 15772377291)) (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 59928820162635)) (.fork (leaf 44535388921869) (leaf 51132458688581))) (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 51132458688525) (.fork (leaf 114912724082885) (leaf 121510062301387))))) (.fork (.fork (.fork (leaf 130306155323595) (leaf 114912724082829)) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 130306960629963)))) (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 8707854109071898083468) (.fork (leaf 44535523139655) (leaf 52232104534087)))))) (.fork (.fork (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 1712209) (leaf 62128917192781))) (.fork (.fork (leaf 62128917192777) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 101553901350691461298487368) (leaf 101553310987325458780586000))))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 132505178579145)) (.fork (leaf 114912724066449) (.fork (leaf 132506252353741) (leaf 123709085556881)))) (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)) (.fork (leaf 8855378520966094717072) (leaf 63227757764691))) (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 133604958691475))))) (.fork (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 133605361344659) (.fork (leaf 8043744303020015894674) (leaf 1744981)))) (.fork (.fork (leaf 51132995625029) (leaf 51133264076869)) (.fork (leaf 51133264076821) (.fork (leaf 51132995510293) (leaf 102762089264516544363790356)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (leaf 119311307530437))) (.fork (.fork (leaf 119311307530389) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))))) (.fork (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (.fork (leaf 52232775721031) (leaf 48934106488855)))) (.fork (.fork (leaf 52232641372183) (leaf 65426780905495)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 119311441748167) (leaf 122610110881991)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 135804250415303) (leaf 119311441649815)) (.fork (leaf 122609976631495) (leaf 118211661586583))) (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 135804116066455) (.fork (leaf 9076798002144061571222) (leaf 1777753))))) (.fork (.fork (.fork (leaf 53332287348821) (leaf 66526426882133)) (.fork (leaf 48934106603545) (.fork (leaf 66526963769431) (leaf 66526426882073)))) (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))))) (.fork (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 136904298930391) (leaf 123709622509721))))) (.fork (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088)) (.fork (leaf 9150593986187708924056) (leaf 1794139))) (.fork (.fork (leaf 52233044189259) (leaf 51133398212635)) (.fork (leaf 52232909840411) (.fork (leaf 50033349713947) (leaf 122610379350219))))) (.fork (.fork (.fork (leaf 121510733439179) (leaf 121510733373595)) (.fork (leaf 122610245066955) (.fork (leaf 122610245001371) (leaf 120410684874907)))) (.fork (.fork (leaf 138003407790235) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (.fork (leaf 68725987057755) (leaf 68725718605909)))))) (.fork (.fork (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 68725718556749) (leaf 105180088500219139439820828))) (.fork (.fork (leaf 123709890978005) (leaf 139103322218715)) (.fork (leaf 139103053766869) (.fork (leaf 123709890928845) (leaf 139103322218709))))) (.fork (.fork (.fork (leaf 139103322218701) (leaf 139103053717709)) (.fork (leaf 9298167940976811344028) (.fork (leaf 9298167940976811278492) (leaf 9298154428528259072156)))) (.fork (.fork (leaf 9298167940976408625308) (leaf 1826911)) (.fork (leaf 69825498701915) (.fork (leaf 69825498701855) (leaf 69825364451359)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)) (.fork (leaf 105785658228184424664121374) (leaf 123710025195735))) (.fork (.fork (leaf 140202833862875) (leaf 123710025195679)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 140202699612375) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))) (.fork (.fork (leaf 8265145767599913156766) (leaf 9371950412022486253726)) (.fork (leaf 1843297) (.fork (leaf 53332555800657) (leaf 106389051217826615441096736)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 123710025212113))) (.fork (.fork (leaf 123710025179345) (leaf 123709890961617)) (.fork (leaf 123709622460577) (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840))))) (.fork (.fork (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)) (.fork (leaf 9445746396616225063072) (.fork (leaf 63228831637603) (leaf 63229100073059)))) (.fork (.fork (leaf 63228697403427) (leaf 106993846205060452603936802)) (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133606166782115) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (leaf 1876069))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678058756990325784612) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 125909316706469) (leaf 130307766132933)) (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))) (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (.fork (leaf 1892455) (leaf 61029942616135)))))) (.fork (.fork (.fork (.fork (leaf 57731273252903) (leaf 61029808136231)) (.fork (leaf 108203214782563847118798886) (leaf 131407277777095))) (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 135805726941383) (.fork (leaf 131407143297191) (leaf 9076870068535266394278))))) (.fork (.fork (.fork (leaf 1908841) (leaf 62129454243941)) (.fork (leaf 66527500755045) (.fork (leaf 57731273498665) (leaf 66528037642343)))) (.fork (.fork (leaf 62129454243881) (leaf 66527500754985)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 57731139051561) (leaf 66528037642313))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 66527500509225) (.fork (leaf 108807751488355205487820872) (leaf 132506789404901))))) (.fork (.fork (.fork (leaf 136904835916005) (leaf 136905372803303)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 136904835899593)))) (.fork (.fork (leaf 136905372803273) (leaf 9150666052579048063144)) (.fork (leaf 8855486620552901755048) (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040)))))) (.fork (.fork (.fork (.fork (leaf 61030211084363) (leaf 59930564976683)) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002))) (.fork (.fork (leaf 131407546245323) (leaf 138004616011979)) (.fork (leaf 130307900137643) (.fork (leaf 131407411962059) (leaf 138004750229707))))) (.fork (.fork (.fork (leaf 131407411765419) (leaf 138004481532075)) (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 68727060930667)))) (.fork (.fork (leaf 62129722712109) (leaf 68726792478821)) (.fork (leaf 68726792478765) (.fork (leaf 68727060930661) (leaf 62129722662957)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792429645))) (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630988) (leaf 132507057873125))))) (.fork (.fork (.fork (leaf 139104396091627) (leaf 132507057873069)) (.fork (leaf 139104127639781) (.fork (leaf 130307900350637) (leaf 139104396091621)))) (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309)))))) (.fork (.fork (.fork (.fork (leaf 139104127590605) (leaf 130307497500845)) (.fork (leaf 9298240007368016167116) (leaf 8855504637150434525356))) (.fork (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)) (.fork (leaf 1957999) (.fork (leaf 69826572574827) (leaf 69826572574823))))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 110621361578709332567834702)) (.fork (leaf 110620845065368920025317422) (.fork (leaf 132507192090855) (leaf 140203907735787)))) (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 140203773485287)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462))) (.fork (.fork (leaf 9372022478413690945710) (leaf 1974385)) (.fork (leaf 62129856946281) (.fork (leaf 62129856946257) (leaf 62129856946225))))) (.fork (.fork (.fork (leaf 70926084202601) (leaf 70926084202545)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 132507192107241) (leaf 132507192107217)))))) (.fork (.fork (.fork (.fork (leaf 132507192107185) (leaf 132507192074449)) (.fork (leaf 132507192074417) (leaf 132507191877809))) (.fork (.fork (leaf 132507057856721) (leaf 9445818464107210014928)) (.fork (leaf 9445818464107210014896) (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832))))) (.fork (.fork (.fork (leaf 9445818463007429755056) (leaf 114)) (.fork (leaf 242) (.fork (leaf 7986913395) (leaf 8255348851)))) (.fork (.fork (leaf 7852679267) (leaf 7852679251)) (.fork (leaf 7852679219) (.fork (leaf 8255365235) (leaf 7986896995)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403))) (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691))))) (.fork (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531)))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731)))))) (.fork (.fork (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 66528306159669))))) (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (.fork (leaf 64329148571733) (leaf 64329148571701)))) (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (.fork (leaf 136905641320661) (leaf 139104664576229)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104664576213) (leaf 134706483732693)) (.fork (leaf 2023543) (leaf 69827109511283))) (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 66528440377399) (.fork (leaf 69826975260775) (leaf 69826975260759))))) (.fork (.fork (.fork (leaf 69826975260727) (leaf 65428660215863)) (.fork (leaf 65428660084791) (.fork (leaf 140204444672243) (leaf 136905775538407)))) (.fork (.fork (leaf 136905775538391) (leaf 140204310421735)) (.fork (leaf 140204310421719) (.fork (leaf 2039929) (leaf 113643749955258445950943288)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 136905775456441) (leaf 136905775325369)) (.fork (leaf 136905641238745) (.fork (leaf 136904835801273) (leaf 9445854497302812360920))))) (.fork (.fork (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)) (.fork (leaf 9445854497302006923448) (.fork (leaf 9445854496202495295672) (leaf 2056315)))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 69827243696235)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 67627683504187) (leaf 67627683373115))) (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (.fork (leaf 140204578857195) (leaf 140204578857179))))) (.fork (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 2072701) (.fork (leaf 70926889492541) (leaf 114852675792889672658419772)))) (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (.fork (leaf 114852675792886373586534460) (leaf 139105067049149)))))) (.fork (.fork (.fork (.fork (leaf 9445872513900345131228) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 115457101795695841518534718) (leaf 140203773386943))))) (.fork (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (.fork (leaf 70927023808625) (leaf 70927023808609)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023743073) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889525345))) (.fork (.fork (leaf 70926621089889) (leaf 116061638510497148122693696)) (.fork (leaf 116061638510494949099438144) (.fork (leaf 3162371) (leaf 3187075))))) (.fork (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3260675)))) (.fork (.fork (leaf 3285391) (leaf 3293443)) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479)))))) (.fork (.fork (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3490053) (leaf 3514795))) (.fork (.fork (leaf 3547567) (leaf 3178765)) (.fork (leaf 3195149) (.fork (leaf 3244301) (leaf 3326221))))) (.fork (.fork (.fork (leaf 3211535) (leaf 3244303)) (.fork (leaf 3326223) (.fork (leaf 3457297) (leaf 3358995)))) (.fork (.fork (leaf 3490067) (leaf 3277077)) (.fork (leaf 3211543) (.fork (leaf 3277079) (leaf 3326231)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408153) (leaf 3490073)) (.fork (leaf 3522841) (leaf 3244315))) (.fork (.fork (leaf 3277083) (leaf 3326235)) (.fork (leaf 3359007) (.fork (leaf 3408159) (leaf 3490079))))) (.fork (.fork (.fork (leaf 3359011) (leaf 3162407)) (.fork (leaf 3211559) (.fork (leaf 3309863) (leaf 3326247)))) (.fork (.fork (leaf 3375401) (leaf 3408169)) (.fork (leaf 3457321) (.fork (leaf 3195179) (leaf 3244331)))))) (.fork (.fork (.fork (.fork (leaf 3326251) (leaf 3375405)) (.fork (leaf 3391789) (leaf 3440941))) (.fork (.fork (leaf 3457325) (leaf 3522861)) (.fork (leaf 3359023) (.fork (leaf 3408175) (leaf 3440943))))) (.fork (.fork (.fork (leaf 3457327) (leaf 3375413)) (.fork (leaf 3391797) (.fork (leaf 3424565) (leaf 3473717)))) (.fork (.fork (leaf 3506485) (leaf 3522869)) (.fork (leaf 3359031) (.fork (leaf 3408183) (leaf 3424567)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3473719) (leaf 3506487)) (.fork (leaf 3522871) (leaf 3359035))) (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3473723) (.fork (leaf 3522875) (leaf 3350935))))) (.fork (.fork (.fork (leaf 3408193) (leaf 3547567)) (.fork (leaf 3178821) (.fork (leaf 3195205) (leaf 3227973)))) (.fork (.fork (leaf 3342661) (leaf 3162439)) (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3293511)))))) (.fork (.fork (.fork (.fork (leaf 3342663) (leaf 3424585)) (.fork (leaf 3457353) (leaf 3162443))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (.fork (leaf 3293515) (leaf 3342667))))) (.fork (.fork (.fork (leaf 3244369) (leaf 3342673)) (.fork (leaf 3391829) (.fork (leaf 3424597) (leaf 3490133)))) (.fork (.fork (leaf 3359063) (leaf 3490135)) (.fork (leaf 3539287) (.fork (leaf 3178845) (leaf 3211615)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3318163) (leaf 3342687)) (.fork (leaf 3408225) (leaf 3514795))) (.fork (.fork (leaf 3539297) (leaf 3195235)) (.fork (leaf 3309923) (.fork (leaf 3391845) (leaf 3424613))))) (.fork (.fork (.fork (leaf 3457381) (leaf 3539301)) (.fork (leaf 3408231) (.fork (leaf 3309929) (leaf 3359083)))) (.fork (.fork (leaf 3195245) (leaf 3211631)) (.fork (leaf 3244399) (.fork (leaf 3260783) (leaf 3285391)))))) (.fork (.fork (.fork (.fork (leaf 3309935) (leaf 3408241)) (.fork (leaf 3457393) (leaf 3482023))) (.fork (.fork (leaf 3359091) (leaf 3539315)) (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249))))) (.fork (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (.fork (leaf 3539321) (leaf 3187075)))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (.fork (leaf 3473791) (leaf 3277185))))) (.fork (.fork (.fork (leaf 3309953) (leaf 67)) (.fork (leaf 195) (.fork (leaf 1138823) (leaf 10201653272)))) (.fork (.fork (leaf 10469212167) (leaf 10470088732)) (.fork (leaf 11677319175) (.fork (leaf 11678048302) (leaf 12214255623)))))) (.fork (.fork (.fork (.fork (leaf 12214919222) (leaf 12483354682)) (.fork (leaf 647175) (leaf 14228185172))) (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301640199) (.fork (leaf 15301927012) (leaf 16107044871))))) (.fork (.fork (.fork (leaf 16107233392) (leaf 16643981319)) (.fork (leaf 16644104312) (.fork (leaf 16912539772) (leaf 17046757502)))) (.fork (.fork (leaf 10201686040) (leaf 10469212171)) (.fork (leaf 10470121500) (.fork (leaf 10604339230) (leaf 11678081070)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 12483387450) (leaf 15033524320))) (.fork (.fork (leaf 15301959780) (leaf 16107266160)) (.fork (leaf 16644137080) (.fork (leaf 16912572540) (leaf 17046790270))))) (.fork (.fork (.fork (leaf 85771570872336) (leaf 86871082516496)) (.fork (leaf 100065222246416) (.fork (leaf 102264245534736) (leaf 116557896908816)))) (.fork (.fork (leaf 123154966773776) (leaf 131951059927056)) (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 139647641436176)))))) (.fork (.fork (.fork (.fork (leaf 85772107743256) (leaf 86871619387416)) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (.fork (leaf 100065759117336) (leaf 102264782405656)) (.fork (leaf 116558433779736) (.fork (leaf 123155503644696) (leaf 125354526933016))))) (.fork (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 86871887822876)))) (.fork (.fork (leaf 94568469331996) (leaf 95667980976156)) (.fork (leaf 100066027552796) (.fork (leaf 102265050841116) (leaf 10469629980)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13892812828) (leaf 116558702215196)) (.fork (leaf 123155772080156) (leaf 125354795368476))) (.fork (.fork (leaf 131951865233436) (leaf 136349911810076)) (.fork (leaf 138548935098396) (.fork (leaf 139648446742556) (leaf 95668115193886))))) (.fork (.fork (.fork (leaf 100066161770526) (leaf 102265185058846)) (.fork (leaf 116558836432926) (.fork (leaf 123155906297886) (leaf 125354929586206)))) (.fork (.fork (leaf 138549069316126) (leaf 139648580960286)) (.fork (leaf 95669054717996) (.fork (leaf 100067101294636) (leaf 102266124582956)))))) (.fork (.fork (.fork (.fork (leaf 125355869110316) (leaf 131952938975276)) (.fork (leaf 138550008840236) (leaf 139649520484396))) (.fork (.fork (leaf 100067235512366) (leaf 102266258800686)) (.fork (leaf 11677589550) (.fork (leaf 116559910174766) (leaf 123156980039726))))) (.fork (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 139649654702126)))) (.fork (.fork (leaf 102266795671606) (leaf 12214460470)) (.fork (leaf 116560447045686) (.fork (leaf 123157516910646) (leaf 125356540198966)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131953610063926) (leaf 136351656640566)) (.fork (leaf 138550679928886) (leaf 139650191573046))) (.fork (.fork (leaf 116560715481146) (leaf 123157785346106)) (.fork (leaf 125356808634426) (.fork (leaf 131953878499386) (leaf 136351925076026))))) (.fork (.fork (.fork (leaf 138550948364346) (leaf 139650460008506)) (.fork (leaf 14227767375) (.fork (leaf 15033172047) (leaf 15301640271)))) (.fork (.fork (leaf 16107044943) (leaf 16643981391)) (.fork (leaf 17046683727) (.fork (leaf 123159530176596) (leaf 125358553464916)))))) (.fork (.fork (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 139652204838996))) (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376))))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 16] (by decide)),(m.upC 0 0 [8, 16] (by decide))⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 5] (by decide)),⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [7, 19, 35] (by decide)),⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.upC 7 0 [6, 5, 15] (by decide))⟩⟩,⟨⟨(m.upC 7 0 [5, 3, 39] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)),⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 5, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [6, 15, 39] (by decide)),(m.upC 7 1 [5, 3, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 8 0 [9, 10, 0] (by decide)),⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [9, 0, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 0 [10, 0, 40] (by decide))⟩,⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 0, 24] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 25] (by decide)),⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 42] (by decide)),⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 0 [8, 14, 42] (by decide)),(m.upC 10 0 [8, 26, 42] (by decide))⟩,⟨(m.upC 10 0 [14, 26, 42] (by decide)),⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),⟨(m.upC 11 0 [10, 9, 15] (by decide)),(m.upC 11 0 [10, 9, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [10, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 6] (by decide)),(m.upC 14 0 [12, 10, 6] (by decide))⟩,⟨(m.upC 14 0 [12, 10, 46] (by decide)),⟨(m.upC 14 0 [12, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 11, 7] (by decide)),⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 31] (by decide)),⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 31, 47] (by decide)),(m.upC 15 1 [7, 31, 47] (by decide))⟩⟩,⟨⟨(m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 24, 0] (by decide)),⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 0 [16, 19, 25] (by decide)),⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 49] (by decide)),⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 0 [19, 22, 50] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.upC 19 0 [18, 17, 23] (by decide))⟩,⟨(m.upC 19 0 [18, 17, 51] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 52] (by decide)),⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 21 0 [20, 17, 5] (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 29] (by decide)),⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [23, 17, 29] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 53] (by decide)),⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩,⟨(m.upC 22 1 [30, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 7] (by decide)),⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 55] (by decide)),⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 31, 7] (by decide)),⟨(m.upC 23 1 [21, 31, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 16, 56] (by decide)),⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 19] (by decide))⟩,⟨(m.upC 27 0 [26, 25, 11] (by decide)),⟨(m.upC 27 0 [26, 25, 59] (by decide)),(m.upC 27 0 [26, 19, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [26, 19, 59] (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [31, 11, 59] (by decide)),⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 1 [28, 31, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 31, 61] (by decide)),⟨(m.upC 29 1 [31, 21, 61] (by decide)),(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 22] (by decide)),⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 1 [31, 28, 22] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 14] (by decide)),(m.upC 30 1 [31, 28, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 14, 62] (by decide)),⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)),⟨(m.sepC 31 (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 31 1 [30, 29, 27] (by decide)),(m.upC 31 1 [30, 29, 23] (by decide))⟩,⟨(m.upC 31 1 [30, 29, 15] (by decide)),⟨(m.upC 31 1 [30, 27, 23] (by decide)),(m.upC 31 1 [29, 27, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 31 1 [29, 27, 15] (by decide)),(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 37, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 3] (by decide)),⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 5] (by decide)),⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 7] (by decide)),⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩,⟨⟨(m.upC 41 0 [40, 45, 33] (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩,⟨(m.upC 41 0 [43, 45, 9] (by decide)),⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 33] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 43, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.upC 42 0 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 58] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 41, 11] (by decide)),⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 59] (by decide)),⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),⟨(m.upC 44 0 [40, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 40, 36] (by decide)),⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 62] (by decide)),⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),⟨(m.upC 47 0 [45, 43, 39] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 39] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 43, 39] (by decide)),(m.upC 47 1 [45, 43, 39] (by decide))⟩,⟨(m.upC 47 1 [43, 39, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [51, 53, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),⟨(m.upC 51 0 [50, 49, 19] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [59, 35, 19] (by decide)),⟨(m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 59] (by decide)),⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),⟨(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 53, 51] (by decide)),⟨(m.upC 55 0 [54, 53, 39] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 51, 63] (by decide)),(m.upC 55 0 [54, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),⟨(m.upC 55 1 [54, 53, 51] (by decide)),(m.upC 55 1 [54, 53, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 1 [54, 53, 23] (by decide)),(m.upC 55 1 [54, 51, 39] (by decide))⟩,⟨(m.upC 55 1 [54, 51, 23] (by decide)),(m.upC 55 1 [54, 39, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 51, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 26] (by decide)),⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 42, 26] (by decide)),⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [58, 51, 27] (by decide)),(m.upC 59 1 [58, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [57, 51, 43] (by decide)),⟨(m.upC 59 1 [51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),⟨(m.upC 61 0 [63, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))⟩,⟨(m.lowC 63 0 [62, 59, 55, 47, 31] (by decide)),⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 1 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 5 0 (by decide))⟩,⟨(m.bitC 5 1 (by decide)),⟨(m.bitC 5 2 (by decide)),(m.bitC 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 6 1 (by decide)),(m.bitC 6 2 (by decide))⟩,⟨(m.bitC 6 5 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 8 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 8 4 (by decide)),(m.bitC 9 3 (by decide))⟩,⟨(m.bitC 10 1 (by decide)),⟨(m.bitC 10 3 (by decide)),(m.bitC 10 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),(m.bitC 12 2 (by decide))⟩⟩,⟨⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),⟨(m.bitC 14 1 (by decide)),(m.bitC 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 16 0 (by decide)),(m.bitC 18 0 (by decide))⟩,⟨(m.bitC 18 1 (by decide)),⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 19 0 (by decide)),(m.bitC 19 1 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),⟨(m.bitC 20 1 (by decide)),(m.bitC 20 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩,⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 21 5 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),⟨(m.bitC 22 1 (by decide)),(m.bitC 22 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 25 0 (by decide))⟩,⟨(m.bitC 25 1 (by decide)),⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩,⟨(m.bitC 26 0 (by decide)),⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 26 3 (by decide)),(m.bitC 26 4 (by decide))⟩,⟨(m.bitC 26 5 (by decide)),(m.bitC 28 0 (by decide))⟩⟩,⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 3 (by decide)),⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 1 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 0 (by decide)),⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 35 2 (by decide))⟩,⟨(m.bitC 35 3 (by decide)),(m.bitC 36 0 (by decide))⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 39 2 (by decide)),(m.bitC 39 5 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 42 0 (by decide)),(m.bitC 42 4 (by decide))⟩,⟨(m.bitC 42 5 (by decide)),⟨(m.bitC 45 0 (by decide)),(m.bitC 46 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 47 5 (by decide)),(m.bitC 48 1 (by decide))⟩,⟨(m.bitC 48 4 (by decide)),⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩,⟨(m.bitC 50 1 (by decide)),⟨(m.bitC 51 4 (by decide)),(m.bitC 52 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 53 1 (by decide)),(m.bitC 54 1 (by decide))⟩,⟨(m.bitC 54 2 (by decide)),⟨(m.bitC 54 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 54 4 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.bitC 56 0 (by decide)),(m.bitC 56 5 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),⟨(m.bitC 62 3 (by decide)),(m.bitC 63 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 63 4 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 13 0 (by decide)),(m.pairC 2 1 13 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩,⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 13 0 (by decide))⟩,⟨(m.pairC 4 1 13 0 (by decide)),⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 26 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩,⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 13 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 26 0 (by decide)),⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 13 0 14 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 13 0 21 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩,⟨(m.pairC 13 0 26 0 (by decide)),⟨(m.pairC 13 0 28 0 (by decide)),(m.pairC 13 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 13 0 38 1 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩,⟨(m.pairC 13 0 47 0 (by decide)),(m.pairC 13 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 55 0 (by decide)),(m.pairC 13 0 59 0 (by decide))⟩,⟨(m.pairC 13 0 61 0 (by decide)),⟨(m.pairC 13 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 21 0 22 0 (by decide)),⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩,⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 59 0 (by decide)),⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 28 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩,⟨(m.pairC 26 0 41 0 (by decide)),⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 26 0 55 0 (by decide)),(m.pairC 26 0 59 0 (by decide))⟩,⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩,⟨(m.pairC 28 0 49 0 (by decide)),⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [9395408896,9395867649,36243148802,37316890627,39464374276,43759341573,39464439814,43759407111,39464570888,43759538185,43759800330,28589718409228,46181904453645,151735020720142,151736094461967,81369497767952,310099059052561,327691245096978,362875617185811,433244361363476,327692318838805,433245435105302,362878838411287,433247582588952,433251877556249,50583172648988,59379265671197,182524567982110,59379802542111,182525104853024,332092513292321,340888606314530,464033908625443,340889143185444,393665701318693,464034445496358,393666775060519,464035519238184,85771840229417,94567933251626,94568470122539,376077273894956,376077810765869,393669996810286,499223113076783,499224186818608,57720213554,62015180851,62015639604,57718050869,62013018166,230917039886392,160547220000825,178140479787066,230921334984763,195732665831484,230917037920317,459649822396478,477242008440895,512426380529728,442056560644161,477244156055618,512428528144451,459649820430404,512430675628101,477242006474822,512426378563655,398961164933269543421546569,58794086474,63089053771,55033827404,63089512525,63086891086,34536232497912903700560,239715280654417,178141553659986,204529834561619,169343313154132,239718501879893,204529832726614,459650896138327,486040249208920,521224621297753,459650894303322,486039175204955,521223547293788,521227842523229,486039173369950,521223545458783,21745864801,25503961187,29798928485,21206896743,32174977212080062009448,208931102888041,195736424386666,208930563919979,261707122053228,477245766996077,490440443531374,543217001664623,477245765030000,490439906529393,472846644777074,543218612277363,490439904563316,543216462696565,208932176760950,204533591281783,208931637792888,200133397287033,490441517404282,486042933760123,486042931925116,490440980271229,490440978436222,481642737930367,552013629591680,427975384820241810414702721,34536448719079703908482,244119770468483,230925091967108,244119231500421,525629111111814,512434432610439,525628574109832,543222907768969,525628572143754,244120844341387,239722258862220,244120305373325,525630184984718,552018464051343,521231599505552,525629647851665,552019000922258,525629646016659,552017925083284,31947657365,33021399190,31410196631,31409672344,31408623769,33021464730,31947067547,31945494684,33020809373,33020285086,33019236511,26577834144,26576785569,22281818274,3664450022650534889795930886307,66311590052,67385331877,65774129318,65773605031,65772556456,66311000234,66310475947,66309427372,67384742061,67384217774,67383169199,60941766832,56645750961,302267762492004626020765874,274910391472307,266113224183988,266113223659701,266113222611126,274909317206199,274909316681912,274909315633337,257312835670202,257312834621627,257308539654332,556419732115645,547622564827326,547622564303039,556418657849536,556418657325249,538822176313538,279308438048963,266113761120452,266113760596165,266113759547590,279307900653767,279307900129480,279307899080905,261711418069194,261707123101899,560817778692300,547623101763789,547623101239502,560817241297103,560817240772816,279309511921873,274910928015570,274910927491283,274910926442708,279308974526677,279308974002390,279308972953815,270508584964312,270504289997017,560818852565210,556420268658907,556420268134620,560818315170013,560818314645726,560818313597151,552017925607648,379611858025047785011482850,3723878398533908715133967536356,35421856170492501987558,374793864665728548109258986,295012731564574974149791980,3367337155829698736959615799533,311907879299243541086212335,23909610725211147210992,2416152818,4026765556,6174249205,10469216502,36780085496,38390698234,40538181884,44833149182,3490025728,4026896642,7248122116,11543089414,37853958408,38390829322,41612054796,45907022094,120960507810063,129756600832272,116561923903761,116561923379474,129757137703187,120959970414868,120959969890581,129756063437078,129756062912791,411265403556120,391704363136410020340699417,391706724463775439332184346,33650680691584670011675,31289353326164871090460,33650536567599693697309,33650680682787769553182,394124871286943072905269535,33945864629959086248224,191337842970913,200133935993122,186939257491747,472847183614244,481643276636453,468448598135078,481643813507367,472846644646184,481642737668393,226526510551338,235322603573547,222127925072172,508035851194669,516831944216878,503637265715503,508035312226608,516831405248817,2357267556681259372349974155570,101210296628,696978714916347683765328088780951430402361,2476167837747515523381427867962,110874169659,37635807919851809476925,379619974628471217820340543,2079965361398734984301899256129,104431063362,111947714883,86177911109,110337102150,102820909383,111947911496,102821105993,110876397898,3733767402735228284338795843915,658865096222756303902982649870322852565325,114094936398,473913975381508598435877199,494455678061052546466845009,2535607095586705494856107430226,24339961177120204072243441976840532,2535534551182010454857556201813,2367220645020199975997378335062,2535607095586705494856107430231,2060145022143449308805405741400,113021456729,82956423514,2981099858849717077200128315739,3050424500902124420003460845918,301056917940763964056211811,696978715322273208257674721511243397075302,5709682305685905030576451060872606052309700967,291385511383846930658562409,36750364204313750999403,20771653705709708026163038458679660,228513546299462681098326382,85080409585223917500413821525277938031,278084965896596592349352305,3268312835528038054057002471795,291386101679666085457367413,126291426936989628764777006963582243192,233350577779496902615503225,84567363963,116242747773,30830500685095895032031022117589375,102286266752,113023684993,102284235138,110874038659,101210362244,309521760167592166357209477,1709784646780773366659653855012440492937607,233350577779496884898763144,113021522313,83493360010,83086161844304760700203810415336296845,478750269027835068952154510,484784271504135513069195664,3723878398533872666537954611601,3819501137640591763,3070237586602510439716137669012,309522350427382525748711829,2535609512110016986025940717977,2198811231504886504404969623962,2535609513438380717716632736155,37783417958417406103966,3783299521305122794240196153759,2535592580064073812629827588515,170161387127468202615645079795671437737,309520579395827449621615018,24501764877506079494713451443851691,470287788290532664729211309,105505984942,20771653705709708188292620749050289,36750364151517326021042,470277161668759962972721587,67797605706495997883648211980384342455,664302963572076130396118206641637491347899,3070244840157428127491185906108,1992894264339822927009259099388007521128897,233350873089307347243700679,2416744297419774144189433156040,309522645683402684265075145,20771653687573164220604610439745995,105503625676,24015571433298488652639064568369613,81753850605307540441347916236635574735,24015492190628864552925920927945168,105505788372,309521760077484981921518038,309521760077451992008266199,170161387157184808187556202357419348444,102823268829,461828407236833154376339934,3763492480381354750471275680223,111948763616,28883300220580992939598538756723169,301056475002715806500065763,309522645611327497235796453,309522645665370692764242406,309522645665357482517565927,84411008364206417289128929221346529769,2535609513290716715134036709869,3050424501049752422387882791406,37783526058004213338608,102286004722,37192671763905632932340,83493163510,111950074359,4129922732009881355041239863800,102284038649,3773381483992414502928971338234,696981374102783336583550588416830081208827,3783299521305122734857978089980,3060334066288227397516944675326,3525801946881099906468214346239]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 76041814179412117359820630389004004430064291549820731114376419234188729164676317249044214932605165876889222621742732048994252122574993110685685174327852867154948490969123588352301322022360183826044703591541359859077311403145436569977553681708885757706530232984845150312939997559203955367794436239081534053776770089522398752334396264444320645544942533661716597128249613109047155475731660629921854410049252850674154243587550139381212359287384068504275072678141200003945070543277669673576901053367818859445351705599336631377894332958239580899307710038608610776227439142640816085170138230709724179015220266427023552411845774955511817053888379616051489686579313117153349624961291289432158594333364677401590528979359968542598405348398192421126729904617009642330697805928132395002899813691950394970311120774052835923477204705984798833978823836679538024035162376355819661957783461717165270689999565351641820685989822711618352051638010928960175235583477780619264036503702248587401343135871800957401135901858703646998204787988830302849790268426764677948625061717050977280850997972127550117881521804727131124646345134157551707561320433746941301039050086228911181805083446930507943687038846862326548083545410246101419274236462466844041441562377668317337920836777452658468837656261038775624005941361264224808711607006499101886692674835840408374615281587090055463657562064465634027752114101520200072524718890978465016066923812568213664376229710189615808531799291786143904571400793670734674471228403187494730488710338965354980604174200642075823917781961671027710133510523796983296875250012124372758403643586787583449172810548936399187744749584161676139350727583704851968292020284747111878021095203377848262445915051580425417056543080261308753217855612371656566214220909409780523824210068113612658054647483371646255701847548117975371528526907269841251367410900981542500385254694824787110561566043671260185436485204016720210444490058574549748316868415634509361259607178865725880620565501116355203404740425287138658095105964233353587287589073075039723059035492479818141926026110341661267564872546671415600595009111153098991480492798239276296349522363258814923462947671843649695253443781477842330465541190883828335307560927955683413067034018093764141647029778082620426370040032448580316197330026197939997107471561039228068199507126526918395448297110480801995627859174846901619582511773983093950146004727695526538533163634211353894730153211615239734283693858924101783572166542733081854579244484909411205165859309579023019737140778234003367527595545019659688095193086676244365188163057986056506176645854420368276509436928941916399370880040687110860460297262208756498989833235715446405346970779679199578351365741364764307361385063858491913809101117979612960544757935350349807199736363145195549650317634069833181954914582249495675945509650153294507273558967983716850580888673680579908387492422770974370259541899763237907931187574395243663576882829426567020995114004310634038550526781283175643945266673201889909396720760680989318177333635498835466861419113864335715234931127447143665555515456252063066799344475757743057861322370032271151980714905480846918585402420201535232867406577736195572139498670606331178232172558850885021296680150494624246749282741788015336335887754457489940656605445542585846638523274804313821004589827400572105483058361847246092203609098846608869903422064379956364827303362886707144691834883489846756638598045220754459092109505839210416357356916359018376110433849478073846823072904512486866408516803732834307635379500756300581010967736818479732143856055262010538633772332231741974542128183854005773567480598505795977459994763811455730310329502553611103889219490722696354355930960032722852893548547524172244475174945284774235877737072618870524477202449146072471410290317876585849549628582831888365348015236330615852806490114211494793063858831932809221652962829874615307359622171360302285716949099786057543204932980083374297733691706563826622943768779795527135174093901543911317225106651251805721050102860855311060855664862340693347045085453326342825097652484546663883469340920642410454932838304617542746053527910932809797269061429391747591024668677581955678215899981921973031481867067187154182201039343741501392436156245512686232287141025809639186640738607774379023534648718468838995518006038105913240663031585798059056257158697455029446385842533464088469707105703654459001294754765293515751261906927618)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [82956292611,83493556741,114095002121,24015492156778941603716304036172298,2674044785940832235261180187148,102820975118,3080149578991026791500423827983,290165220424088119545827856,2228539926482603772240298643985,3723878399419406515654096589330,1881880445346907620353327534613,2535609513438380752900200043034,2535592586705838537843216519708,2535592586705838537842948084254,309522645665335495506235938,2535609513438380695726400180771,24339961177118580650671964993720868,309522645611292299977789991,114094805544,101209903657,3763492480381408740881655829034,302266581756288516842918443,309522645611314291016176174,2535609513438380717717438042671,309522645593277903078920753,33650104160455031427637,36602664210315653419576,24501695552863879513411458949485114,23203690671332491853376231406244412,24501695551654658545891650421953088,25151356598886822673028006196384323,57159562523592106204728568221783953991,4159629665732441675994727584328,3080135061992547499192058253897,356638134624984820550341195,24989077542822864908519858592584268,70456386216624323759461067773664432720,30506011840789780536712606355067473,372358007887384040822149715,461828554846790351815905877,59818018515166774244110451217749119577,30992789678531565930422283925426778,116242420315,1938453072505124126963317885601132298506845,479948568225676996370371169,70452816175774495827795735522111001188,24989077512599129068293976579412581,479958604479581744309408359,70457359891139638563532955323616924267,110873776748,3060266366442401038075685769837,1709726168700643943845543476688374083588720,115168023153,3050424501049680358194627777139,696982703006230821012279327862065770959476,116242682489,85080734143412216007620653001469497979,3080135061992547499192057729660,130087472816109308461992601534741739686213767533181,3773381483992360453135567295102,3060338910847023991884305273471,680645826161727554313344824972993956713088,24015403004544226530929624579445378,1938453072505124126963317885607733932200581,10304662541229516724192954207572624,30506011848043778176258149627237009,22717170333583424789525594194350738,25151445798269497118827035401425556,114097164949,2535602259293131190784249074333,3723878398533908723922275439263,25151356598886822673028008880935584,268405146651490075718423202,116242879139,3070244839271966393155766751913,3763492480676610742045980365482,22068380834827200363113491885986475,3783299521305122734856098255533,3783299521305122776637540635312,3783299521305122741453168022193,115169989298,3773381488715303467134850044596,84567298742,680641837828544599656069614922436250604215,696981374102783336583550534367036677165752,85080409535686973115830726668577968827,24015403004544226548948421135438524,85080734083956028483959120700346536638,2773092081588683954088936248002,3060318349957280364977865233091,77103986340849304360926141043612717765,28883270503974387380156560709915336,3763604910925408868345191469769,22717170333585490824875045145940682,111947453131,3723985993964926174641589588684,162184964378319173067663356096038965965,3763492480381408776077034001102,374776154674522877107835600,3070166259093691429063660081873,3050424501787622185336264856278,33650104151658132509400,2476177510334501825987165655769,114094019290,110873252571,109799772892,24339961177119318538449306784010974,24015571418791378817272311907095264,24015403004543193405155310282773217,25151356598887265412911167240442594,372366714822651027402134243,4209129124560900398920001327844,3000909317625070300434263118565,116241765094,3070273863969513885511768937191,571731539559820266956078559138598772413160,34831632655246777520874,1328621887211119427156409596718410164474606,3050424501049698372594478256881,111949288178,2416744296976998214634350711539,374784861591768861665694453,3070233959382329738058779628278,3624823851101936661010415194871,680645824944624516937202231289189549871875,10385851611652834860714722671235850,489630011036498777707057933,10304464406751048211630740917883664,3466348180898822679940456747794,9612955464063916838501131592525276676139279777032563299095,3723878399124258614864468775706,3783299521305122770042350179099,70456386216624325530816945786311742239,9317956058027188911068416241286539404453251273538647954211,32470161148251430589221,454574999821002989960434472,379620269776376397172642602,36602447773617727247148,37192743583977506771758,37192743713720954688305,696981374102783361978372380764608531010355,2228553227175809090343743525684,299849025120563342383289142,3763492480381354750475570647863,114096771896,4576057476125528892,127895220419994674564521869248765150071068923040573,35420667275173707649855,36601258895891119215425,20284846164662158320711406885868356,4540129834176254790,32321614270791040504648,3783299521305050712447506158409,256314707179050564649096010,307094610216265481500693325,224887063195659512342090574,3724005336778040008708384887631,303476393019612087007187792,3763492480676610709047746138961,470287197922664710911759187,459410703171527897864082261,10385851581424081578169382155883354,680637185043761743939122031412482794525531,30506011840789780536690616122512220,33060384698677232178014,3773396000105323967916474635103,374785156793719442012574561,2466254643221347166923028042594,468280382616925646485327670351186534470500,2515763782460643874219018294118,2515784337298990773598057010023,2377097571032919136386000229224,2515783127635229215281160000361,2377133843235266624492458087274,301058983453555100071367531,308312538371242875119604588,278084522940441686430323565,2377115705658155273126285284206,2218658173032152608243228480367,2387030109256473946003744887664,2466258271770738283597288838001,2515764992124405432535915303794,170161387157173928150219427905388024691,2218641246004390461198912328564,2278072040624018564600384328565,170161387008599358048061608591216218998,1393962083348219515827363953210204632257399,20203657091823791278934541986567032,170161387157173929478096770836324029305,2466254643222373994235138282363,3763492480381408751883483222909,3644650234838908650420291539839,30108185147923100734336,32173968282603196322689,32174472685761461818242,27451601799733551108995,34535655966782998516612,26861594246142497985413,34535439789602838221702,27451890065298370401159,34535655962384952005512,29517817271173190390665,31584104809011551474570,29517817271175069602699,29517817253581004346252,25385530408289024742285,30107896891158669955982,30108185147923906335631,31584104822205691007888,26861305980577678693265,33945288085635041661842,360275537912893099765470099,340930363327552033328272276,360275538129070279925765013,442483380261475680100225942,336094069753274360757031831,324003335781555780356019096,355439244482743809409618841,423142632912737698654917530,309522350535479910311269275,253902021312832249476518812,406215605402765844656952221,406213243949297436000261022,372364058473490014717514655,454574999821002981101966240,379621450313938522672108449,374785746963422407639733154,2971186666981249111185874326435,1198400920284492276967687263140,3070244848864345375677988148133,1267801729533547841065361478566,1257819624170995367112986006439,3763491271455336935668464653224,3723878398533908715125376586665,3763492480381408787059264885674,3109856503562975099229216084907,9979718091468205620281728056234924,30911660032861337989466484223644589,35049271596843900279592537636475822,67796956609947007405797159546214552495,696981374102595161235098419262847787504560,493256788495342665231176625,493257378863210619048629170,4278463442890525758129441543091,488421675800973269150012340,4120007120223468589941995541429,4278468282136083506145896502198,4090253029095270880087980479416,4090272371908672979719595070394,4090296556919147956344774661052,4090301394983969988251246465982,4090301396164705704361229620160,4209121874843481996410426233794,115168220099,4248692427096181505826641580997,4248709354123799555275068380103,4248752881947676631531862561737,113023030218,4169507793586349827613654258636,105503953869,105504936910,105507099599,475112864947218479671546833,475123491568991181428036563,475123491785212348228244437,106579530710,107654648791,484794898125908214825685977,489619974782594029768020955,489630601404366731524510685,109799379934,109799248863,109798921184,109798986721,282920816586768161509872610,282920816586768159362388963,282920816586768155604292580,282920816586783554941096933,282920816586768157751776230,282920816586768158288647143,282920816586801147127141352,282920816586768156141163497,2317687329479273155656084755434,2317687329478840810085414736875,2317687329479129040465861415916,2317699420803900954982858232813,2515777080644479486748745667566,2317687329479345213251196425199,2317694585100622496465085666288,2377127796244516895956285658097,2456355958758781233551977092082,2495970040015913402349822809075,2317687329478804772491765748724,34536232493501968684021,30255578934535570723830,34682797512225863111671,4863988760683451386,4863953572553266173,210376412108015309048124415]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 6464677418869812665670117883705890635814027993241653297026782495901979977257315716330878672197011081160843328664483308327624852672779344853196765361579039920272006707118428876188596446072242936950014333214455388174146672455707706818942724719506586330635008210134717894073448593459358241043471107249388016822893165809060821037586390795904492630542703959190689891774982753757921483705176897474189963907581247600115087844384928740489841272728383054717633597478195930840334829286725074070706699085865411767885067811270272888069159019480562423970368305382705699456068770719382456705301527114176203326429671675898623317109381046244826670740579489036490421611112518336070579531608813590861316009725011016821952019184856638764816141194323703285456226014280085563055661344534134664880234672708896866967122529435984875367758061104795416120902809710309368412384439306030378122254895013600000227678427389253797858591572434987681806856993524002509189733362442294308865544722056263675900450408321905960403279747649215474390142166249455121353677064760169804981852555911194662917715180456361233093500094828726897793638154344388856000110135964668498368243817506119672468461942295997331595100391587637907723289593566016976009544049382145821289081322636188528221441211180203035944563468647148318692546546900906066229901515609562325748253228777971078508949951674017776563915830506299026887524891008635573114935885154781827532822256711722869421696108530047060689075668423939652585605828206099651230565283960107776654337943085434476805606133011750418678746989615751635208203223873865670590186470787479501093687913361131732661656134405621075189448816450904682825709118684761369796008861944946000009346125357543127601849583791357407922760075318356701450828028110288082928370201316354939400898930230976574290419289646067779610776739255308055631609956201976572765660710447922379768342652324573804022680293897475055522816889307521964440492826646098277418398092443678724775744859423898178291576273224449987331845239629836723511158238547543163068429611088153565863779145209115525922254209308565701015132401044189805507492405478773395184480313897550717761594166372046999234707922509930683027434361731491036532547442487928494909895519868675418656162250672974588203147373881678388421982628920293372316983114637707697670666016679693752832723205090460909080397117327618646502236633217150755593172718437860245825689464864395802603577152350684637299763446717906251310521571250395232319976801267467290699394650871790527861292294111852043814573064178084993153055840583546300530343772086928050931875561903567019245168851613564415661498126762967917146733343807028924090071351772426010651287023971448322088449427525835375335186924301082435472024473186061076408380489339222310401763015034223939815194351596421992901594648911361334895956191760047178389557634597776775046110278421113152638232677912228361310270264435632854242819777265087401630583509329539942714124692008447390836460091943144358395820603064508656680631358205806227663338130261408566073608552878417327205744512743308824937827553992693611844405273152665735158471863455095079263004569040234691887923354653952375070861643558053967875689577697007281440490476101680499893647725898729386417386644049828420152795263729211604824613436208208424175117728724987528325344550953248240955187349705858895128716325274219413082676668374245215407623745311736548372524978889645407736264316677943434668500453737315787231170691467750351859510408611367562714285595397067971071680521574376167075701755708169955713208158871491806765457495991604315382805368613031563022801762005406079735453836215851422811584164922585216579907682409086922408150756338023405286851139037289745999350022626156058727176756231620973602066168223427851164358753436681678620752714399066566446214737194992778309322281456211746240444112161662954724954458107021052386218441269472274077673261241352605839003818813946080740017086384441687449574259978258334420363730866347111261456735831451255657743838907148505478211947147368901882254597546968831583870416241387953387586632999659152774153626497411271054674071450368084298)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [25680714368654209061888,23319495072034088424451,25680678313468911031302,309522645737428285192541192,39845561740338169025546,36602663928806581244939,20284796639806441709928708836299791,454574852247070182097589265,166173459780896683451945461498086233107,3723878398533530386369204687892,3070237586602510439716138193941,454588134028921648417870871,302264663006639271734514714,2060145022143449308805405611035,2436534410725430145565474788381,3819512132756706335,2416739461273719756116578145313,4576066273292424227,2317670402008627025684533744676,142242811982918922467914589701793059877,30831778316589461103425851427263528,85080734133505068915752721102109676587,2525699944067294602927847085100,2387034944959824462117971301422,37192960029468036305968,3070293205454462146271476519985,155537688445777277235920120474265064499,295011698492852656843920437,302267467019820483630142519,302267467019816075650634809,26861594155954623845435,2416735833167915194939288753212,2416739461273719753907621893183,89161681022840688581278618384733022614785442124869,147559723886830423445301513543895356486,287752387290192760381084743,63810651965122397204138449283530167371,32764300128355721909326,268409573888093128766493776,2466254644403037672546587513938,411048357058066173695497300,166173297343346817027320409715485774933,297428516934256593191146583,250569863037254002317148130494045099100,2535592586705838537851002164317,304672329178485410937836638,2535592580064181918812093322335,309522645611320888891642977,277153449070441320806481346283101099108,34388838702500582397029,77103986340849304360926145442464535659,77103986340849304360908126644834800748,1137536431269122218452498237037195407227462534208558191,2069153403604909313644324564816465576989808,1257869190129599562512445379697,205712578118789324550775387671112976959615815510921522962369942661,3763604910482632954184346768518,3763624267462900293251893171335,279811905220486822755186768686405522569,4129908214716200112151453111434,2387036148572477422148150039698,696978715322273223973710376501422668944534,30845766654107052020887,304684285551311819914482842,28485213877015359722653,28883389355890008650011861386040479,443691420259010822885676192,680643163324250194075370870743721303119010,102285612195,42388588039088110638547471222378470547784763151531,45611862835283537492595670952924209223801458210080817251435070527239296196,25151356591633120091309052928169157,205417568468851611468049311365114493750784861789775786521850115600619959665225971850745050,84416120135610192093977317069605344477,2218658173032206651438756926686,277153449228916991009379161167478527200,28484961778804815500517,291384330143556117121471720,224883226236858984347604201,24015571418791378763220315990955244,304682365432396758633714925,24989077562165678022353925388539118,309520579431788082558932208,4159633292952730481638818845937,2535592584787124932813792482546,299849025048558531348534516,2218658173474874466012257719541,82955769078,33649959783549092664568,286549955535098258517791994,27451601799733551273211,32616654085183168976124,9898816217095866442381053704082687,95841588480,3060328028448395935792596391169,2228553227175809090344280790275,3109858921414632362678089487620,19148892559436573398894741836928261,4040787420632753455921579234581,9612937585880030404177053209725538007038655396531092526365,309522645611320897482626336,20447055915424219487674521726358818,309518217924197287228904740,4107742508908418341,18662045389796670932001409809126694,18662045389798590186025207089468711,295011108088942715088803114,45677323562231731524274072920384882694458347558188,2535609509748491449034037269805,37045314008291889780015,5397357526731373475494443725714463767805498672,2347405144715233992174423905585,295012731672674566862411058,2047343430893508838378135556919698744546611,2535592584787124932802786137396,10385831803405641748329126239180087,1328615238961551985236105982890215088198968,309522645467177112707241273,85080734133499023252970383310096471359,2159163297520647770226830480705,144902403591351316127886677234905126210,15172846946064592977805315045987653,36455018197933184128327,2535582913380531969391189824840,11419293828651806578139780986464524382600303947,277154422952952319775224271699652515150,35126023839124121130321,32764840562511371801939,20690504250582622562749357264606548,309522645611320887280112981,29518339723916216669526,24989077512599129068293971209983320,2535592586705766480249178592607,11240887867063642683024572968393409881541842273,25714123101295973877070237177899863084182332897270429345060214,295010370201167567220512119,309522645467170511610942840,309522645467163914541176185,516713542176878468666013457419403722997683510306693115406431950214,309522645683378491520423303,3109856503562993133419739551112,10225193418219527299371861103900852836386578946086748231068,3783299521305176813237878625693,20122596786517113276116318117041569,169496610860395387771912157553423685027,11419370057883928557015418172918104929554273703,27156489905753658496426,680641837260320210849177688211651086849453,10385792179644418643879110057629103,696978715159984189434856885181354175927730,309522645683378489909810612,1285060426603059688532028570113119282402741,3060334065255155668599079671223,67797605706495997293460516603259196857,85080734143412216745436372754323117498,37192905966481298560444,5665069925587676673362733793092482113867027922,2218641245414040607644678231507,11419293828651806578145828566555236372990268888,33101942368427631102561061720888793,696981374102783355926363648201103472465370,85080734113695610434880810926968804828,85080734133492979066594167933251491298,2515763782460697917414546740707,1393965406093581490570422640855283659576807,7356864646146765486852375785961847528991180199388343571947,85080734133484510092530887390011889134,3060342538067312797528396535279,85080734113695610434880810926969329137,2535592586705766442870347634162,24015403004543931401038843736167923,309518217906306064357266933,461828554846816746537981431,1393965405119936693077053356525275191318010,24339961226686310250395827815454203,2357324384901914691888170341884,94766929405,3050424501049752422387882268158,256315296249730074923406847]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 511359628781498696132732494894984990181272776974137058641556663721902242278567983146312295172327618980850378646901163765373910019836848337208427357486843592046753852853682606581757847163768398011261556122577085141390366573165672797936877295609177171876485230707324916737117109922237866388820241665211609757074074434396346093061439851379638173632710730154025437452403194269084298487143665615500672407513627126758924660481029245215212889601473710271020460034473669379074101696624823201583701390817091434670725804612305660918463827419237762227748693646174846947229551500397423321270330311109759121784072225156133508956794741785278161708169143495693295222573557989912167264212529277078115791674086648095743280493977755344195718464872630555436828718881089683638591001068886767786861018508834937530999579233507160463562866269668092009157374055805435187829558613812163474013303775181403952956390374657410323046406556324851414340101690197605295273660082947690562520872375447549549187998021271064281983818140512106956044072402849141079755373116777080725569934185999362929845699182909553523479329194409209072957921464181096464661495648552075514470794197197433573405719355037638590376455593645477451269614810263098953652456196105303568988502000240804943164240624631935844731442547098967653538398174676090633469545024411708476879245347955448965753153987726768828225647130689175599668774039827149184445102567172453144155008808880276644443054129755106902935119238089679850897464530676620282450422293505132630763846541496229203240549128202186144872648515029182002879214030037651625922348057712448619538417230887486299323102300282061446108513299075293759801118367762225843170833173470821914177970991416600700505084081184025735146379651881382483227793505894920648091957400951481892810281346123467346356160238036669063857502021912980692075159111259792650628627603850985281530056371390196539655513299974653860325982391778439135781107353260296148594516121255303688035152832221016551931449060078888151720264260107406726113773968006906967971786487863599736700899893374142641363972565164176453204830944001022193463092119070620304731937131582427859960112394059113255179310648418383996788980901024825130823591335604503108361686008581787251083696562377665042712726712762034288826441165810224747117250058533884576385112646227681106017676655637821901489330356702219922688399751243320934778079422823738631181176613275861047078361653467229047783788643754244874828416254735377771204245057760451131155302413074721832707985790385873112072543047881381139929804157415855983500805950279134099491604730739127089088448050662524479640704346001133827987641757797175443251634740906546761744187416907529887096435897816716260643209743167316745999428387074917849378247797529729857063368590026409209585217343356396224411591538590875960453208479608969615241441374343629575743775763461183009401647319663534279740935787274856086977483535371015402386954521384573999695836361996152834393666148950858805332657391492015370856842490070975319669880799581266906049197373119414582044338226673947367753646626877714867579108106293530743010397026974511058115877786139311805265258161674900180259385070074538663337434659020624435627417760394630732444129146438543039290701257031658967119666701327482045618557883330116601884653625971436009699704570741320155376578790248666830423930076499661452552638460777287026332305569225478511981743331014177248139924639429366094152260693504546843888729565299148723961550345733505275306716295337434400257965008745883396985405487738230424552)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3060335275214119078536250988032,19311171596153290128352630305920518,309522645467199112336872967,9367738265731277411833979673708073549715410738048250156553,2270449032992933821782380903406934020232722,9817280525885007812789975659812372,35421784130496021435928,62276107467147748232643990811998510291053158996045869745509919,2535573241236033231802486789664,2535602256193645803445099730465,20284846164662158320711406885377570,36602375944750834128423,34093618750726335108649,2535602259293131190786664994349,309522645232919560387008047,170161387157184803759436836566828193330,3050424501049698372593137063477,2218658173032098565047700035126,3050424501049698372587767830073,18243686561005654557808087485114705637470836286,10142373488557809100456557798528583,24989077562165678022353925388408392,2535534551182010448260486436426,309521760167550372834743884,2069153403604909319688953662889611450521166,37193104124837518546512,10142403264407387126731452154418769,3763488853161210035830299432531,3119751561396466806824578520661,555407955725550533873889756378362844354135,2278081712620871291992487630424,1393956101173092447338212179355307548218972,2466267943767591010989392139870,1393949454384046702454935504988622505776735,261155133526676654541411937,31288920883831541241443,2515784337298990635059591911013,23204334450932379557535878146889319,24340010752750362402902629859858025,3783414369257986177419018442353,3783433726238289540885537298034,1236242590072362054636626701689802761447978099730355842,3723869934872201397276067010180,2535609513438380730910772795013,1393966071762393435437805553856056501606023,10385792168764824173152388099905165,2535592586410672580881959851662,170161387176977338606333118722205423251,3070240004454149668973682398868,3525804365175551058874964514455,2227012519653604516969650643044061765899928,309520579431796873013663386,34535439789602838320795,36602664199287515420317,295009779797257610433042079,275658110444597381373499040,10527215014066920793853429789689715403298576036,1328622551581698688971666662959782982194853,549939509884731427354822205739844720662184,309522645683402684265076394,454574557099165003281634990,631635859755516942799583184777927449515697,2387036148129485328603557598898,22716853402798152146275088674100915,3050435381382074904257051629236,3050435381382074908655903446709,10385851615279612319558610195355322,305893801954896804196718268,229723357652873638582654658,32617194543530491057859,2515764992124333247398260119236,3070233959825051595825124316869,1604558906218305766707298178759,23909790886787887797960,2535609513438380704522493204169,2387032521352242679496432883405,2416735833167915194939288622799,2535609513438380717724418381520,305892768648932309475399377,2505873560773170629250093291218,204715878490157916121876818409122830035,3050406367162404153156858975956,671437375683057604647930438034640251926948766224063353494144980698,3050387024349290319090063021787,305891440483358999166457565,11151712112846314364934975364545932863846323936,2476167837747515523384649160417,3070244839271966386558696986338,2436557382677474330519436203747,10304612959555172107361790160672484,3819512132757788389,2535592584787124941598610724583,2535592584787088910602568505064,155537363828188413600327572470822213354,2535573241236087292592080787183,19797979189192029783768077892654832,272040631477986096472168181,5174388188365004046107196731675076593772893942,302267762492004611255801591,35049241881443712377145271124760312,30992779768966032055331598674663161,3783451845220452324605416937212,2515783127635283258476688447229,4413800345921787650,3351078359224915716,3070237586602492420919582201605,256318840042486368486102790,87699421062161743602735848140947942563259446335240,3070232750013770233668269217546,3070166259093691409269766526731,295010370201167567222085388,204716203187042648315792186195337058062,36601619197035313534739,74445774203715786664649797383481399066,24014927624686742370886763183380256,357850307612056555664676646,3723878398533872664338930374440,37783490022612004640555,67797524626382444011397843746247808813,20609315192253432851066100273518383,459410703171492704633394993,2505882025615091047742397355827,3070196483124643542324197758775,24015373314535170207209913720805177,20771574459410206693915718316857154,10385792160306032874741118528526157,34978125583382422361934,19554610058014967276682158793430863,34387757689040325973840,307094018911426702231246673,30507259758094297918360070739728210,37783417923231691839316,307102578200817654910195544,34388009943404070901593,162184964348604985494857252019271505754,3050424501049698376993330567003,33507511276721658901699567054591836,33832128924828120125821589575047005,277153205770623905612335743204943075167,270822407382285270320551776,270830672082147016885278561,2535609513438380711118757664610,3109856503120181183866148919149,233348511491954676949620591,24339961177119318538453712347699058,3723878398533818590357076350847,37192869922289237235587,251485055405562098671294341,205375867702510262222590531748359706506,1372183347169914200114682801464321722161036,5575845161403293275908102450942037030537992093,162184396411408589521477366148541585311,193451598171228710346659745,22717170333583424771511195684870051,3882326258719940343936451811238,35422018535405181605800,30698553024673011177386,3050406367162404153155515979691,83084944741267384262372136243547477937,25069612924076629232932020250253235,3060255484043646857000322865076,3060255481682175350000681490357,2307798318193863333446559864758,307104349628698282792196024,3549205980934084537,281713661888771788001646523,2387034943335700335692430055356,35421856282648058959805,37783526058003408852926,37635411574486292731839,309522645467177113512548288,2387032527107626828289685723075,1604558904890050121407663052740,442483380261466868974720965,308308554216915279507199942,151133585935835589569189831,459410555597586292834473928,272040041236183747312162761,309522645611327484350404554,309522645521233511772428235,459410703171527889005483982,308311652477198167364376529,308311652801468337530279891,20771653702080126085649225896302552,454574999820965605759784921,251485055405562098671163354,3525789856442185959491767670747,2931588307957733810748174931932,3525804362961725590651708676061,3050430545678850488933465331678,170161792736032894878875259028972115935,2525696320241621097392370751456,170161873895369779399574707825848227809,1109328479248702872074074789858,4090276000014495575089557379043,165508034338067274143234313648702625764,3050424504739029172934121658341,3050387024349236258299932612582,4090256657200985369275139725288,4090256657200985375872209491947,8600633083084024112648552952436716,10304702164989264179202262459258861,10142403270453049909069244167624686,7789386226204146541703005213366255,33831970449157917228006705197619184,1312287004208619690570958978635682527713265,33832327020622881016240913838643186,10385831803403870788840456084297715,1393956766192807864975043584161074729850868,10385831800987052239343518724790261,1393966071032206895959768545433771314124792,9087618921352024811390322480584697,24015492190628864643006710911539194,10304702164991035931339861804750843,10142403264400598490692155161221117,10385792185695836269885367168309247]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 490020841443406152207148172913618375751457836500361745954837986607428586089160388938128547661579376127572055575798264116108123341888792786204229199498237070428117750225963049675033644214222283512662973566286887139906114882594502359835191652844004691863048856700184687174555302423539942879953624251044023412398600556905422990776427369104072221027032029902308940611100687716611208321298662780586651123346431327913056120451130016595959600556540806266591574202191962749473731367701236023880754289550549847350380844140266528888113089626834922621228937556139610519168439073921935696279099716647625898833685458395610692772369048603640628028614396942436692136371676722802751575165839754733579936323490434318885271141032260272876887929550966370948128235140456973424744928520249389177446454139676813781609640234109736068958755714084974498633042909422577504161728733633430972753443822841568180965103351806494642382777734392550509448529306392606972196852592876580138835605166177934377244832802686863390218428744398062443287234585287810251559404927994514792042669432901606549383074707926844842731575198478121519186489499661673247865804591091864460889100863356833616248705040750284389504377396204634318041609324255088523332860306153566614122516366662586903483647319638035028442389226771162717541142624404622432775331524034617032043266321212224064772868292440890838481980427197341543490828043257658130816097937496079479815683253164130186274089494332258412776520666620788898947106560270311338124396326505918483745253208288146869012964785190752773662474002212637482861895340835447594010613825486098534168903187211467818040509383880026780645825840418332907349811987142302168167181266077963704297443504109187756872523301599972494336642142546010422147735217878294046325533664206800032475182001062688856242302064748058109936531815459924478786749952593248918624435695904095340177073359045308676987074203629477880973437791010534694116461429307436283485743576328470711407189502107857252264273611514087857481130278232834228004928957927293632557869418052324957623966443373744098557995038831171330906856961113741803779394430877939175711864991365829691082803874328572927280915300259300398762079174751544485617053536988437576233034814509286725734861707808758383678733315489738914838519874464965919998327853948362533349152407563689869622314594198230151338321349232882792739302638151474628415752571321594083981606454954154939717686400064148638600862213835115529966473334502777979075017765508529751449345686029153270203247066460584972530870151929659101553211136298659681572883939895306738855397572031319872249687637969774031798315621072095775682787224756131678955299827183063086556968154985111358831247403645102891667359119602320534016554545830393658305400487493557082880430092049479681067407938485873037762438179354148024978322582826700394180477262108178840353401039911551326130991006104611047748254031395896665385665480651543942354571509234446702682374278729521149208810303341444270074146061607047962252755185116415102097979102606213995031289152547376604216978460674161569588425699624722621657576217200817409844672054709452167942604848931410289499453066110787223721213083408136213229546829092245123017102999201822131191337024865715656210807078309576238799106933147133819546431063151224033329437313626209941234635494610718044859880488590593452822060401639213108021133913555398375276219944655641570843671925838587484502574794027016953799598992718842510215440092706505784923772657615923238474107725651173764177192522441508395264143963875631910656110772578931299010628392880563664121769409230652965280292057745942540221048722026111580690827225643653257077554633231991167205321863744860289461603909351239496978035545205028953043220410281003081390732892227288329905839263614743197171380950252915018)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [25070296340730316931745904729921536,10142205168611741242949953351456769,85080896363065285472934564519535351810,83086161774936595842370646887915395075,85080409565427757499354152972433266692,277154422972770233947747054236986677253,252582202588486279082914496237014226950,57163132643667681455728475384666265607,67131287827721168169719828957738571784,490041835666744533217854950847330830718986,15612209523925131172426983630989572082039035915,138859427645156520807110493202168964544589030627340,150908519295942633622635095421118501153317639133197,1137445807864647083870656279453923267145172274601891854,1248192555934793988723529972610682611881254232887859215,63075383566513484944581720876392056029989186905497731722254353,5567854350010197447826619989370631008764826441660256012127069379172370,305890702577699229794441235,658865096222756300276205136945853451868181,696982703573979861394791368157268372232220,9317956058758073430759218042018397655946250032988809205795,2416744297419774144188359546916,11107099728096437515142092564748812680227067944,155538256353257060848482500930366740521,10884048715314325628350915348443376911242893357,2387032521352242677289356564528,1383067065512405376094352912951174004348978,276876482852902735050086452,372373504827760416759912502,2535602256193645803446979041335,2535609513881102575485661976634,18012899311112706976300097765578824,32174472685761461983396,3109858921414614328486222698717,10385792179645156549684050672261342,461847149182795861154797819,24340129601038615233457584094714117,631639182581701491216328069953291956656410,84415795537755828520043395090938599767,2476167837747515523381427542366,2268180609716298261414101784941,51427534977982853266010155030921461796798828878838517690276206,204719610611981313057817560680578193775,3070244840157428127491186432368,2535592584787124932802786138481,25232387252879811866067955029776754,150907894869622587603185731867889738111368883313013,272038565226472660842092919,170161711725256063757578830718813739384,309521759915322405422930297,430393531643407235837729147,2416740668871193653455987448188,3070244839714706269722156669309,374785747035486605189781886,10385851610443466391306522017339778,461828554846755158048348548,10884075942557275600637191778385336625129200007,3080127808732633588212000037256,308309291618191715114621323,299849025319003227543574924,36602663981590121453966,1306833179064121059883355887641496579348881,229721881895328943919569298,11419370053892349831959965959133207776512055706,309522645611292308568742299,3763492480381246611295070230940,3763488851832612105955277445533,10385792183276066169276841876658592,379621450331966117467986337,3060341318957683344359503993250,84415389364677179124871669957140978084,18199259295180862886298241711057086235334220199,165508034357877941549259241934612732328,160191284663678515975019082395018631594,468285033373239776586210792628156408994220,631635859755516942799583328910709858900397,37488252056408373107122,275666374063410497268652467,275668145167014355499391412,116070898748993955215153590,291385954105731089848113593,2535609513290770771524779252155,2971186667866800910915966474686,19960089892662723320120210279307713,2535609513438380717723344640450,2535609513881156653874959260102,2535592584787088904016773519815,170161387157173929478655217190117972425,10304612989779055503567645051754954,696982703330798950301011905231397888137676,11419293828651481980339825567450986487818885581,304684285785520993186748878,3050356800613450073411470662096,3050424501049698372592063322578,25151445730569651220407800007072211,3080149578991026780494838077908,83492837845,85080734143383198392956350007671036381,279811905220486822755186775288039217631,170161873994436420517592073447528208865,309518217960226082636995043,3842681952546502449131768650212,2535609512110035015828619401701,309521760167611957567560167,309522645521213707139389928,3723878398533368230394339826153,309522350535468914121021931,309522645665370679878851052,3050387024349290323488914840045,1393966071762423160502168637379266529335793,20771713134087657849712969605028339,2535602259293131190792571591156,139590177919436654624849254991234444822585609558518,76740610311775209225770364081886170601430213737395414565132791,1393966072005891313579466925936892185549304,222465965398038978318998009,7133802972878182906,24015492190628864643013307981306364,615302305899477270910535196570884424833534,24989077562165087672493771667937791]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 57693768988959765929897435211464461473184490911153399775204143357792003328604439542209996009698430441721621653831990758883940110834348711578529056170621114829667345410278560402206638506862308479429936165951412050577287920518799313055323503029578235123953360292320471257118947038226357695929665030143920608976804634804754115693512159190090214713070785104212261398680756512216623509494567089342234074648777108669539796019090935847711981116058050219364992765956540444910132631794027529584749340973741551434349545683111151673435180904085617657915913245845851074147687216415546155527081328638792734418428426517641062738526676857564704665443623872043532239814569741627065268266734994695617030140687614138442641748446942227684945454048539610073512247889016542460582433355709372094838361932967521914234233944832223942610140844233719449546320415784351920465728897064653980890331189179479226415291175667827700890904397665446151982421488022150657439626100190167778288412399464361732560514300433789647916981383918453161138525400944345516161680488222695498058573709663443561811269321007665051918647938386126585318981255282146613740919528821569171698878702762733327150559877539925737201132631562954800801647030414721178112551726877817745089177473385194156041665143498690135989316384489243150073798596317267433004466997502212015555946863164374705503840073598528182490971395223290551362179824410828133219545890295615226067794186425164608380825440780608343859406406940534704255024942686109407643330593216535687350257491250001056287806967068478827351586135438025525709378550410167659203778111217390079220287829580692320012156213342904272604520902266684642759004397902816270043433188262316395958136123090540146436464933633095952212428954087585797605572524470302189787778452553683809284455293002827977438859643399862146311975595168104970014053061867789131426488617254118490946303170912829500642125208446079027261421236222435855266749778490465864089422314625119545689125744246530379438416647642491264848029040606877864573042745602264720549858358254656029518299522178597828645647497083687017651681250444493288609441947519868297609204483195163917208875204816813005676327813269131145253699061217731985584248005578473690179573676835115512453252227801353956217324413637295798213172372143575556533415891371376607286556679857767833489233150400594885460651120350884872998703322590568986709332758047614757433813507526343770073729590765548840853806105969334819667507734822844587902711060324573056229120662851097171161817675226863374520648517115823800811547300452509136191516495141191613429577287524083045316202455371841686847268365949510023171860624354687830283048485152030963104587395036403559044921687336033863332665984119289306371462256919139820756297991721775916899287579612911708572679427575397765069929019992876306597357130717902410945042813643007483588653155425384553987931507069771246883034062409272208624073122543100178654497065424751706413955829104101005707673766681313394591227933314984326630844857459767879141518588412129290160589025972963222286226471656517471047400965507539039768308924955016292721439952065258580965764859563488714614214360693889640493214475267467770008849565300912946060560983617572762846283200028458373973110427764479482603467386466891728328713942022669320787710091665959853568805319768348228490540398207670409222118890348355377486688706090)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3050406366572054293003138374144,2525699946428766116524559079938,186764728412490822348797029350302685700,305892768649057669907094021,2693850619857224027070871640583,1393962083753917244847881826444122587535880,4090275999424091667344141687306,3070244840157428127488770415115,3050406367162404153156858845708,516719769405069993941230612841532339605111584609154451391260629522,19797969280835569518415182232164883,164842770837517407081419189720703703576,29856974723800339592247008747100698,3050406367162458202950262364700,3723878398533872686337485445662,2535609513881102575481635445279,3070237586159788581946303748640,849415240650838179300410996046792847661603,309522645737417289002293796,3109815400085126236027799542312,2317700629729882789373604141609,374793864827864733374978603,165508034338052766885824985508929739309,24015403058946036005546125238114863,24015403004543193405155307061156400,85080896402679366139698865363563616817,4129948118122738600091160025650,295010370147117773816502836,261157052420405884562348598,25070177490018751505058565048179255,75109576449610175839352382375251352120,2535592586705838537842411215417,2535602256193555731454431828540,11419337386788614432134642272214211835917638209,19797969284462789789188843414657602,1312284344778973407633762416121884011534915,169496773129572119229017090195689708100,1355849129268467560011177539001012489951815,3723878398533530359980925164104,3525783811222792113366019250764,1109328481019049873395005069901,2060165574029938664904874793550,3825447134559724041308819300011546248477477239598237293157,28042221911050895465063,3783299521305104727055732284010,1393966072005812075745988682466633544768107,206044457448848812735083049511713380972,1393965406418209002295562605060027151424109,849412585440368900802466848523251121003118,849412584791272351811988817320238276287087,3892272080959114297225393609328,3852657999701982128428621634161,3971500243473378634818937559666,4011114324730510803615709534835,4040824896299801541337764731508,3921982652528405034947448806005,3971500254099820245943413774966,4011114335356952414740185750135,3852658010328423739553097849464,3892272091585555908349869824633,4050728405987642972412481510010,3931886162216246466022165584507,10225277227665946044080553315873211386386178031136381540988,516719769356051095663662951292560712659209237486848489643510471293,33102437573460959558703639044168318,510165873302673556043699849427231717203692186344191049932036676223,18243686587591431418082624043614464056018279040,57004228925830801486617071209728130248700068043393,849415244220879029128342661379044401093250,18243686587591431824131793075525755283320281732,849401950967306072486038748647070502099589,103688871290144790111308341024348052102,12657332921157891047415158877854343,849415245194553544443146553105021904558728,849412585359288787248594418033022122203785,75529913572212106749124347690431325000752162920648279870085773,6958513139126598181903083223097701277492255374,6958513147102858533107863351799659129135635088,149088332363908990139672065884912000634852173552273,849401950967137695715439116254715748588179,9023800723626554102791003418808372191534176966445480680085,2466267943766762339862671661718,56377825827973983312535,394966092755219750261478350647415866987988974958544756233569442465,24015492194255641885658020816919202,6958387899927501728364678680454292187407129253,24015492194255642137883793501067942,3109849250008075445639590812328,57003292103950409186886488321359827612444467010217,28558900489821458171881489800272555,2515719046891646965199987907244,147559723886829214076724003551774120623,2991036027539935419265994529456,372361697218184384223156913,28639673590623089599476208868399794,229721881895199168527571636,1236242590072362033366382571112953186400325769807600314,20690375489098811789323855905823419,4040782583748739252703300098749,2535592586410618531096072559294,156867889680276666048048673754070784703,2525689066538228616156698188480,162184315222353895374032518914072779457,2535607091896906265157354625731,2535609509748563508813944888005,164843826037883282476892943718252681926,139584067074203104845741877975860843308465526872776,2535592584787124941610959248073,229719520423795522978683594,2085376634133427448864734889298414429510352,3070215825937757376390993779410,274490611761449387114373338842778409686,31879288760580645821144,309522350427382523064326874,29856974723800044624553992800017115,85080734143412214383964900943617301213,4232968350564770575679285193974344381147227312277165513394521597156062,233350577779496902615505640,3070237586159770563149747755754,309522645611279106643565352,466979008735815261828708209318584038624826113342511931,37193104151254522698559,3437801333405850934387841732040594908905831250279624143882075939675021,51428270740486111556336081788843683434434222103917270632635305,93547479519631654614088041470334988557776313260970,1897368297006331097720720141954220698035989754851178096255743592246911817810320364,1393949454384046684321048210769184885185519,10385831793732464285973217432345588,10313855497058009988209339042225504848763162586989225879216587478502749554862704371933497462234111]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 447917280346214110203527347110932613104579103402487859085303322595620668049508440969441196966464131003559398423918371921909165012098214234769369607629477799334095718561170946649533791212906038764242440928385254675113557632951179365751532947774282467125374771143983812869646258808313833334482220654289163741903778910350848853586563464455651071088432716699561060442615175088630618405165872479798739476090260726790861949797138746262311644234287588322469852493593835933763850398636519426066338183479614987239457135750908025039840627089380746365049155734500856501690715663130800807557152974775821999252141537802498624866596863944450158047853202945614112335315000162514419718150194200898962736523080988965401389751507721315035701616760503042397795842561662008833539495455313854172519797102144285907238804838064177643758095508291701162106135777957174385109191400965717441647341112717359535641607308116385704320140394458509072263777551679634663485703917196509418924745033974841555009433632426507382625106252727818801234781938778055056422213266139119648803886249199561430047880862345405650219347479357512265872929671033310896397429294643374315105648923108867335544803700874388378916169025253965341059194308899668294715148450024908466085733456323360326438191230564820230251859129747077448276705703873743550869939430640723819957566892294327364397407415685261403194654437259975527366348141097997844535634132509602142340223686097459209368795758514672094114168880418926536342312957106829567084487833159430473105210604216155864171109585896662607469928483604074694353714656914527458790206890979880743770590471143447068545939104551478448800705880452123179530382025101195031946455568639725964892822352848653306369923465343600844670353593888713559978917689589482646979044274667288954139777054270649808374971569504473173249004635235216477199346164068957711025770753854606582763826567692341798293006938579273924651879969011252422232003725713953072365550816540620069302056812944765627775718370460821699924057006737836816782634802159331340868843164205525166025963823200690920407438151711485050929491477452925369859191254969095616791033593121393507772622874318107948855796148888386072780215266588191165052610740309837821350469629014358277288452424543259947155015029852739724004587361648602946581750186586651314686775648643486886497610497406120341148576970242006020091379131386399285219260140489078154529460659083388747228542560482101917993248418957358345091421710651537942816182314787634985024902151574562262262347514119743104060481399464543451341346437292740124850439072207798125295028000777169620837506073863127193462739134437050867619461636113746783182335027661455608326207627508173946782675443725895412831955977011970079949225069576705630801978969692675164690958453086894732794901519918048424547974166154692648225124195076811381838251955356744108125579952488397818017142645942263636501932926428253119360019868796792264907183636453357532217074487796281896176968014008009212480167625924249234681544025044860696394979268791795023375609574259208847494448501813587377143487294658936735607428481422444384083906248583288994872292057425738130988947462337665410730909222297770581398221249546749038484156195383903363735235798818203270754574325203404736600340163101677531819188963393295324489346466540)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [466977912431137735284943073719633184262301068824878248,75109576449606548619117637523169549540,31436620943808122166503,2278081712621898119304597871851,144901268014102835470890397018098179308,631603954388920033909855359428586725711085,2535602251470738818253036756217,10385831793732464285971018409090304,466973527167935063636330480957231483084228898635062529,2535609513290428392381191331076,51428270743460630488727412308568905458245935121436678164454711,766340952269380417609761215398787720069946145885658434,37634835038960754892099,103686598897603809198485245472714923397,2535609513438434760912161185164,2466254644403037672533165743502,170161386652043613252377372438112804319,26861197685253102411233,51428270716537943630489596123179278324428861513319905194024422,1241465727749048596121599325039991371111911,2416730996874286876269943594472,3763492480381408787072150281705,85080734054256347578266549795394035185,1034566075889628501795970673167860230921718,475120244689819433395428855,188614861280543357048593912,304671740017590956570484217,10304662541230549940045854631140861,625323070212846399733907980558687029680969814346370518411984903679]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 932615019919391567801552703645201003276075264092723461761183088811111705303096523555626391842658199286223381672033061630473754444496431629015761480727074468887292631508647464544019044809993292525830010706447072199847251940940175343227311099206274888567173480123463299855046576972647126685005778187083545202732618786986641739103618432253669229642707267314292258039143192482482374188242485016860111483591447599945076231609970618809081120882265086396845568562798321592528858303064632163722225953049749598601225354944009831870394589187384852898126762308483484124269733815328234348110350945284514510221491038873820218980296215496764660895118084076149642840094209026593942723690190296352813013528469941826766882718499623306375231149929684636888732215599742529122584633084127812845240387854764384780617364107974792297150533481794874958395906204037210947113671374521495276895350431313053626859690937083731810974481555945108457158463625493751110590498233419535901343429032077158584075598310157093851750003806115695731210120174291256555091795715557253796304703579805800952192815065185466946334187213195440321632390713564079635569989753551150640973958165363241183107486889834839542374039300916137764648927332057208387274576378056506453184192673526449489763390016966324557746277194292310300774423203797948580739587269362416698249598916755165363515919129404040120170105538449111409232017855574663942130897310146054684404438088717584097884858211030791083974437292938808340184288772068047668374541834728102053677271702301896743929676407215579075351104606610854630122498958926490723927506947797996370886790087552901739824234740291904911449293666909666566919535176455104142458603782862077571859013281743213971386755493877068571566036782206501890386720737543739808384506271795938107384168668339299210495552341662577705604551065835777347281314210520894226895523192278409612603268288607145291200681043065456259549823784429357784821764631136295458991865546283578540235372929391437773507251365224808771720703121585616847347193917036465298648081269821646844008347960628610145663296555912254790729299317081016864277191781030589419561386365457232348795555295832888669059031905386144087660758436199326186930056081091216020459012738561103492400786166688927362828868485966209017765226466096093108345080446890608532103304287549724146542336477673578346657139450031500521663240599702108897880892514520268942090952922906219686302192614103173583401452725658892018153835118158143518669042699714293872554846885081870131626133090150786901475905201629338321715637561394853063493249192815690797130434072140855240468834108645801285268187986036041657762949709237070685987631693056909244343994439255371715986060462527324791582084689062877923311419228428568710149267557853082357230977915484360480278626089693274558438902416109498562269586737532419558860154023845557533493831209122297115074514684035425916326224871646655787602826924847318513459848912737338091137137)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [49819812236132870168097051005561456111113615021542000561102369,31338430794094410543228421303271591336995435646623945272270432,1339498958034477301999706242413053505904225,18421450109367996951436727599666511014476193379,4732891047685195267005247870073134200980513668072372838030,17525982824085045970497349838446229,57003113632634665070931797894431308158564154154647,74445773698568544591579645105014906520,76735950926670308411697885165700934310487121417098577856896665,6277820178908667368542901814509448665303612096489402015390,10385831793732464303987615941828255,3525793483219698919139366248097,156867727846897155285223456461086924453,3050424501049752415786249100966,30992789678531565876379096182628007,2069065681615862216261681366424210197323433,4107749086650343083,270831410996936424983109292,309521760167611957566512813,275662536672268804435386030,3119749143987603480730615815858,275657519067782373536702131,275658109363592732242484917,11419337386788614382557800826826622598156000951,93547211899798242338529032669502534424203648442042,3451292827079132709729922307260731984341828586263717593280492180741823,1248202786580315679209051918441554124314705799506239168,1393958760278249887178221021078019966639810,3783299521305122723869572931268,2292293568228452359866552583058230631866056,3763492480381156550302202994377,10437935793404823669523213220000890004599348943,7577124933049690330977521042614313467802780501263033507558,9220415122702263013691304563491924081529207172095736487655,3451282951440244741357252095620217977341854692893185988734382274125545,30830500685095894815801069962927853,93546855033423904722652987114241309608831630581487,11419293827322010605549227276090330852161887985,307100217558025772926377715,2535592584787088897419703754484,2535573237251068084749593452277,31338430788107004067430217118890335803449923468012172976791289,25151356648452781277227803432656634,2535609512109836771668075192059,93547479481507398039404638423108191144070809001736,1125519959678431445953234826497633251140116385191567115,113643171509142219110277839052730349401980532432711,51427804697198045662449224770770244466296322619070658609291096,93547479481514711795524708476845839850314385989472,93546140995724400983187529319353700881857415815018,93546141295216753347006264159709158993961065258867,135416073298304024536227701,16530282385046878003062,256315297474860923352915831,28485213949601381162873,93546854799281719004016631492287591378915406258055,1897351106578013047675065134843431709961479665974395612626834730877667413920194447,10036549595109872388946693970915414231153581996,112925363576643649986561862465851429769871469366403479780658900410287620457929610122177340985958080510,231612340781369634864049819710685217581827616522182860534854985194817484365823]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2285111847220213026955448713568869390744006692322093823671714537403710184201696206027154683367432118031344370892737371327267914516651411107678103937910413969084747374304529850376951455142030716779540230310880587765065266802449868850831596158111556347432390955327789682712488307173089826212717703431909443726472716572941309489243290333259805832068962915249392049739250583769054290377005679702222426990593280575808609486482061711013252250444241664797325640263619787369992129161449134637749292864961675212393988454235877244343409070865375104529136797804551994684578172923454016501193051465802650974612781441769847250077360633256877452870063648536250838607686908125948376968474009228405461964983424108268929496841499985521298936805817108130630001350118218999395129122935861042277640789841836656042547965752244445973464319471355788545513261080242377419764464332801441956256501254788622534063922094409515993939171958787984619175389182205905544417706498027229528988614879391175839653238589020185462825782099772506653333621370069847866485980602293113596654431687235145448253853076194233674007505324483807157397742031263835011963918536722402242483493820783883575847134819116590129208319628469470643343756979170983001086507253076693381516826667868172767974366514861762037128950100278357492849588028168350496513432358939111829097909643706334104326170759496286407622583215224965830975685812529308588235132314873068066297080113685395407376954860344800563960598274198522137941924927794231214458032627116159183524515597791325183967693672501356003323954879076537889794762391613764627763567831568297218311481236928159374352709538651079388814228506081674056127193988840290005927982595319199263869518166235891082527348036410028625312992820018997228706569054749755406279236714038977053991139880500438541210314507503404497896296028388601930912780210136174158505681702072598564744499398257400854491745429379893811882134121504456827171822143360001531845639874352627859191011997109605050126635406544492835282715342354640152552181214471475258407716899049893185521270709085072145119233742960500578661230788073736737798202609286818757321576665974482027409893082704926102248355318918832553987065171535341808566834475938355500872337547345243260654536082186539573763912591386834707240605207981177148735953462499884945186022785310804260948793707413294744499552494935628856287228444186361770907831825766701364306612084313073050343097489429192971300738466116036055863273383552598857737564941946355406201652945918372430412280212851175246879060848543766968723207110202117534976312684372970727167778067898143270052195570797136058334862669960018079486571924635986111458076247423838528312528380152753897489985803396805176949821360996468125948690486035896961586270422240549459465913023504945339504805614204891815283749526291514977992797170391970811369938971245188714745237894396109556447536878894480836613927926728543851358308147207431399981504309184414685531900281259949963121883686214731923749796632087715774096236352500628456862869199782537)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [28484637436072520851457,279817260430317395518330139766388826222,149553809427910801568795924205245014136,11419337386788614382603742517071470292229824634,373576821215871976015077500,2248733440337309546491374829143192973844638,573439185404014789806052209179600098885670166489589219504469712732227695655473253473114297774516562862347,421296576079446390066784049322150248345839586163162950260650549548,421296576079446390066784049322149842667900684412316905842804662731,206044457409234731477950880714941276620,206050461220354868731374288618900464078,1043079799885172127826592144458599221095038755999754502840935788547589437609314188648981996019,5761841966107280251690560893545409524889964986546136305263688264498396141223793539603689883512469929912574463]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 11873500369428206193834029249544035935466931660290522933987842701802221239936099614213077711990126829896255038236639599875793289997310585592027023642457908670937101948946540139312197206988309535701524129730769742219402253483085054433846518268018050921816430581550923273187125486907869977376512029852081439182413914897007009448418205548779217703195359136919838271161152572670586951882725967228290154335667965003099953926302910666847246587168959042381286157589069845832925930009543097344348014467329996679756398321458963422259052847103670758920359792969994232852981082835397743635265677680206083588373814382221243616447250161117701163344277343133156982640533383100981234699283928710117242901495228098360245585866178402960852407682022400095554521577486465678633203046148739270503898659542560568276674014436843791432772343615531944869229003545033615010110962043168993324793107981333972944311676830659059439635419947676421533902640468662436395771396428693105673323945301322854513842949188490221290794190707463616714269696955556199321382246324897451309596508334812039378873559348031847039072198315894801222959447020152281796560463995758018925172228728869736313938786925480015481864822428287772014032314880007865328908452921618640101530783265210751743036859752225746689210211334156796044221567097549092506782060463399672335735059841815580863524531413947103168141597933384959992909585778599476237676732558230376748765960881263341352954860885221584464674063360593153399048018228559140697632405819575305518592475775707420759219213527389298026678880164824100827136485099966182714138998556022892382577253614017545953333825879617717945203210612911862612309702384446913454647953930814814378183982813374716145090489875563967928734460172645065196964701639625928985736735720260259768614103604950088252266890266688887896828439158253230748007326315150535449298404635978231027382987355734421972123445030691478997824063120563055972426712970322008101245586134442983197448936600781478115113466364622760868847751622938956745701918669542478357198498553451380798717745386107170379182905513550193934506761880202153150903485410042774439230471602994581089004926613723237493728831040375516208266257921221616200275158100669383478800170112945132248578908636297092653731183462984797218220828495919259092136033310581575301813169734575236027255502420307576367481945606330362220145021303604631264642017829205048250465978143122319269794016338491216636001174372677217052002754109261270143185179955538515017323759000680175262536631057138057213375491854386248745464146836676622861614250049987210648062052802740198893030017863181936082339364471339302765781256193616738264515049791562262380230122232046409082611697052128614926512279822092831000874269151608037686583336169015666635310718783531484837058579796586237743252444667162056106920829951912182773251991533162077949)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [36562107441456442763436532685341021253244933184542894543741646,6277808190575933308404446383150664607702187670173970735848,11419370059878176119613181171605585470128268009,2248670961509706490331322045985120718824175,1125473186451626883978036085197965059662990455236403955,2535609512109836822241314644725,309522645521220304209158902,152368504221229941309698719303516429405370747921143,170161387038329261804024569255590503160,37340155633507915408121,309522645665370691153437434,499298908349729660140626683,372358007833314454061359868,20771653705709708188312404438688509,170161874024146981902586506886037512958,461828407164722774384026367,374784861591768865961190144,2535609513290716706329354674945,160191284693422927431077164956466946818,1267801733813949064304158614275,2535607094258377719380438393604,1267796893239991584389442708229,170161874024156646520579433420387394310,15416433952269241792575318232867591,10142205125085246017967721440158472,2227012522899196102722949822173450369966857,59819560017913151027570184429605430026,1312285674331507567761261332936210210759435,10304662541229516724192953669788428,8276074915343749669611879468180237,10142413177598518121249085675250446,849412585440368863325766440485143089292047,18199259321765422801996559169133227443088925456,71786750255154611560057517348058440465,18421373885451976025779508284618478049950409490,17039816640556232254009918674562183241630753555,2466261898843615266239899640598,26861305925578472137496,170161873994436420959737380288458531609,4090226434055945436083524838171,155537363788557405020519543033614443293,9817854989305323991041999526208287,10304702135972683325216325318255393,849412584791103975041684476948250951459619,57003604374272885193527281966282650526130727232292,1393962083348219529120825296243484200411945,309522645611285702908027690,297428516934256595875504939,170161387157184809810473302498896388912,139587233524107021248928040063355519183711330738993,1393962083591657961967397348162566739600180,11419370053895919922309264083928933790064190299,309519988901836724865344350,421298986486512778552197362265288354411835899787451027645749142428,25151990559601387168796283664999326,37488107697127642932128,30507259828220997647306706574943138,1306805259028722292034089935857463781008291,6081606857168860414405452582153545960935477517935122359274,231612230515215739795382979143837756082864505831830166276178548457384373527551]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 100763561568506726659878704887229584287305938668194825260867135115873371565062605466685692604036503587144374077911403153236672644595569027320567900507016536349706554376566497903596625539183971925975228943658885670141185118921682661798793464679840625413238322960793286817216544957414041252565609088108417032634438613554600456487637173289672212489820617641955536281954228139452223733061252749655300115601421783701117464932346917608654254965801361623232821648541174409697955056543017936037791663368827761867074576351362946643438837953864709715129776529028304064438546357134392810456249304809915911637234269476046194383351261209431283903244149145238846717166095210486596217521899668621290230977665095496370168036858687777278714124592277167657935076474549220644531126625646564429545287977980100699191057085577378740835455880288393774761168259957749234127827620792970390600609210537055190588932299734929229582539239938336568264212044730222040538987432463637892285954382527379536293378501586593589727940033198270952113522132559978221527616264296526896292755628367461444784690364408467376381545513348959280204853231857530052682170631020458058156985055767060804951218296267993813609288097885463147613416526452939730483254384068430787329690978867876645567402458780024848052209030532270551748489155987146145253816471193220815641994239216609904334819866023087385393276926458050962603022637517249145594432122373842602179425642325232125806346356251160985852211102456189035107562101892641445617528790113076033025244931841029444586830889587063202425265036235690495242679929849894896663742010413433463322825164315776868199148213484212894685754443136739468124684827342593623278553434972886025731101687986330278438483361414645616797897156866493085774687748202972355833483035934894010483125386280960466176172200601078371106131186289992389989537592572406611904550277854624551088476830725450871268670679587909251608323952358541238632926964779411490700909675701451314661848754161325818297469532809848783582588931800528903023834769774752343609329843292089876127479691233251316724199194921941789765610193223008926510874907302162459504096911569755725654760418351153523538789507623139295874743473927056216182130971955813246375005728515010497659223901658709780216190741979001753460035562223897230549045549193444889867177078399756115726356211501378349446822340968741652005736624906465556605503020300265081919405420512400100631376059621021566047648322338723770776784614202819054964231956273835973585355156650833818591021731228395405629515042116735480090522591227839066147374972518742458596558158874980724949003032160535911174385328898909857903295831539592953581598316687066539352160309882792582990895895308447410649085984942471076784683278464643336114593783879360276443073510008010945299329843679485069852438595103468512137207866364116890412103173974810487676385278935412555145861373734159452807047632335120765048119285078958933928806001393366276953531693840807040673715613376638070481790230813039794359957337287017020469794415716381757468411189946851938328)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [155536227834934048204796763342107452556,93546855022530216277450441904768401190796324119694,188614860127613056348726486,206050948493418188057363598731558298846,84414172420100960024646239719670457583,37488107906035926082800,170161873865671311404612815833606792444,256315298033210503748822382,307102579209641568996369776,3525783811222792113367361430983,4468072241212073417,286550102550648480237823434,37488252056408374027725,1267801731894731082500184090063,25231872200905842596323598260544976,11419364609377805867747980109156339573301585363,162183666086187188448595773202815952343,1241453764697086531878890764729037181822424,25070296340731054747410672606914010,307102579281661762995987932,309522645665322302977320414,17038460866539461556807138773021183730405582309,2248670961509864946656350574660313175959016,93544713905959271507151229705352850466341506655721,3070293205454354057680053282282,20771653687570064266812126936311277,36601618988127030126063,1393966071762314178256938989644094079116784,2347385801311392010981060388337,706470171562447216413640861775101876545089741851076091,25477222246514202538200337923614205,3723878398533872721526152504831]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1080782340910523684110248525736508011016214882576950944133550431611698343342370786033187401604123390553449193539637388792979085331553617190062211492722159278406268395954803185053836799996810914649571807391510929473885100788426614180435940884424224773042253595928519880764335858755102587587884386127591692824428534229595060690293201065941778430615154667307871923143410569833754860726175547206241730001462605805444703027919571661847646679747411179123866151360672450499146613288673754419853442885694437398804458393862342508091845501257786397286379760419261848153165089901351531297350654459492351718281497003723180619737995738288052756599159526341967184208370969508210168390166136661253601117665252201067988280731518496801651356284374254931961171517038093042883327460990265154087971295538156212535355348478866271251831551216715599839746558722999953825931243119747298809236090739336919261672851552077241156595547805987914456299901956350027685703021640272485980397084269149166680520863251983596401443168314656963675552583377995520888907436560628680713388540189665843922186987339743190232296790886452123747599797874285996160446597003655739495829305795776738646638246189088631693045116593286742355810837422582989052836071314352184230370587213148903674829737917071749941628675497485520491699135702185692749269692460035625988300740937538266217636162175098819343656941281672531921270537586030961023675795116866454670500878105678001679856313812375974259223752339021764677861806716398504833949803523838551881527540144939756965157207257004308951190323754031469411117382656970242103314204983601763654956203544385587806054025833070347062504135963876416709842741157508618018080649029814491253803360905028324195204571173308661444166428700113045068474845525561802175224296203040090802063109301062144305723423342602280881875246530602037584461012774512360489132180958724366694100121688253657919814544902061020386942546882828688964355067158446060285027755978662443160224087705328082784331251342030463552273690223369212062265140175883787026464566290446157712320573791615738523617997358948407458846566059453697555096365499496758148423321455115481528353046560112781582289244621417251640036231350009317794817287141697664162657276594862257233346162608901288544682738327014279667065840884082487838665489402279791975325062908310395123287800286796996414873656431575834516337357075568635461291396973846649097475079242661207707401458979753519984920700239669525380119436993276683277023140043957385187311258244466055966642821052515104543653895857130995669769397114692203482031992024195715370984330415065691787296197639492361603868106709461929653286752441936416005719525298682438605211157014576676775360699331995286691040763863487544524749898113319900775913100428052633034493712760676214392801278221938309074529973357042126079594289950690601441088734470984099542219330365075657585733556922916713241025249105917027133569497068043672141856077824534544841172223871860539193467158677607233510841098389208018940417220402501952)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [286547594045645034651264512,220050178064550389114775042,220047521733403773596739075,147561995675193791893482961208871527944,2535573241235889101223127459340,166173459780896683451999504693614683663,162184396411408589521477348556355544592,309521760131525973862295058,170161387157170296649601461016731723283,3367348036162021218834153350676,147561671156641343425593460808686708247,1383073043468622877506026737931354182133278,270825063785559854794876447,379621155166037741365798432,270822407454413240618853921,252573927672395255930773308916311664163,307103759801262286407673381,81756933848534357692519516704634185262,275661947133071982442358319,2466199027173480712359175759413,15416473547005324375427447540622904,270826244305052601908143674,147561914545556587245638548175702140476,6958322560395978844039867062324898015043790398,229723357652880235920860735,1238062155109366094078000539200,20203617475326897377929993556731460,2535592580064181918811824891461,2535592584786602444881293977158,85080896363065285325252525538802050631,3783299521305122776650426033741,24339961177118580614634365438305870,309522645683363088960824912,170160737505956459869546609664657860181,10385831793726266125914656277145176,37783526007417282209370,2535573241531181121590555879003,696981373615767782922593831537802363086428,3825492039563798537780516351012791451711480812893867550312,77104392404992857814493172601720219246,3070293210325411388047329142383,36561739642517133093007269025731870477792297592342632727455358,27451890065298370504319,11419370061872261135756202883680462098964293249,270822407454404444525831810,9220594748565326062807201683402760381526230696264298047114,1393966072005653558972012535626816637773461,25475964284228668315058909844973206,679637979167492260349786197259285274093446620840627049990403794598,3080135061992529484792206763688,277149067753019218712570960580185466539,25070088303933818263084100803045036,75109576449606548619117630926098933424,305893801810869588326655667,14006555826428095419675884380261923514299492021,10304048454061554695533109202691772,290175846379178524079433428,37488324114027913455329,421300394004129966766758171192498341291254487147639201575394486014,51428197156736270746779013172609465147759153452822445157132032,10385831787681637027841510403778305,5567646993136771134686861153049406559213431801023853984847895456392962,1393966071031850314826349445111956466706272,3723878398533872699523302991718,51428270752440096548488484491040526811435338643364508146214768,28272977359459925919062294190390514272939262019312408375159119057672611713,3451287879315741981690277240851516542037348036460958839384961505437582,2290135968987585857637576028660129964670137304160666669322663797270031280145377214,28272950307354558314006751157323281457407244867440717728643837727851030526,57004139635725092711867584151142245698276390283263]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 3312766974716043890368612299271389064124947236697613340726653006341413572039092494319703477882254668555338371885692260889732322567204680004947721066605984942787885630419675811456465015676549182074939386061072943631343146390410305181764853744345939564579670213069842796143232605569999964516177796717192448548208440256425666204399161654411143152409498693562734223666234729109571693181871353076686497801209682653534940211957065840850675840892612577065506911037438947993689065746508820008202296891611573483171271025076018522356889927432573544744683606364256953006465419980325935900131424944240701768858394227837992914725414689608383164268005753257021298588848406016503474528049791227041750126154875854863576225760682934336701499808304605977671174116798287445269549209137983300429872257322711044810412613553283515664724662614939169527178787688359268827447388674566398566719911634543877401155671200401756767344789085110265920417846087655847743016253518517230433231296816706484824308694361110766652411407939125879614558874847463130363058130923705041916161234811564856933006283225880498054224142120722121444648062126640493249021703868252139282155008721414324414954280225542892122889698492666602408093374932094750060633878367487215626866944823610885261351967092771824665149851642496497221617304128108255411565338840396818584077307777246148922833812053980798461562431757611497233725487625483808006452472801736025994906991494224690023794176119545359392357299838454894576803719799613242509664335580869141243569363498566738076010684854141378140065093013828729573791236017541953710243843587298101388128345945774762134202678841580202325088730437020723473699542425718369191907502324349459714300156989401378810499575649122942583580932315713019364824190881936660365002317174459362226037790057427282223975243620141665197778394183021348339538695853357053871812729812547011627767678283517622775869799248668332166774036852713935916327397221359661324244103411387362150022243174283689232366590311124139080067083149888530569743087789764413906914728551971678126717442596424996281175193852866179180745010097455317353131928824996853249307332821580191159193088417683754845385043650403623995834225487613111175000505171988028446956610232928675436160377499548336009752614247116076190774498492581688518577060903289090148667319738510210997725442509738636006093989430474960886785086026267886369100695347313811140125216542582253251270478101718415362344632662585891735761754860435464499052337411510641547103351171643811468546874112040977454420543757850487510473292399944934944659683495185948011579312101181198003499404877145482895000712590707942221330718533633468709940978642277466482800232435268573358839585601263525380549982314803746517122684969315910281829802047514716490692958341960055198363665662774548278129633654695779671206456449406689172343174813487081340476832496224224013744638665866560624017454119848420652546369329862550096514944263281332962863623473733913822846647636205862264243597609101545240628937595923263343391742027213708136730689295949620312527119559549213686638747073705661585452989780710943191240739208712072275808673832257687891981944519413666)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2188929476283169613557740906538,2535602258554342583554009770036,6277679483434107957967763186169694850844992165626352904570,10385851610442729025953329240058236,766318296317618352186177136418867468883718027711752574,270830672082138219718519167,1328614575402259205255085142789941920672129,1372178025876633470773625540195979812448644,167502525319324692124102191981284436359,309522645467177119419148681,3525789855851890149130914539915,29856974723799454148540266781780365,2387034944959824495105736059278,34535710009978527066511,299844891680778949317241232,2069065681615862216261681366424210197326225,19797890041791246993900453969013138,3723877190198438969443599296916,286549955481055059231254933,2535592584787088871020418607510,309522645665370679878855063,3109856503562993133414639053209,274495966981184685871136544758338824602,85080896402675740247755807804422826396,3451292827681857204688782108421130313973147677345858148759169116547491,2535607091896960301766819195301,309518217960358054099691943,1393966071762314208481560777982074004842921,25232436770474742363320628578232746,10304702155317857622291826936687019,11419364606718619441972081553083428577204906414,2228539926482603772239761648047,11419364609377968146834271049928504314673637810,11419206664517138791893008950116418564679084467,22717259503954093588206726867986868,309522645665328900048005559,1257898209957062497617536919992,4209129124560900398918926805433,696962762638974779201728949446153438276030,3070159005391055660314035694015,233954512971077338478296418980930955712,528176726389724575761953505603520090122692,34156647478486546852604745595627973,1257893376615039338133457250759,3050435389646198234879079262664,305886717540415366480406985,295010370147117773814409674,25232575411297546599930603275495883,10304702135973716342882254030088655,93544713905959271507101701223006282822718411647441,93544713905959271507101701223004481363076254149074,233350578031698460273420755,24502240263407897550874485151181268,3050435389646270299072333752789,305886717540415366480406998,479174069358306724394671279733439860451800,1257849846726135837503725021658,3050406367162404157555710798299,3109852876785516261938224769501,372367009952535209028397535,2535609513438434796097339107809,10304464406750605471758573379037666,14006163906221406415744831407741797041041549795,2535609513881156653866368346596,516750301939036736203176683019238587435923765177158325423670340073,286549217377104904187685354,304684285785520988619188715,30107896884559181425132,33650104151658129172973,217631442927400348351375854,34535439787401395218927,27451890063096927398384,34535655960183509002737,23024130987472599820786,30107896891158667110899,19148337890964084968898972359731700,304677201370999989695064565,291377245927299041492609526,276868365204466027000113655,291386101679529702525381112,291379607488867034270149113,291377246269596802428578298,233348806928094602042681851,291386101247184138297813500,291386101787616093582273021,286550103253166006473730558,233350578031698460273420799]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 20491723841223918920581114677124577912402291433715829624641188146590595082076608521782590189451636327232760582628971600812534583536146081739790857411343344068485179085508573166844620113148032518990108800839053363847061857424372810741275552124699010543882581377804764834469534520821974295211108762840911002410804380545505407664441651456794291815308070844378436554048838730703450711153570986131800725507225366033476923300051063836176264294821940251193001104402953186686146041582276763330383724407855969677365685501622170918842309304901467854724138682780006973222408428506068451974970716599313176260096041158594190451355964070275444537196601849079576861814782447115682956361503561414948125169668104833735836284005221505677308335347133263074596667972213157870095257851834547523279939368364794734811483295281829760779731589422484569282476413853007461982575736374534269000051371910080812601833024198578513532280130217514759946830129920651003562454688121176652848357343603705250012403025580518805310430049411007589219253110292660308735577112165787783341078403666493182036733497406949277929182816108283365521841068119263910427367535899598517630182648889847865920763086790832147209245739330797925913473374744537635228139720260174842518869684948642375841795577608554517603258372580088940918851490203815724695856625244670597029141584326573804688724086268963721762455604171702709148882891583075552995024828142311966629618160031568176415651150711568187098819956681839055305610465863995387841154924500649420011171714734832644910804750252435225841377119115554408104638755833632361201240206652950854530368391709570185174525390256479662189222532086291129833892664730796494119734704581583294785321814427297199671990887468501325444939326541755578255847473018673263283482526470964840806593072841572294628722014200863522122788537624873380236010173470159209552289041855713729314610074253988511827330048150609422434187794602130447921619376483925289305217289167686385042179633742253670034407086271129997828447486834598616421222861412173261834735133145829121339481316212321431786943398394513889864381774055603681447985921169051520269736654127352223595550418765195863295690565537184620052001123296893034667257152219881591192363238003279185604912304906005019997596329574134527174195187994482613030656722649367791809626198296422853586363868300717354146129314220114527690859681058302947581768831886629464780696343136800750128132960129677969743160761721360274392441434068426195335651998134871791805284700166107291330903251310120791832622118982995671145852113601539655219775924246284641159644887409949994302059987833055700370224281243322390019621255413934485840306310039780712238209053706707667438723455994988743188395180014627294675942887913119364628881161700017450279814962124907913210005417172454059016755049017170278936738876976879146863381196164948998087924249830652008492268233568612583472521078754588429076498948095794517445763595711884589257684975893719012282862784487366178166846213921765292748039929615758778261074339058039131528392287072296822295344304575750321529741029413073106393279974424022873376234121401684392323811510980964546194038765716398396468477523102114922916)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [226094956790444053603691008,305886717540415366480407041,247852817170000828301191682,247852817097925642077219331,305886717540415366480407044,233350577473036602200435205,233350577473181737735301639,475130869257704381985466893,470295165979245865286642190,489637979093079932081941007,479966572536162898684291601,2387034943335394020527549852178,170156843362574575910134826440346970644,35421856179289668889109,1393956766192807864975043422013865893702166,233350578031698460273420823,37192905966481294404122,33647816052534278269468,271852114611718274258172585714532526621,11151712112846314364934975364545932863573764638,1372183347169914200112321545947587411847711,204716203186974939615402552992009071137,87699421062161743602617001059407124166886458010146,204719610057316475021718918139340958244,35422018535405177448997,233350578031698460273420838,11419370053892349831959964040617756699090889255,160191284663678515975019053803954940456,233350578031698460273420841,170160738060650326441718982474143246890,103688383868510519934132201665868212779,34977837320018503051820,229723357652880225985800751,12657055529492652490049468441438769,27451890063097732704818,304684285785520993182591539,309521760167550375250668084,36602159508052907960886,11419364609375695942484355215207335670798232130,12657233855728945638843095019825731,103688059607461686534560660108513258052,103688384304304099831715761307719182917,78749331248414939040843552436046031297726182423653873072450118,679669720460321976131866299861060255158460532367266956681969281609,3060960299802595598867281235848316177443702019358055238843898890233865806577019469,473921944663196409300658767,479966573761269555174189648,470295167204352521776540241,489637980318186588571839058,3825483052423963085577607845774208959050262905305051310678,493264757849096867300649559,478757648013721317204175448,484802277111794463077706329,475130870554877429680056923,2270467642266004383736771203304027472144989,7699724575222299928421718676247800815472975095895483886175,62276107580892768071653588002088194969137025886032760997980768,12657273474646496345280767196277346,103686761533247053860815310798899522147,12657273489155673152846862868163172,103689925955632301895366345899813775975,16949415780087228147821484430171712721669728876,849419897411359602988131874632259831999086,103688059746094045972994596294829058671,103688059439084916230220288121188428400,103688871290144790111236274634217106033,57004273527321197655506653944249223147525883439731,103687086091419629838320589221134477940,103686761364870283261182918444146010741,487120775717405279228671644301103592302810374941213259410195753593,147559480359264685856716325396862085756,24015492190628864552934718363150973,4090275999424091673941211458174,849429203954798005319219818421555282455167,12657273481902561029092044146879104,479955947968277950094256769,2535607095586705468466754136709,208713946784002256839533280177427556999,3921982653561765003026821425801,3109834742898240070094595467915,9456365409996451167058125600996344569174829713,75109576449606548619027552336482544274,10385851581424081560124197320829587,170161873994436414613859260551993436826,103684570864647597171510408370233060016,1257893368645937798705734527666,274490611761449387114373332245171972790,46493614582774980891508462002613186940633799399215185693775016713207458488,103689926094281587328472736399390288572,304685907693658659294685886,28272990844371180389678948283223388343816221426363427106556380089332673229,3783298311641217184497502235439,3451190793743219347946514315143464339777921356116800903005401237433139,11419293824663229610087957200328206047440153435,1312286338945485643501701777074147151457123,51428098936341891913110026249599271374436495043480780817705909,6277844108440172352674563751171786056449767311825596984246,51428099032124325031113964510737924364248750488748560583895994,24340129586531653062113214096354235,3050356800613450082207563688893,37783417921032668588995,4543804501660824444815410620574662,295012731564574978445978567,518642755003768170244352968,465459463925894005077715913,6958534928498304156078443529676414306795531210,103688384165634261921698070579078376396,2535592586705766480248910162893,4576211425201859544,93544713905959271507101701223006282822718411647968,1137492581448274460721085583591633840938641300895181795,93547211872571664408084008032086955919344862637032,93547211872565015671917029222980901875189828955120,85142506886021207671937542779257162900508754062324,18421798565158431819317093642528166484890037241,1677063048835365833618763097342465165634554,50624262199101536256611909846305502655255325382750979825806335]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 220154411485706747831330884939764382879652827970131030161614758133922406465969719072995119249979216922814342324514353111111746121981352904790488823784972734323052020645269355676551183862365199601386928150070359202148757502377498922603077340957085356572162426404392399440784749976359409360820362221562522554228319644671859924079289778670405433079812416267691617626388941813111250970731717180916374531331796217695966488701545699944041626164785015701686352988599219923077393541031318935566888846244210226381885437713237538125583389604438835239990343911349769095144159043450125516205212564887685827158505024872811659672301000634962913990340745117178162275631602577755871431022524121337867383155472171471847871193758806752847458244678094558316612536426644595421814290743185243774265967023780326755244295272803784399980904674212523512199227525509139624605118351722374481015382510993728287624645709470447537922454955891267285465309198216024275795736659277573693898836185105413706147201167472362335008825813196129126859622157580095384598943024515393773880046221476861412759949252778136193478190004291898923921198524623245340067715887766670560711943987598979308022094794211228378415122405131741013345185160275281791335504609786290255227052378657924442303721686687206891754103334766494188965173350167584234423804832862175337001232045216962833586746342127028037404384764767757683213243297123011492197525504815765356870145105934812709198186109881156758824488570934760785835206250295062519185271868599315510241480456495372099424522415286025942992971063824438649092301796763819276424307199426541024165584792896424892185398139417497794381027636271460001860415958051457916223022583581940108765843910803366766330392590311530021504972199174468059565279923197953221078844097836250411117031583373086690961191661508322486291068797900329096735502625412035835378486081221622333897484380723596408545185207617827164193200825300705800766982550945941340688958158937942152264967290435614209433476205357290191691185912133781637381748696325824439013546239165234416411705468604907316368882959365963587206850996930353792864254903998643968881488964330570407734375037081260323534298326758731848771994163462305610374121295832318265408900304991203471916417272493203268720229448546157697310410976531611501559677142365446328014092714222464799961684942701638907786496548864622981845127960296165489234368173073996245610002038954497347840611593562568192070030789229320674891631193688658715640070926828497417111770233717590222715826139225347550833667266060666893940765079459638281073731107261475224396613587722564283528772776674521642885115253824979135648102284479761637710580115141323974503494487276257777167154016024851909821438747584372746461673740732554430298541041660534878346723021989015664764667514615903727173857188311979181897011300372596856456009185011755171174104458215299353458834520217652102088299735893765197117607989555334645533086152318421717941710234167415914825863131379888158855668111499415984322295194414439173472664985139831531368918760589448069095448347966305739813264632586788497023217099815629916175278302409645643529121098482893472163438339640190493151427012879183035920218641373455613337417504043559095517164348045937781493859624306192486361156971167251584060594251439064892489643429644413242835566060489157899375770464772860879323132330974)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [224887061952652819706457113,309522645665364093011078251,2535609513290716693142194072685,2535592584787070889605378649199,76740609653234259086427531348588406072218643867406396640078965,11419364614695285599810748205083104719273864316,11240936858418666293953748052032969633069509758,2535609513290716679941075217543,143572851384055723412567124454508997770,30992789678531565426005931521191051,6277847119133723698409118792602698372913374352641778134206,11419370059213156414124453720531647157383343298,3783299521305050683868794793155,2317687322395056865618732920004,297431321127621364546645190,10616428886552806591494512167110823611964239048,3070215825937757376390993587402,309520579431856258723261644,2535592586705766436268445052110,1372122193513319899582835434042355115404496,3451282952444899894835276277146410761168439673986904020340165875477770,64474454409112588224182001187087494411,4090259078890051788814550674700,3451190793743219347946514315143490929368350058310499068698539716128017,278084522940441689919991058,278084522940441686161894675,278084522940457085498699028,278084522940441688846249237,2466261898843615248641539583254,93544713905959271507101701223006282822718411648279,766318296317640131587861717061730328472289081643904280,287759176754973586400718105,276876482852898336198143258,280504588657459513487666459,309522350535453520957975836,461828406966557793710746909,421300393734270055732999642738135571483760635896275342068542221598,3763488853160849721467804200223,1257818414654825881338197093664,3070233959382329738054484143393,2971207224918288568648252927266,28272802101704633238584629660879177633606822177102927138877485016241024291,10304464406750457861770589613894948,10385851606819492837555239128575271,85080734083956028188793192325585906986,75110144763119784046696184388976094507,3050430551729400572706068671789,680641837260637130753822843051913214602549,62071807451543794120674157155556339463197349559250938684648762,39881383658228796870613430416479366459,3050430545678850488929169845565,3050356800170584100454366063935,5621570168039597755018632522879328285035722504568667159603057636715847,2387036148129485328607315799368,9024180864587597854027905862816258186565806066616371129677,1361294976529536858080047013021757680987472,588077058089870051169119714449497123007830,93547211562161029392378130639611159832523335937368,23204037341696174039784774274166106,3763488853161065929439658782043,22716853402798004572322498997693788,3070244839714706269717056499037,25069652552667210116034181551402334,57003604374256268302087130079401515562492333272436,309521759915375184396987766,3070159005391055660314035793271,1393956765706000319089577135050884060687740,14929656102436279525083733486218623,7700185562437556930752672487750956498500392709819875700098,19554560545250426999258214369734019,57004139701066615237049762529535890243992685522310,466978643360405913813773562728805649804534910779534747,57004273538212893556938248112494554202790798699933,1137456038509929202943984974793152092213231348261727648,2416720116099134441443790302625,103688952360337895312879471187275689379,277154422952948685914143639314405404068,103688059746146035982082631049293213094,499301269460948690666630567,33832178438796863478068328027958696,18599670912148880822589852559230967664333335984,309522645683327904588475825,34977837320019845230002,157530394208515795597996632554759171507,679631551415363120720521136303010091435501635049973358805788798402,1875126264216468329410705038244708374231758407656712305320361803830586794239208939,14050111999966381715236237859570050078838500850,30505942512520507678364206554197491,170161792696418813031447279873494494710,36602375933722696134136,1524568695273015048950920817149911361007097,270822407724426885304462843,270822407868786166303960572,19311171596153290128352622249684479]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 402632922483473888654562737928766812110084437599942593322165211511619337940447200536989449081584938720884586999843148061674291564852089595809838095825134770845921704798420951879727937766497151767674510985619026702441768845426692804632019625625418671188196584490098454078751185351338558601206194041703533538745906664480217461066745233905355983884627701923443602444669415618137832166676655870071069556664324295721192168720776033127807448210091157844617592141992121261046519417542602225103939840412799944847863950117443275153251515506598639497157495070923157671320507068263848867991050955664751976028501633119701078934909728908272849768347445534647170080613563161722521704055030276815286756231833768264326727925030225965621705808552108848795349256236923914154245239668000026891305553286837043641541331532086432767059091157759374524745756815235992096264301586979584398936729496196407562457221540606336606384385489647577674734362230813685104363906942245118988810393556839000341841611077651144972490511711049528903933516869814685681631867134911483858529239181540217527264284858563185131049325024369300207517905276278610859891924611056423388165909428482078788098486796761918776272678649440266735812808265354346636741238160180581913441097867463140209968972698099452220406816235095166802857439753471862859433979272362153161150081542837018975413700927480780550826669771330173686638070470624961527415951214470445680318247445899422333475064367106966575452717866762233214869565772005770125170601609686042603105265964564669324639004450846545535677519476638733312528893281982837375380913134141365321123530904185897285814546191493331936133658779618795000566303644057412895853632185230890968555356840071297046715524141422653054749693359157115710147426761304118168425380548112446524811817857931776134835322571006398875620719805854948752410618264906153347356565988553998065152486189301193910266786371474574522780269036043118381236226015554283410014375975024934449318095059466361559974165197873801634367667430978572676059272544361590372520431165975509216339788490650903145891338313766573160191555610249776917536401270913419496911755311956547658122222063917599079300898504809382203642853772462674912509564729790219206948251452826019124603367428927632189497861726949276072594655138167852479226323747891186495931318670782794115984056562769317113873826139974573870527473666858741150380274258983365410313187184711839621045197325998136379016681478865952970621442446477998849152630320447703513714922893874735948197000979677550967088287585663162045812792558207637270764715498380378664677861282073266070480730213966428302089216610471668927205206616713068365786960737660822488236110102474658262935494397309113045499691961587608070053994663508185483519277258376088246356180245290798807477774215361653077064745711704532630622151996597656748147864383811495519315667329325050646390968946727933502958018840132939574131038670658206767824421322023322940053890308290928413379788670361348053947600370598669818273535238965477239795155647355674038060966916163547438336142335294462747063860716738404479356189318118674178078021054669789143446118488623479059150371959902799108713924430152144)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [11419337390776704127111054375274216567612386818,309521760077478384851758599,33945864616753132088842,309520579377813059704040974,309520579377813059704204816,206050785818193509776291195886045441554,2931578636551375060898769284627,42076496920829020067550218250755890651065089657026138298471001209975909908,2535573241531181121590287445525,180778902095102863249432230046055280150,36750364191107796839960,272040927094223846230601241,3451190793743219347946514315143488935444870175895183668735709933350431,443698797947724023443107360,305893801954967168909979173,24339961197672090489566136931364390,93547211872569670566318134594358524863963519135277,12657233855728945855020277864836654,309521760077504773130825264,1677075682668208464557948565369922405445174,3050435381382128947448821460689,34536232493501968690898,588077058089850242918679794960739932810964,304682366927719370751422166,766340221563206829940380081576651560233431441876070107,20771653705711035615165629460262624,27452034149688306282211,291386101481371318921080549,2387026481888719408311653248742,2278081712621916259053338504935,305895277352188707668373225,301058098604442262080204523,305893211515041622128471788,85079760468884811355237073730827235054,1388510917714734518782482253193185663528689,309522645683363088961089266,373643765160979322826400138577350750021427613566487101851735987181983196131059,170161387157184810844229622544076779253,3451282952444899909806899986682598191030301448313889320051845960183545,309522645683385090199990011,20284846164660239679069400882589436,1677052415011667017040701757309147488857853,2505873561363520493799443672830,2535592584787124941598879166207,2317700629729882789373604146944,9817805417297810922429209673674499,2525695108216388159634749992708,2832579700150223467455416315653,2505873561068372577624974569223,631603954632338665762346855135025428737800,1688005245907538624335508336326903075942153,10127197512684841722500367855099321570587913583151006232342,2466254644403037800095841922839,3109815400085126236027799711513,7552605000010483523902978131607470965240996277459700526874,301056475002731200464695068,162185370066125327062785774926550675232,421300193063335584440760125770731907283236522055667861427399307072,20203726411631174452468216467697475,85080896402675740247773828800002207558,2773112635984218767575747276616,92085665628299200093520380252477357849739959086921,51426750328290750800766264127842976502386502225344100368789324,301056917940763950630973262,28272990834492125875541328435015557765994365111240081257627359049499422545,2466258271770792452143048437586,28272990844371180561363351672560149834743821015181754783710967592620273501,224887064042325242608332639,301056475002605855333822304,2466258271918582579713861889889,3783299521304600310704133353314,2535607094258197599580035002211,170161387176995478250344712982487773028,26861594252739836358501,301055737150991461452951402,2387037363106611702111205732203,3909590726132739954,170161387176995479578258060521186930547,20771653702081897495618810972876663,93546854973527561598673246603929548458396295769976,748378731548155963617667630597172458717845322288508797,206050947998215570072203844544036319124,307100218566832089459208094,138849614059579556612403994325138832383089673383842,1043088754617756954465457480007915959578546412267658873373908243732922148548108010986723487660,8544962707468901529772099716043557097386376439439865865251682001267090587710000800350416600444927]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 5444542554750709862443920807823684621602588665655713954463986814939788182382663353943185324322930706460325329782318726218256402537958031685617462156870897372604802487637257751610649889790715867996325876226324299601075511695243980703423594252808331468468706110557103160942705326854036329159564789674797864237811808697978774157448048875351412611345512401919471036570229142012361066047880538104341933862410303963101006609009620659635408754926685331423733707775393718086334954142089758538334317245998733707941349876322919291082417122471683708837443201825034895766704108087884694793745107410488399498006617578273184807472389279469715933294844939308961374846108341951759908746555318429553312120861457091821229212983520568322457099495382422240707807954289710942103636823378297186794722687262287906643205808309117153336247509248344105234108349380084835578882595249514125531945696768848193828857935087972758275867276649014271642187222068139301773073468124042468281794808266283937849635451771288266078421358358829953026397090202215551259625433754695080975063005133587400015097977609899862457148012913922534961745793598863031153189757720863995845650198542457446255402531337447437124179952018622940035756092474648574055469420087090156295713680327277037712174459734614141849039125869490774287021972186713347075107125828496256227468933878201619617252280202093945277757764268574603190120227961042559976316523716887723578776810643904264837749571911178936696479112990033268380355468805464114018950523211828423512216867731969999602669760520490120298733264041540371251991658279853446401422203147628180703939078278252241071705177229882285208950160078667279188620848557399024952554379315529633884624712596389983874231094944668160059968961585383216846350865511102504617112303243935048038508497917901527199595765683109768279470997785135333427999759571024315977675053305037881219125028826425570045071766227459764193059934489007577342651761118401766030395233550581141641178053390467826014616261443131384480504504092963943994316713636106051535528704360372256752316526774683202428272205666860611055709286170260132050184113045618972520969046768951481305008936181574412149537384766728129331780134401737456494208009932485432865423806131939173180509651277551315887887860353979996388213441866351462877240156830578600698901540526170071312682343690620953483530211169998629375704899291146000658707683992713285530487789172725181501086850017078363135561275143102994213192886084657187135102962935549190610648117795142523334390708182795427627940837484749670802503374444895340266809231297138627447994022858217909614696522940094164588061336289303954955328602662507229210919798068242286064237658011319015131543698445879733536385121559441975367046568185335663600677332409851288804174683121307049838485866618745641389730294255546687032559873506390016647785705076376014793199902267751906397788582602310287478265191964996559094749221783094310985839385966738388026193131458343912335947310217822838109633611069410610251716834823993914888038777189351704842723923019775273497284221477169244491125006372528677888732925193993538756844979548031863588412007423812094054974457399131420899855680516049887598690044194221355230178518826612816059595442)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [67130557591647166846538534064950390830,1383012556373048681461988038282257290440751,138255939232536870584416698647663915057,19554471391804572695708851207876661,2535602258554666862517580345621,598938176392525530958235143352741496926491,1274166737589523797653301920972597273440541,304682365918796511355744542,1393962083753946955408824675698269420925259,11330150720267969360988363645421128286609486160,270832296386490006026203473,566269739940119659594507429348574212632918,9168649468946111891971136759837015,6277847108172461418430670138373318848007857479882732613976,20771693316163154627787607744852315,170161630516378612798447040503408406893,24989077542822864908524257444409710,849412584304326136091120927608942937551215,6277733361692101993398953504065556798438549418803377090986,2535592584787124941607737536939,10142403194282605805147282453017004,4543804501661414830697761873637815,2535592584787124932811644514744,291386101679666072031998394,1393956766030548583309242237212169130095039,6277862073949227686876552544106005862745978756631972688322,93547479481499424131793134582643849825492912714203,62071807391671184484758897522393499767289787479375628689355255,6277733361692101993398953504065556798439179922751208960510,642526221317092234733374724950148107416063]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 19593162719038006572296213939772908607646160932964592103765291641223762093175649001788685862037138575932665862112075152930615786209987681150429780376877057307139456917108476704576297167793804341878779154051595372398577964523369299889862959517102222902582831265829510497665281445090201678891623209779399058799072291883419794861644528617007015889480276882859605172972573581236840740837572414226342070383831482406372980972595578278668651352973073230854633517911657965672764403033117942508395890309540717630344338795252036717745742167165868999151360302206759598226088447907306071975408276451334044887722277680118111460817237712510399966301126422935960473007856445436089117629963513821400399195834067460642839718796167077951775618463775030649206372758659056294409006409534401084616910243127801788503452175894699569586640126263080795180744582055928051832127987316723640347256114441562892802521619353174632942238795412944030364091842169975655506465669524746193155559481529356523767807851165016586818645831435334110763539836794691634707251348638258518692556890825367389812908869304489396362170992358589974340904405033673150927339914736572046192104929627893967224237880861952144134958645525875547448084223035012527789809499812449757116603556895660331607102341514668790067008647979265912647215001083720859652435758151345897980183966792675065529468997895451282370146070010562180479888414251757361298268049696645960523833593527882372668465399372662133800094012904565342476565538032431901243521179577216918318168547058578201481360451536503863405715047660693851149802513566296281415180020958421361201091141153693444711707989573359750021870685320530213284184390340372146397270642914959615748073564855148218638332221059160279943046626029886720145470638981751416598899256189427528192699803714082447946438864082487737544078520745950920340866380378452572282923516644254610573250738302147755689381714524466796412149299407512297132297627626512203154853161674094228887581969134999085796498603636032807659322045286003098459917096259311172440365090355185280332788901299243579957797288904896974704896694628961468957170602663739087394112704467260094804247513734126654969786379191221601320627999244817988044903820968373376655555333959773758709895644413716947377312792973354189365498626515773046184740116744066880049861132880019630110225780284845712023350962889130047349917089576196746298002396878685183900554123226889130487233603993075255262706891321967788046339911303790773144101439925334811444254311368501405279064159768267709053250620635664567011499759307444087380698632694670375559336509286948669381733524657562621347605346495749405969220981096195034517403062870757388422994156442340579908811694107197598403363138506601632363556958960654470042517543254168610172690015970759662388788092021162485514158338021768479327242262734559934447659652518705230969215739657711583878570494774757318792455647184390989253416086051861068460)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [73112083572673243645525642276173033984,5263574805029619586935805599109574319678206489,309522645683349901532934704,169496124023136533399024104530200375907,51428123561039386854697835580413587801475314548422198415995560,51428270743478169534269563273040304512781498256293229142880945,15543241089980600518146906565550582035910120851443191608589389692756327078755971248836,3451292825471606187182874065784846766322140741445454212423315721433846,3070215825052295635456892809975,3451292819645989886126258699880522089478492241770968445337711712023288,1388514241758398520565484958865578064229116,224883225083919885407236861,7870416797987228882221728076182270,26566338247969645966080,20771653709336484908436209896665857,20771653708127116889442941924160260,696981372074324490308398213916762764522245,10385831804611468424867379661812489,372367600176287973696123658,436445244255142904884769547,33507709397909322960942432741176076,301056475146855184633574157,278086146560290297763214094,7577124933049779555746357074633061593149074133572071076630,22068024277871707647563658317738776,466979008825040026012442411205946573940353021818843945,30505942512520507390133830403011371,3825486048502319641143869006454911437348538119147037274944,3050424501049644292008307176258,276876482798848541182440259,20528284579370858365524937439851336,71786750255154611412483564758382326605,1393962083348110529948568390786398215353172,57002489249884055839169806646863911562299296232289,2270467642266004426048732113897487548068720,256315298033360053704995701,3070162632316232565382242415478,2466267943767645179535151739767,127330048883912433061676213550060586772217191083319465949787252562767917577114143052149633,2387031317592069924422390002563,20771653702083520881148302171059076,11419370059878419617507048166926589946745467783,170161387127459741757428512356872106889,1393966071681323238699628039599450726740877,10304464436973603352116523476759438,170161873984532899021816558618147697558,1556449671666068032390267941615083111570945992638283393654038093599102590337179479145945346973,31338038382424380980788617032352592566757361675715232171340718,170161387127454905317163005244913628087,13471261718412845546559947063283918494025331642,150907181158659958411032180832127722061846214390723,16876945707096785960011804034151364,1393966071681293516047654917806642240041934,2535602258555027240652827571152,28272950399513259724807472808971885005416668266617004931325504096215905250,1897365583239681014715291797235408584589559019552265892046928718218584236659454975]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 62688533102717493345447847200580806660513642500945397663596770990521342614761319038101537524365511716772937558966298643525408290201799811634065543982925369695302114706003930009911648811724184894513702684774023755579809101401673043092446701085783064634014877512466073415352278920331084701756668757302147847331389847822654206646600428846015030284295796767207902872344842061977923011795154702524168489330499173726436164828345956393345498349976945445963295540891292830031330373672884032247069721832622787974047500870636616992602539064710417228942191991055818620420941312868282342899754719022258740940748860900411400006015832195287997893843858629358835939374481046850966441887205694027991955458182856060845114478639582636162308928620513323861015432096496114381137820211269624971828729836674177345316326274480541152923710461704059367224454374794240020604031501843454428570988927356383873377385790164750760530062404000953703187257840396480127338159763288335596567495766343218811423742666527012846059584411212311260830317587476081274162773611678133520850655220440073526169667829358291235617899049149735756519971395465387222493391634007073004439046013705396475732560011390528743868448189231468681656042046828073867960527369505708088653031932412110934017508072559603294161988822501494116483208376281149884981545358309460130045511691169847978438490503178973102096498275368457377836675061515793307656803991976346477813567140833859784093441067501628962416308932125899448887167922639864495009597844073649272063503213370415279272197237858674707667951281717830005866641990899807598554404763558435680375670421672369926788315418092098112502022702566264965936062960179049177290388106076213922957625580232928658597164002503956579469112867614385036426359668896920812786420282892489926434833923305240691969984919503916058050866241140826326912683397218636799495505897307888518784678505144840739263549146346681564174086343907513019722011207207046619721206362557203878073440151683270156040715205241973185980872857081699920611226706651761565127295763054143428092390892516413245032042389904971270883969076867032760281891917696168661675865364287091042657370596996435136945900698965176770619840354697703509219472699685738257823330619512552987200157112069235929444133722856517984146222163924287083057985057287577687873359975344831662728489652886401560946670490351195268498266776926581847617908606695091583385065204212013018879504726099157741459748481540846103466917777027626518105190996202390701091252562155783672036539002025661905470813375425285005181201075630576311888363875902576946443425689916706812331405941681621983957528984212135467228203884736405166182081405328953495652029713745793874469341538874285999700882021371301779703955941718055805607726987027415933575933518633262995520999934789352029375085546279366858330470690676724227684115673674147524277482619398565629516570286473858494416332299168612367877419039918483088081482252724928455739147370836602067362663130369924827416148257540431737360946652841697151702927733028977048339566)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1393964077190173592419281090378414227862539,170161711576683920953522610655330186296,20771653705711036353817541805487174,11419359166854344964544528916395994377907745905,6277847119135150967884548695717859956878218233139507901658,20771653702074517770981668828361952,9318638540931597531098306001391984717091457945559113020643,25151356629110853625134670737814756,25151990540258574163035410297304330,375994377635131861220242699,1393956766030548583308651256852468040873258,66505283115151679012051288296707802688743103313199,112907959996946056709651846161622404102206954288484,83085512767594247349213178063123264898,1897362867042955631463477255421190942559010057040896306043796290624027304859153817,991005943940666614709960070879053970453935,42187652720041558293296719514208397340532051926251863680015469324740113861,6277847119135284946582970766896062747938097964794367587808,51428246223549516259867204036508052330773496940588514979755509,421300193063317637200832135467073964693698919989219599095232869887]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1377253696896213574389773670760109224111171797379184878687294633347845797736571126191728011344479532974072467518404914994273785119123178681838715556163588830803658496184235739405101469689551888958387424833145810807113351247391024431246586584360861009234322516440833952277878886570312320920450563719601188072287560987317685450379793109482419749814683331254416951693762934707768315224529743779179818441499766448197200482719268966601992902828850628201401370888550010483701881965855901996667741001939546115806364493460811631779039630895962077485941609864162456258586077713714762284657572592349137219093819861519973908924402145961106406704643209203033245118615010156100926938424493368427915280584800334378212217637894879641917843917762846432256120621546396306721429069955621449550849465766671061392350738446189673054723725002401471209516781690372317652414571069240332009675875983373792726116466547529338079196530359022928125331221454752660154623147857217535343741544025419706700120484769548814097273779543725425028191356078619922754070518712173399085886202384915715470044655032076781174725421079150721198843643601250255089113719109177554118853621848692986965623379532040369051525744440827721373861351803675525542526855326394978843469715338592818778139387426271220604140333189024801794313157192169829992052561912614892125023638811338237950645763130447669945177513397274568110763023013856711707674238426408622628813338977942472630421247915589465734583977808067289151529796143057823333584712952159142695037597324406362785116742763453530010289006829640462307887870669130471122279770064250015149423210119993807824758479170646308010911910435809972634113735349156051971238086910726215140500614150284471203375828132634540299127648144303574442414707260363275638467435944266799944409967593225872175183133074950323656167551903897296986172111002720272691824499250318099021777010810573508262926361806957576821658357916494364435849796094474080353251767912616489015017515805465344343189179089376205132675551539392040476512913964453442202927816673053801655990062131002408978805318469230034035234861222393048060414340075624052357011310653162074848164263419138933444034227609494540634983673160886397456775098801050789183114295133078952225553770984221795987586751819504681563978056185748703032868652369512860164548238590737011075578980056457829445218521621540974850357623031939985377298797140045813208619096769605009729843057127772562629491517940580461273888493610349905954192955695780511790332134946658655590489089870773018500889713450603216807730196477172984957832181403589826622708236001622291359197889349345989598752100827343229556802029010642385006206716538034433735170770146801368242498329590382712803257717359460837346390061104115313064252683226895572192918306046244218064098794409619529067239294140676047740231741900016196636411792708961164965018112431844828487609406602205341803920301)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [766338759660052608384344323207746576767204490289755718,206044457448762978854064214886568474183,680643163324260101222610276660983555012169,78433376566199279135784717488564516427,15659892204241715281107511306761805,1383056422114210692681132578857584654169678,20771653702080126247778817581921873,2535602258554702891314599310934,120972404424391801624516560484148491910,309522645737428285728437895,9991681298738799760975721434001822153983178470,6277847119134794264854388644366763977168175073941739419409,11329726011984409078528004998961416823230478102,93547479508742618304621389500774124907692383156017,93547479508742617898864255077358516107291860416310,20771653702080569330045503885162426,3451292827079255369237394769671182358347508160936822228006754291955644,12657233855730717282969071173023683,39316526470153146785959630477693004274600755448383922204457359110717716426,2290135968435446182805627447283124919365173555939858641451117285076086709763717080,766338759660003621015462889806482272286509933561526245,9318638540931597531098306001391975045094551084809648912359,241009606122683812589532798556780210720222673949354786567600149463915914077062810119321250162063700251954257664526692477915903979,7578422791844750652933447699527962628192565543604891832262692122430831248214931479490674573675891654447118335]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1240570900057131564857598904395061336880497088984493052104563075083470640355725763440563534917934526235378418175645802086482143118930831934464574480223922899031469710043849609356772462689488098473488295490720651063028431885270292075900205533268835123064915905268458640034859033889459770094120419929462288652180406553413232379646811291888064718755297427614976076848231216895019552056719079309649748716581893830730313332394945644740784426280392789588070745720535140064307607518197781589766110950426427073890948281351006275149157036275951539132110445043311604872309469944955336851892461409849266594033271312634155646679572564713183267607459424981821130884398820975116658393913313550860953864563683133095344609587626068368183591240755032166550575763332909018048473265087813462590261035412092604909480595589015328568069123090918445745034242856214198164157527037298131848381103763095400352561950389962876611018156551778544046605363329391074173140982573498171682646336577173577609613445837383889110752529636709762988958887647420685856516767658486074008149748780923791940991689605036037740882083009565926483991931622804708133040951974447174775008350335445530527453836653614979948638159913191229286413047588670321237677880881905248220827203258991511961677487243703966703061361585545254874131714985682953293946191941456790936043425637826645854176208340621594500963579723289273133142746177345396439816012636522224297835157446309151302153360363727359303083129306669691972814927007682773324861853077623685275432693613955256646093270430787257183934947739660332593407868516016573001296235708501630635721298783703939160508892475725462732846747650306796056447669518588826342062280223218591544302250508793985267007010191669788829287885788500951005228212774339859718361835184503939720670129999917084050273914274434850730795054937393440519604831792301876479223715965623870100638368867333521438004105181591625498781300914577456432148274386996364082315851093720128675138782266093152763586323172056823682194880059868462256812590369466052560794104384525708439964920245358324651396044542044479329743650880340463527124673530429873533952243455899345368023878643588608114879721030280848838166472341349277295077341496184958592363770521641615156654745653946331890864625230761660942209161562878291693527261994877193410690875906388206680976586116410940942031554119033824016934434767041048082930147708898515305209295080024925140707025174848593952933270586222166859235379689685040638685805588348027203890238844091984927531074789275217384594790239019668594377204341321009435746004978881132966738380582278434529378050955012778307992523980754758461225019708707721175042485092208705984528798215140927449346993392662495895319696295804012801189594116112305149995738581238401391382514404994371910070160745901630071714486228807136764312179086639060848399298241405200038651981175237275217614805)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [11419370061872261640904652997054394300785113444,766338759659987274169895503022761608842577590793156999,37340732067856633444744,20771653705711035777295216045603210,373571656650012669279615401,766340221518588974749684257403797409312100462980118955,6277847119133723698411777410903062635442159111893179840940,83085512698250257613679501540418435502,9991746650239541598851988514907505497408846255,11240566597967400921127820357932094011724315056,304674986644530335118047665,1660163671785853407058860997525294515865237213129799382470668290951732929254799823,3451282952443796369328480143495711257491927329321319281467100056402417,4561251547472074455734328700689800212360792103881314449912,9412107707623058524791078126926330,210376410432491508506507771,5670102021467677216023130031438659155685941529056437120565326616105310881623471113396899996625345402989591039]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 38791271027364180992291057014069694807785508033541758372471619053838792332611510000090212071335787851465157345268768269452381536082754596981545789520651755437155597071448351451864737105437128194453829388297116218936189509975826857612513273827601755570244344444356758472219145539902190017075239420188651818552666236765438169515760454751208329528380007198621584499570458423640711698249997490321186154754196726839234169936177188506064852348731988138293958042493113775091383422065684046763330533615484407570271775692858641563600390113652777270334102461261423087757916644618186072378894657006819642298662814954407087401401716203304441406626263732091665771251956785356290675674310361774129623609176430347538699192677678816763615116599699245615799283389416454380311303139989818834660680528823853578081536492951760937694763162944708264501349715488516269830463330224143770744807581040380688345327245115831470760968693803068743806991777528604170763835655925814972874847795473414446485937316406250878176178065827940060434170466665474820959745786410951922999094151881286746309757558131536899426600439920900257142105958131926880621894761359580606441534210461984230657629622140609612350058854785835793311925417727332062852297741132005726805846497280579010304644655030597411374295059714329758058504527908104919323289628706045324890923522521336604936627751258650911971715805143117808649869391826606612286027318834907496701071667660611061774752764302573991326981117629058898418630144309599298587225911704190739212111282484611400249121577575788935551775850382744291265200515009117966665269729742589696180090079119486632332208219137840044398696552147052891086142894939640122298971292582237701462795018642834341589899542027489009131265669674617573677265451632456841991111206305483365494872965817408197226314183446168248343996958282600752284253336263545021125541093525714292630221745297728870267375928294063534829207543913134085857599539636587267588215256702953805067787779283951186020990431840144562804089771360687015886994628551110213839564222822909344139300247609120235855691901479490231676258311921433322684971853332744968172310345769350305119648481801966242531691569460445367027495285369064073174444654366352374254540255512496952384024224838343330161562396788380585406405579808592632303249781216670392287464355228722556746703628554372349240488327806028610449314836236709640344897038304914876837015188391278105744023344147597523824175049470717928207299794963314039785865778922196008708449254559436798390810792443036141410101843477352183847267362847969432634012462475010596567242088644037092151626324245956231861955150522027358269521872959315576649331070423059703390377669893116290269711246038085374255937427366920331227778928817028663787132178146940799895531024706730659650399460953731990513447021459000440181034077298473287561655568673481599901826128252023082449015724312)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [127329866699374809875417613880319289601471108384525974368880237073837735689249902329477658,3451282952443796369328480143495706604382625853452368327046596221876771,92815345858720038026270169189550919711313516968790,10142353740759858429859604718566244,766338759660117942598793143392731544691831389786356625,1383075040069004451516948769074765649361818,1911607935088099871360205863835,421300393930573157882469675093920977970693940930332685301439151068,28272990839433260058352523914708991080783445098558580187396887336056667130,11419370059213481101064557399894541693419928572,682496424681514942368108633417513036314625781346745343]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 444282697305880068626404749228855642483286971263878413911963640498371653108093760432857054186000521251781748311421636000130843372064334151470205611493083671146347290324529658553608961325810784647791525393255863043616346233068631255969345697194210154161071788740322799545340463651201379501400348987150836808228027857641951667515527945324436653486033878098368389395893317073707245581483037361345483178869669723317753707677326178045008888507905190338004053112975080552319681004278071811261635567186468862905061638426249866870023886301117718409495895218954836894650317548262310868770726821200619901378039436346235232878068480890958733966607999815060660943933086346673847781468392812353058678479457028630430115899883289955178456752087644876558409377340223744217078987867295293702647379007450629820876329147434608588127658999369942119817373375664608898150341886618633741831801492337402581944444770884733054318158126216456934167704532331220283058211523179338105101116029248942250901790281843452563206064597465110298487125952465444802689771442033853129435758866591230924067524656016447171103203644619818294830469062506624247626008350491504114739091444019415251576207674117457409821070409848285793199729237663964986409466422762161277218442750761151011293321380806114882135034506855680033358097392343608121487281968494314311857177055596139809874272292217833586225399862506294644650109797456081528326103853663589314052566978839793995183762440116797190658492683911376370423561450708841054886289807537285458400636516836610659207140515020133666914210520716072770708638440614208297703314783386542179615325163472476782056144400190078856378219166723587536974333381828285572305594148649191187389185937639440678154633524658853047713612867260800930446684420662984828164706171624639645709453694002747752738450416153948713265013085011442639980926039231763603649594552094358959460097909593381697515106280401905646508160619891741120608651147547118594188541135744170064908494905206867431622445783512185854389520212858618116214625873350390719669505397977305985061650875675522334663220164938359372292172942116104984726761691797044329197780659299069526002070636111063622185390785738442403399036493000089895158182284037138725480231103981357411497529278441763042586386999541890394929017478907053599067864800955394215056200998292485422595457783414375442189533922763302118695933670899185585149126170242051828836132648475382671124628422525876252966999390823009138040873079535769376639160062605094282280546080285678296851404172467321737943213630171048511259103108930717686353988041972886193988041797006749778508833067059731290061770695795030808027316004190923095895382884039840302133854680593053056302425639414262307811104796498142620523369837710541355922063470916108197052555220214327393748873701881384174599525520467650807899964)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [148886355555913023918537287116444810360,2416744297419774144188091252073,51428123617914089205266063874640861698187571775207706735820192,170161711735163219262189078864110435745,3070196483124643542324197965218,421287938689357830559877219381131800185543227539743110201705643480,487120775717405279228671644301103592183934281246867543400303607260,3050435390384896673355184520669,156867727846851209758253973406592417248,170161387176978552846058154223209430497,1257898203758920446863727705572,93547211611204230880196992043980355478843238006245,6958529483315576093670397712233246429471882726,849429868568795909871874666670805186559463,272039156062677578816568808,20771713137711483451037746409127401,281713662087026933195390442,20771544757314843635095898770259435,20771544757311301860233746536349164,20771524945434970015690831451536877,20771544757314844211556651073682926,214002894220727439735012847,286549216494302620199828976,233348806585724273339284977,20771693327044077426109460499021298,233348806928094620296297971,308311357329262189065682420,308311358410126099634601461,308311358338068505596673526,281713809678897149322870263,305893211514905270875471352,288967953919617763564731897,281713514026588811704548858,252695161474493078389538299,252695752580975559277690364,272039155990619984778640893,766338758946254534800476943325026841582442654160797182,272039155179947862596140543]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 509165710486532775382794158279792589139533622872972372638745963358060030749507246068584052807220518024989818975311230798316583543213292067627740354166505864228878004531078544909275353716844300210125427696175140889015504691436591486440195484858733145785831946357283378878184682863793241664785157137939431904722971172407922278387207144305993623576752205233912829066168239311972984573913110946909088417590362013261174376960270986009634287034741530560390472831718232381584345450985907808744298380301545251413161402777026720752636437753107857777482038505791699941166355978642225502486372191585477566332523003872955895522962530399072468434599292970045893339709998382453068829755078772223950483182908161024533254065096889430704623483978517427366623531145946611358690800190298611486558829659461499810410843376768467201621537767546570520208372560367052732883310969546468181989624402668549374855174916507879179515555403053095971757497913294729466653064932909060937456074349110086209983429736607674028980943011028908228086974119488090455453408426191051459303197226496362236178100102397404353333838820934157233661896191718923494877358962981028922068332277525586999463106409484427187694937878867082564535230888790204020935603694746452735758585648108621318739210698370311985509959389861645693043794461209025131029915268654828037294454683225098633002864317924021935872507949493430229620457877783526941662446306686521806795959456322717690577354053638555792687124899323836133567111825796109574220334398774625437682673588398649011729362571504061051914564377115865770460670001737297255205853260631569858851585484318219153777378207169364772492703149621565773037798921773189670956554028688318266453233817027494253711810978027075616155211724448718216119262880542938502959994301393762707807456132685388684155360074631601894779341611505363096303006565713396026915669707723866980903095551112852600530672125993101083099897722726282401714482777972983859974978590269121058581992942238945338159844849791899123266326834659572140036884400709765198953730593030805969101341513293652121296892093127705599820471686611518465320360923944307691006536660606409792013356528455935382670956297992270925885749211691488092623687267578395018494296735581084161820019971267640155848720929096147108195163347295025200147420770509240599569934392104807265880402081480903587744748136909156057492115862317211501391559229218073648576173997883979530584230350905052888579797480876150516530628790595504560873940897336639435431757577961490367590493222870331157964153381944774368253918737617854962695561105044090162646124408256549622191564818102363475984577421609678056973524905488846161459455369502286406459394500654479327097402952886654057655175429808373526543345137222616176863846231315919932914551727143233766430810536766086066699585080563000136038406709634832054876962135552589232126446876264402856674877676273720088505191141386865453119162249199491929529581053442392668311776657207360358732432015815431798859325726807619249407443687051229)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [288967659384202133534293504,288964117032879228996959746,170161873845864266643363562766077935107,20284766925617834895362375478558212,18256080211320988650048310314155525,20771544714997274860243238981090822,170160494612280106091002247204622450183,1393951448226040374993041582220899381034504,1372183344897987187461243658847260360195593,170156843362574576352910727423158271500,20771713103853590409509977912655373,170159439808130005081723677524945157646,170159439798244618064384983616952614415,286547593180824133759286801,305893211316746887271169554,158193791400499454787893578878853987860,18986494609135293014541375533628949,28272990844371180561345389450634674229723464993169356545108039251318947350,20771693296818570590372709723422231,766340221563206821964687578399088985246763685510004248,1393953442635971234255861551912069492522521,286549217611292103064567323,92085665546628772278201552155923918996530388680220,1393964076459937511161893729822750735744541,11419359166853046860616916118807756797090086430,1393953442635971229414550445240746580524575,421300394028509199579071886684337548073644564333470124651393728066,20771693327044077426245811752025672,281713514260775992327814876,11419310162205418783192075104386842215089848102,93547390327539895746149009457155170391815338475400,766340949771441055724951064355169418589091801292750770,285340734711847585269071795,170161874024097409154967956622184169396,51428270752451423364621873532198376190283736867105572098293735,51428270755444578717875562708679522727686684491360921946308607]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 3575412287009108528275275886265040671727023313755329714789325640555686829185646258197800390648757051582522463206897909956352972601573680745531047607460278505976703229685511527714015198325653531566768739080967970664869998898500294644644762746777144018142200217799389098463397592478653675854962363473842191481187145165984771430891383240709121976461965376517924843267733357347672534149254092388706258719993735336915448315090139500410241742315337607354173268257263657891137871587120569119786506363377621617117886013162919644341811540121966657378700180480364948859983457561049049644052125171577686573660132883509404857721193120543797520331119784976300231195454231253911796652150829913518118159159532143545673774810433471335291500613128206679061462955044924728526267989551892598450469045484069300533698956188170881398941457354439544090148175366240713207023635334273146780443536162163182186148611216398756788080267877341494021399920741372214280825869387104497808163180641704939653357541635982421608946247561412430886841738225108754544558523029185344959834157732612830944073496062798024507216657596984329960721154342293135047356234646929560489852850444642073222836854601624107961021712194261048043945391713838283837159859500180587438942139532938443145010017022762530714809775830059494581853850302208712018010284655424352761950856975784109784618138678144506839291728725508633622560207654817063703528953318898693011561773579019221142873021054555286257601218655762077457959290524135405214022565702399376196127494958606610724677999529452066824828741950354350501032899274138568765481196083132175228321334539503032241397296603199495480643896489485802371704751817522186059054613714545246823223178555687055215936645300501050122898726395583334436751287874917758310371854794162445212742676260813009290388871885399735067459778957808825940451549040933737135345709548716596360791183998761963358499425823709267222226104041515231872012821745778149978428085320409483105364184751156050419448566117641113935538347361166802358309666280356924580450823143389446945835203356432161146300964681500259334256851888754050860990235963648145000542890630102924541060083730150501710974229470677434984274956286303250622180671930495344654930944054823910960382794383856056618497428850176024139589286638789705299429554163623819559405034853196917703651597394748504951282175995483581102110355346931286246819329945053471653903769238277961051250799816363075546491308788767502729290397776821269276339463221668517419203747635741587956831094807803609741394847692787468983248588591853311050124211158039615496136436606485352911572398827052547710407197809508064100532444373621618196623325173957452851166928743148030217650902709852256183318638959060404026333676059828515393417003962828142081808807798492500010601763707837169554457066169998866335981401185111065847636186873247839386498353020230664823469579806756163066310052558545036080049712093144029342223169410406581005364266991014937051555096179298883062897395920142910)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [24340129601038615233457583826255899,93547479220146613247674690473043141750484756218039,170161387176995477659796679057640833212,6277847121327403423880903073023387205953165180180181696703,18422125197013582177206058525826018613738782915,3109858921414632362676747092164,1176419673409920244403935705712930753091718576467427526,75109819798906501370605069948630646983,20771653705709264727734553343312078,206045106664254554094147956291230548175,170159439808148138378668025816145608912,479955947968271336918368465,2535602256783455110694836256979,372367600248352166950617300,7700179546163167380032948115639183800750878072382098915544,6958447799591748467369435600378226635722080473,57004139701066614993631135515551866374033224122586,11419353709704913482348054534522872861756899551,103688871290072245854349420598340501730,134470639748727643384763040869011261614524109373688,14006555826428095419675884380261888324557979897,20771653708127116943552108150276347,1393952113407975449334380477521856041992446,10437973914335731868351035285551552445262217473,19797899952563491854161858983248130,233350577473181737735307523,279811661831567946107078723662437826820,30993978218240397690968363106189575,270822703088504846771077385,93544713905962594739469293466448454670964568768793,5338716186466528596058803296767125383470577078813308761062650981990683,1393950783936590749180295699210581916401948,63279463172181176029005866549034820722978106546525707486675242,19125370347565870628181343851717489494109113092037575514421695281618480259782033162547,7552904365604470285509278131381875320207985111298900541759,4179213021347038526003947215723778041480819335560591892909722518274383,34236113070874939605024335591209189691216908829916791957393889644998082898,3451190793743219347946514315143493587662201154871029143861938103402876,3451190793743219347946514315143487605567787766061181152142911519736315,2357054248667404767348506661407754998073111921777087635664211423417267171954017568524267300702335798680316620898130418552913585652223]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 156449122346581043032594138359264511975933169152575023480979651449465108421411721745514715822351388267339591416387092828823786444868346674087190761059741738577772060776455273248094424023314600651388069648296390241384244924081086236702780717853120585389141736683878870670932055663100364715991030861920103503989975813527651913475341255954530318943223191601790024807760635842641611366753270003559138412908372756519611748351105331872162026813984278033341831290042464256868122611779759121528139877886447450052421850800678501616020748062754637376632776898976789589165665724349014864890431760680635803455653649476251367813288607345654183831206856256708978964837061767853502830021662692287565812877909775460019032381048192837305051286463195529311308530476747335954058694148738283343568560825902916768220610874888768481520624976347249474610083401307022544457561908982878796461184736735062491910658463612881721715306437929654083456959061583391458684753828293033503702769173351784270536742977767894046893692614778737890044718822493800378739097613246786077405466657362139571163648263722691639153028604632410977614427334563609114770880764201499918532280393054485452323144470624313807195767543481626493404408122505755787554124679706669352584547120299134800397375750632010185015268779254394734147021936865369208380282557029927667574241780785572115876057226545321108637989475750313585606751121157655852857617425054986290356727810164304097455706652795325124023542144275221017183682660770153219295219879947525000193340117509115336984693990392250158057484394395158454797848436811473169779383396902357934337500205463385538361400129449455657849973647721948813787481044675171964202257155180113650143100071383878816091113393186127966185962101348440733473799853869536540476122450842813880960673923277684960696912597252569529019836362332542008022653025752185608054617716841160992088813307934692771223790006793325439334922936946938834774177226848175107769998947986636691138056938755350734786978809931368546896552821395439004537567806917473973662358995726545684943980374407426223523744861171014906732053487888140981770880917903098872349373777493398270380701694646838603462430036707956551455712872602575513678095330179324816541667538064801125421941527607898880228068467630184737358164794580250708764915057860984747936534761825768632885347045112314556457946746171457954649066372000757268024316851301025461479175811317448407680327913076861621193138829971807863512797780239014463680610013652801634947901160960598225751574187146549663626337912640613759556156916424078190225887530281843235962941414160753583507330488995446314416692080579567657589763313509563689296405733706255489437643121303928292864838668326243662833775314958200004784538712268144785149128218920810988020693398671437750408250898634503196280170970731347241445236784812186823891816206968407027396253019587284961669638676173499453686161065145176603866884481913003481738227697469223068030655642009501)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [20771544757306579133366147799204579,170159764376221824788152854782686413540,1393964742453347254778573922097738860610284,898054769051056743229172295232649317137962992457892593,231612009349214270802717338082187964141601643381406698172786222444572020982555,93544713905959271507161133225224177463591047152415,6277772283674250161570828415768045643104834117375145952032,93544713905959271507101697594457756403769675760417,6277772283674383966042019599506894857414470007544181834530,51427755732176929784200042241295007592946439746512962001453859,231612120114239081358397247468297932364516412778341041873032083158654860018468,927971704222549603980662528292505710897045940439139109,51427510458054199411788416644097417073182578711489384247345958,11419032459223543885144250192996422021347689255,76737569457486552645614753514199535431712523345742607147746089,766329623133751741227334985794073888234417790831608618,3050435381234500951667375227691,5567650274705296475429298492688892990924101822745230726186537738421040,694402900522033201795618461870192642479789763480684792337056178562798330083993674122915143757837458031412,305890849016480795949155125,6277847120231277195882725884370623581415952915438232290102,2535602256783292981108250919735,170159439808130009951664112984266785592,3723869935609855027025559208761,1198462575353682624078058570554,1238070616851765265771812504379,103689926074493889512299819955655590716,2971207226689284079517284025149,2270467642266024266940169181017627907998526,33832327020623618813939668965540671,51426750328290750800766262131485815452336819750007451761394496,34156697000923821546274258259592001,85080734143377150074437397927974028098,57004228925830801810977164915758537656037056332611,37044431135611504444229,37045295826739959579462,37045007596363807867720,37340731962295464117065,36750364094342720537418,36454639728411064288075,233350873179603661637960524,233350872963430879524176717,230932431028391262469112654,269622780343118206084203344,288967363281467862481257297,288967363623807408617177938,288967953919617767322829651,272041222350215417177195348,272041222278157823139267413,288959099140122840602133334,2535588957566367638443403395928,20771663611646397740424266959962969,20771663611648758923665701782569819,6277769288691841340918900732527585906319416010264244274012,849427874402045954452083543682091089544030,274511057093931018575781399849956983648,766318296317618352186177106595862552858891885348799336,766318296317618352186177106673234395646080502394143593,766318296317618352186177106624876182233819429206737770,766318296317618352186177106586190260642044746041901931,766318296317618352186177106595862552894933876507296620,766318296317618352186177106586190260642044745504899949,766318296317618352186177106629712475808088304611345262,766318296317618352186177106673234395718138096432071535,766318296317618352186177106673239413881044491771462512,766318296317618352186177106636965145065870167301210993,766318296317618352186177106634547293426629913567019890,766318296317618352186177106591025963920503263277466484,766318296317618352186177106583770637971269224036549493,766318296317618352186177106583770637881195031391880054,628634167647028998853998993999039622246447354924812474101395243896,62275126894519307106792140241077858557946909723847123194921850,205417568468775630419517599383565369985908285428489870414597370397873246110308221819175803,51426750328290750800766262131729283610245836568130686928438140,18821798690380755707904149494604143447491099590410889146104850217047657506420057228157,51426750328290750800766262131160771956486425737041552530621310,82964454214353806904394902179969970538688663715174860427215743,76737569292850219586669799072148381476728221396374011937440640,510157839519902163818841212854909573917787049858894267024392635265,516739857749186987987461089585139543874902292804623852473806340994,421287938689357830559877219368501132012978644669463244290226537347,421287938689357830559877219373156026562606599682165102115352888196,679644808923986386160803038658314161169713145865474258005765243781,421287938689357830559877219373155458239189844235505454828164629382,28272154982344452898377844172280418855121582974813393735443051885684999047,62275126894519307106792140241077214824290482791654088541782920,28272154982344452898377844172235806473028052131970887784547272497342333833,156178317734919354682432963685540692021414990338831613230177864199206135698151412517979018,3855693661341230848467943034663169707396506803390029033322258667193227,62275126894519307106792140241077214824290482791654088541684620,28272154982344452898377844171388263807313889170263582056244997205745615757,51426750328290750800766262131485894624884023729398859323818894,3451190793743219347946514181088526052328784724441142558165851911799695,25074467702492012897845016879506208651608062648993403875765071521664241816651577574288,28272154982344452898377844172280407947474702204880155344332758231469048721,231605493615365758143511299458224663276701079383977005567078219276236867879826,510157839519902163818841212854907058928706757994610843957511209875,3451190793743219347946514180968765933384260889449698254980518163301268,510157839519902163818841212854904787239408817900641389687799071637,3451190793743219347946514181170237025005251424279882420990627822846870,421287938689357830559877219383126777954512891776222536951676060567,516739857749186987987461089585136785467196196177446215442330698648,284086484167479069540011399022841006304209662991430494582494528318538228056985,7601944200991126355809587918668914574371793908586951525274,3451190793743219347946514181104891507494038060168198558519963153122203,460792702800265982554192137378184028671284008517628094709718631324,510157839519902163818841212854909817336412854621788480988986852253,2327604142959589130410826548126,20771663593512509833649305561220002,1393948789769840799804838129989499684275112,20771277303020580756188138555982764,86780932069468908808807062149280647701386741245075216275391411,286549217611292084810957750,1043074330968728147096432922208353228844725663105216699946829886352909952448621845888902251487,170161387018521018301377897699820323809,20771623972177255674490488489919458,1393951448225980952662230064313492361331692,93547345589917940939050880730969582494055305987053,20771693296818865359975524135224304,170161468148154593514837845079403414515,170159439610042676048197458204157690872,20771623968546198516978304821380089,2367220649152775009873326654458,20771386245370815328496217203033083,20771663593507787809505982051927036,631635856185367139739608831080036301161469,51428148068995054322094031658811037535134472496672550679364607]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 21330821705379441119889173751061193301148216713012181323230046485387304751225333810347796871481367384836777272481853286328873481163802820470259668862196659506803910563945460158079483110648564874612380155451269593113303422375578337858293567703420237591040517630272756461495720551226809523589275246103760911305464375301626061781599270367350782978100364684527404604425230650916810058521007265053671783224346107888522806183099491308666387012940734251496422101235197236215248652035564527212815147057816455199705140684012793366654880532703854179056040220724984537092089930767480003587108219376900341588578884522406291538671778533808697390649379933636169649051493393062468851031308054193832009424566309176740670891970241855878383305532788318504698481549049602969711615130728819123853865371442569204416715248723704923858760115424524216305095430078888741635855940445772365917107392832914510046544863082387184515356939502287372460672420026661482887813915816603407175754429920166990982611995627373422756985316649348181492758819626500955167424316520811897806413043935967040814766485222340126467970943520743494229070493460315083493976498468700615482981911388123631298099596003937615799049845248269646091735959249229550018659355641131745029498079619304719751180098295887508427752584452655372655047421771507087753281058547192314030816830913693965813325584212280058720189022818842690902052905049051723936287449668055221560711988649550503796883118693617358630727520474433181695393845922948559992902539261264126709980947434401916302083329115981132005600183084266335257147012457156960967332593523521173248356450187396664831879786043440553376930175336689435181196852899601203199020563846787971026155162926916959207441328099127473530220476042228113517312043535641918733456775169569726696357121955824062367658807441352725348927396561333737143191684278190225935017226509786048912574386756670813958134607742100000283496336540138574398961114958926592107931428787381540138726578124968140528768448463558409997545067326384745367848615911169119162561463355907452032883806098802424020623389926378503775656019566163350358605621055128855588779346572820250133797863298477464265873153370452562839186709142275302725914298532416026726431946427686538919181195372200940515799034987145681862355497538793127324209058523746055927634335217886149826282403053937031020839079766316466142156531149448649262018301328746553939448457130300173563704676765180930198774439201303525121406427573361375911880212377820328004874048202332675857580235517804156102480534348651596226574828608771408074785446686647652852063733286687853568482863934383170228941836920878232639659397153336529847086587162362446113707616716488397812068580036951111778670074023713157369922993971917452811377248020823905590333978549737387560891025682699175209031990468651373809571899598269676800649618051507731971648951121387534820803146461176691198811581367379978661857265170122545673327113388411662881691949718303450581576642095502534606870461303085343297292705958453121063352708772695685662828817138929110482414863851494971637251698686798386756932835299815541926450762267824806477895749090025032012215563367936375795686990098900082546140282830231826410862951017324777586541308032596467175767021306943560460154254007546330477563662954174066946936526675840936827482743806557491163231407775385654094054610101537297478713075165966338393690721037721312)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [6277859094679567257303060456711379234101803711407540028416,170161711487513546447278683051174806539,3451289536471482859167027482138123806164498219768866387878743005611028,15659753535615978520812257226409006,3451289531047772720649089051523201594830883931415437528888791280796726,6277772279288630081647105208440684105604094578909575529527,170159764376227863809080375579968947271,2085354034661033742816093394574746000966728,3451190793743219347946514181104889513976602554161883754465917597009122,51428197120818406507734743054835676936364714195801396277560580,766318296317618352186177106672032848488048967835075903,20771455560338803064189374109205835,280462238748413155343844702899103883627350340726741382109073902846023480264107,51427608594640228354354106625878906633706564270670025101034950,766329988509161073953064536715292841500792427830461901,15542781572686448973509792277805257656294415216828173698179813495971820459468614682088,96247576624986100319776158451181003182029926345751266051146506846309121519985152452031585519997273588,231608916935485178531381199229864483700335267665100219488023079222821574821369,1241498963154947534076088156455413757560315,233350577473181737735308796,3451248393433349279949778962710549564261855586061656657868554329015806,28272626787994552481809286499020341188908427045702405943922253236819346943]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 47204838696366546719312822560783720621331256435342436535016796296756722553453700900263221304240836543557838794775715275673388578698935626297935022343826714439551419246695665788366066972148698127797340264038810609439498800748735335373730448296633816493372961836232801018528084447619821743846145054489416085597640223568395428610035848650131350588642265279824648698022361408858479979358166644034352682461631052285590757432879718213345659847107097231788721330706458705418428799280547759416173865212278307200708989905872956276532346588345742844571232616228342081123985525937462829414348566107066811106396757758847999845864334316934858619936704880430879144511197084332692924255800273882541841932408581866087481593532367767559790324800182104569271131254208132617404557941048501494425578813850388608640087714961472211443003709385357063154169249412630135729065434424129970883439254417192612169770546587595796781977021846143607826060412527757545172680178645106394787858117544808115195609025924655319365894503132483443021724889614637500736450424703767406141808191791609340399000482063623662861091311641140117971757321501196774247594607297676454552320383766895411186549182757953809545383290306880456237246836613819705444391621730637231748129030551851442696985358071933558568614127177305133284944378054800512706012961266486000867194107360764186194907995023985121217301436681552192102905968093909843690208683566967208556182846431961558292597969294232004846572732652904381259536973176291665644640238292612082317331609472642675265869618236301639678537652422426151820162667186282440176597641934972450539649699500319885011822953807884230004780267930737255960578437688317975797513677930414185405909014425762545922725000295858090887027600802846785486365314764059120260015736957210588218034435788143943699750011079934748678689512724400403948958119766611651154933268951797813436302355747991999241470072816901254171314552761488784810087516259602091562516696364804385588374823377592038272393983877220655552923490252137760727823983026399293821425691117817453750929111727608970037477388171796867457110456985446976672577689060966651548602820298864355848239443592130124314433008678161762436507764641108412684457217422803817964955369714751611663879838748743102844957842179688507075391379042603145089099465087164940712678030339598511308607126578469964472297504283142662920340277158059777887150582209000439364834015131025715758851640544742111823510919106735699405310079167695415865546412039731093599714316256199336934377258227459705956562592641888803470053824348166668644693321204421236754403340575293870131147258156211612716733139345472078185201131974722623487533509280451130877773035961526137984293926040754212430531738649668627722648780076336156141442596903844518041561158722456317329035957666309146882569913802080656088506152615792318765621805267809345359796777543773392090)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [170160494582530854060554187380888586131,11419032459223543885144250194311499503771731861,6277679483433929541109162857807756151315155938967754262424,421287938689357830559877219373154160164975210233306293037070862281,10304702155311659444218867272009674,421287938689357830559877219373155458249096991474821293504558155723,6277679483433929541109162857807775493537973962675843909614,6277679483433929541109162857847370231981992297405820585971,766329988509161073953064536715296826123613138659985407]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1502506917246412688145951517963039985364849193042603198773151093009825962120552978911442462146223185658748531649262449949653214392478573172203163364282741522391990958506879763101491707942144118960295920607805403597405333389672725087866378815727452614643211213695810707741096094857998225528422513435747432297124989215711245334705920424938212475877926754283176238128106708557527591413914210496449749070073285658501752254192546277845241941374156071502578103726492685558510041373633675178301423720034636571989213570980989408741167599027330859804709895600302346526931637270118040999771672564754998611394153371352971927682241553643471606019273993413530967190177849915354006068684604746173793184405260619151791066665982572978581403140906559589640182218617128896432067994950784507059776263787220000879029816667532502582660304427104797361751360358910622747212227238000211525082340854123326262563262764545982067296241378924995678940311648029024743798805279009022114560912258130913779988401887763204040602077305872845438895624076562328007882010295757376425341965962009306474677292028068857728741012662146279075605154143898724762507100694814270055429387595437234154962956884149406874972543983387242151988299262122193054210512433690033037433772611757856480617015707045619234055152888355981899827666094959733509260895227960073074456581335627538874830431327279206737401768874629595263874366421856801079842998650494781298587563729215117804489694152950459284155729623100265378639177120394156927130908733753266745628676168285422745889763831710478764748290037765793957712593230821321002674374141844969057892722663691229402782342097045783689745005336034695935433380628582827166178093853214128465547229633691755081555529935024493136037102451054499622099282949199164420305961008344078748223664714788992986666921638641617970708110277238279874717031333318227573183840913494708170353361936191258970611392269607194403873710418278253973072391597282424263254655198223036420635221689001612788783387214653460803371897244894698372802749046602185465558880882743780745447551418825589096539482549010083703396954286349781198230885692518395320900422424334170704068713441351368430955750551008069281316184343709801636803211868366851410905830411899914782046415409304090206109130553623640932399849097521288481869287228062700048180248915498451643301881290879103174624073838984857804465540877767753517812745701723452118541167504736124668858988074884061783537142152331866366739707309175649839657174746908372685638769529466661168151029177086965915810127247597122787373774190688502063929099580217800033449457467098045264426565815435918496176666198174238102053738037988244139807656254078572204420773813331309972204835546900014018851238891708691244745193090886242524082480074577750944343793331545406539263405837071469107162324182873107565059739896118868726117144563316687805)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [1393924860745061509417022728637258547480788]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 213 s28 18432 (Replay.Compact.unpack 213 18432 405911439413381089275412766746697670031454907744995239641983357259662629200686159075718478584637173787612223579596590875755585213966392890129311795577150770326016287652149929560531818973943272694005462397845539933249823416454520598179902798671045667208126044614200800775718902052581833247563452990460905500485935396084258738032499629119180366761676101840561654312560985654715734513651817230534274124450081191233805690263369128770422468033674030402700155588742135072173725916215288544476575368268906871954305600610397871048091782913270422998513162392428386614863455618049843985088690476888381993834366542527032216390390052696249166689851036948587492456365752448035129287689877794996223984300321966755633023997938342388761802502667445152264214482269186138905357185068879538081804203871753780548493529049258145667190847228104094577245902515822691419606531838156433279294453428539307917674549717411069713317582723379497197469261435341744419405534558336510904934555149208712988580716643176711354846135884996828301757391869606319558978779081684960305145867555222742511629063887436382180862110233304474361974774666455310314134321060328676088299512147027281688638367210428214598578509824919102)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195436917489048324696929757157417623654197006412753055894208512 := by
  have h := step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))) 18644
  rw [show get s29 18644 = 115792089237316195436917489048324696929757157417623654197006412753055894208512 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have bit8 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195436917489048324696929757157417623654197006412753055894208512 : Nat).testBit i → i=28 ∨ i=41 ∨ i=53 ∨ i=156 ∨ i=168 ∨ i=180 ∨ i=182 ∨ i=189 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195436917489048324696929757157417623654197006412753055894208512 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195436917489048324696929757157417623654197006412753055894208512 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195436917489048324696929757157417623654197006412753055894208512 : Nat).testBit i.val → i.val=28 ∨ i.val=41 ∨ i.val=53 ∨ i.val=156 ∨ i.val=168 ∨ i.val=180 ∨ i.val=182 ∨ i.val=189 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
