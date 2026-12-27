import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 2348851203) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 9866109059))))) (.fork (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331)))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))))) (.fork (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 1122313) (leaf 13745036271621)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926082057) (.fork (leaf 79791760533807327459983364) (leaf 84122371432581)))) (.fork (.fork (leaf 110511187435657) (leaf 6198790635083801870468)) (.fork (leaf 7379454317793297612932) (.fork (leaf 7379454317793767399558) (leaf 41232558546947)))))) (.fork (.fork (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635)))) (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (.fork (leaf 24740152582149) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 81000833945388945089052676)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 7526974222789667537028) (.fork (leaf 7527046286980976582794) (leaf 7527046286980775231620)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318))) (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (.fork (leaf 7600842271574514024582) (leaf 1187857))))) (.fork (.fork (.fork (leaf 44531361898505) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 97316510998665) (leaf 97317584773257)) (.fork (leaf 6493974569610265067656) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (.fork (leaf 1204243) (leaf 12645793161219)))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 82814444134824463330082835) (.fork (leaf 83023128322179) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 116008477155459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 7748434236364146507923) (leaf 1220629)))) (.fork (.fork (leaf 46730922074131) (leaf 46730922074117)) (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980840616371454885892) (leaf 99516071190675)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117108257235091) (leaf 117110136283283)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 117110136283269) (leaf 7822122132367603810436)) (.fork (leaf 1237015) (.fork (leaf 17044108140563) (leaf 30238247673875))))) (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 47832447000599) (.fork (leaf 30238650327059) (leaf 47832447049751)))) (.fork (.fork (leaf 84023517438318590189256710) (leaf 84023517546404981246148614)) (.fork (leaf 87421443301523) (.fork (leaf 118208171548823) (leaf 118208171532435)))))) (.fork (.fork (.fork (.fork (leaf 6715326495144419672198) (leaf 7895918115861830975622)) (.fork (leaf 7896026202252887867526) (.fork (leaf 7896026205551489900678) (leaf 7896026205551422750854)))) (.fork (.fork (leaf 1253401) (leaf 13745439023113)) (.fork (leaf 18143619768329) (.fork (leaf 48929945346057) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 119307280507029)))) (.fork (.fork (leaf 101715094462601) (leaf 119307280507017)) (.fork (leaf 6789122479188201341064) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 50031738707987) (.fork (leaf 85232590831888008332066826) (leaf 85232590957988797898440714))))) (.fork (.fork (.fork (leaf 102815008776339) (leaf 120407194820755)) (.fork (leaf 120409073901723) (.fork (leaf 120409073868947) (leaf 8043492070650799079562)))) (.fork (.fork (leaf 8043618172539944263818) (leaf 8043618171440365453450)) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 52229017165851)))))) (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 52228882915351)) (.fork (leaf 86440483642843358226989070) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 88521357615247)) (.fork (leaf 105014166282395) (.fork (leaf 122606352326811) (leaf 105014166282391))))) (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122608365592731) (leaf 105014031999119)))) (.fork (.fork (leaf 122608365592727) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (.fork (leaf 18144022437905) (leaf 35736342749209)))) (.fork (.fork (leaf 53328528793625) (leaf 35736342749201)) (.fork (leaf 53330676293663) (.fork (leaf 35736342700049) (leaf 53328528744465))))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 88521357598865) (.fork (leaf 123705863954585) (leaf 123705863954577)))) (.fork (.fork (leaf 123705863905425) (leaf 7084274890716363292816)) (.fork (leaf 8265006124671624773784) (.fork (leaf 1335331) (leaf 23641983311875)))))) (.fork (.fork (.fork (.fork (leaf 23642117529603) (leaf 54428711542787)) (.fork (leaf 87650737709102135901454371) (.fork (leaf 91820295217283) (leaf 94019318472835)))) (.fork (.fork (leaf 124805644050563) (leaf 94019452690563)) (.fork (leaf 124806046703747) (.fork (leaf 8338730055520019054755) (leaf 1351717))))) (.fork (.fork (.fork (leaf 24741763391523) (leaf 55528088969251)) (.fork (leaf 29140078338083) (.fork (leaf 55528357404707) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (leaf 55528088969221)) (.fork (leaf 55528357404677) (.fork (leaf 88255274414894044026257412) (leaf 99517413499043)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125906229436579) (leaf 99517413531813)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))) (.fork (.fork (leaf 125906229436549) (leaf 8412490009117514285188)) (.fork (leaf 1368103) (.fork (leaf 25841275035683) (leaf 30239321546787))))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 56628003282983)) (.fork (leaf 56628540153895) (.fork (leaf 30239724199971) (leaf 56628540203047)))) (.fork (.fork (leaf 88859811120685952352403462) (leaf 127005338427555)) (.fork (leaf 6715398561535624495238) (.fork (leaf 8486322021408760414342) (leaf 8486322024707362447494)))))) (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 22542605918217)) (.fork (leaf 57727112241189) (.fork (leaf 57727112241161) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))))) (.fork (.fork (.fork (leaf 101716705222823) (leaf 1400875)) (.fork (leaf 25841543503907) (.fork (leaf 32438747504683) (leaf 58827026571307)))) (.fork (.fork (leaf 32438613270563) (leaf 58827831877675)) (.fork (leaf 32438747488291) (.fork (leaf 58827831894059) (leaf 90068884478223274941366282)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 96218878664867)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 102815948431523)))) (.fork (.fork (leaf 129205167038635) (leaf 102816082649251)) (.fork (leaf 129204361715875) (.fork (leaf 129205167055019) (leaf 6862972516324592599178))))) (.fork (.fork (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (.fork (leaf 1417261) (leaf 24741897609229)))) (.fork (.fork (leaf 59926403964965) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 130304007577771)))))) (.fork (.fork (.fork (.fork (leaf 103915460059301) (leaf 130303739125925)) (.fork (leaf 130303739125901) (.fork (leaf 130304007577765) (leaf 130304812916909)))) (.fork (.fork (leaf 130304812884133) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540))))) (.fork (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (.fork (leaf 26941189349415) (leaf 61026184060971)))) (.fork (.fork (leaf 61026184060967) (leaf 25841409253391)) (.fork (leaf 61026049810471) (.fork (leaf 61026049810447) (leaf 61026049777679)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (.fork (leaf 105015240155307) (leaf 105015105904807)) (.fork (leaf 131404458746027) (.fork (leaf 131403384971407) (leaf 131404458745999))))) (.fork (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781442908838841073806) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 62125695688749)))))) (.fork (.fork (.fork (.fork (leaf 35737416622121) (leaf 26941189333009)) (.fork (leaf 62125695688745) (.fork (leaf 35737416622097) (leaf 62126769446959)))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (.fork (leaf 35737416605713) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 35737416572945) (leaf 62126769446953)) (.fork (leaf 62125695639569) (.fork (leaf 62126769446929) (leaf 97318524526761)))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 97318524493969) (.fork (leaf 132503030849681) (leaf 132503030833297)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7084346957107568115856) (leaf 8855301943827497320616)) (.fork (leaf 8855301943827363070096) (.fork (leaf 1466419) (leaf 63225878454323)))) (.fork (.fork (leaf 63225878470707) (leaf 63225610002467)) (.fork (leaf 63225610002451) (.fork (leaf 63225878437923) (leaf 63225878437907))))) (.fork (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (.fork (leaf 133603213598883) (leaf 133603213598867)))) (.fork (.fork (leaf 1482805) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 103916265447603) (leaf 101716973740181)))))) (.fork (.fork (.fork (.fork (leaf 103916265447589) (leaf 103916265447573)) (.fork (leaf 101716973625493) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)))) (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (.fork (leaf 9002857885867424645268) (leaf 93694038668630720082395158))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 1515577)))) (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 31339772715033) (.fork (leaf 35737953542169) (leaf 35737953443865)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (.fork (leaf 1531963) (leaf 67624193450027)))) (.fork (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (.fork (leaf 94905178124558541550600218) (leaf 94905178124557991190806554))))) (.fork (.fork (.fork (leaf 105016045559979) (leaf 105016045559963)) (.fork (leaf 103916399583387) (.fork (leaf 138001394393259) (leaf 7010609527555859234970)))) (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)))))) (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738222026805)) (.fork (leaf 35738222026797) (.fork (leaf 68723839311931) (leaf 33539064504365)))) (.fork (.fork (leaf 68723570860077) (leaf 68723839311925)) (.fork (leaf 68723839311917) (.fork (leaf 103916399665325) (leaf 139100906021045))))) (.fork (.fork (.fork (leaf 139100906021037) (leaf 139100905971885)) (.fork (leaf 9298023808194401632412) (.fork (leaf 1564735) (leaf 35738356244535)))) (.fork (.fork (leaf 35738356244527) (leaf 35738356244511)) (.fork (leaf 69823350956091) (.fork (leaf 35738356211759) (leaf 35738356211743)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 34638576148527)))) (.fork (.fork (leaf 34638576148511) (leaf 69823216705591)) (.fork (leaf 69823216705583) (.fork (leaf 69823216705567) (leaf 34638307647519))))) (.fork (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 69823216607263) (.fork (leaf 105015911243935) (leaf 140200551866543)))) (.fork (.fork (leaf 140200551866527) (leaf 140200551768223)) (.fork (leaf 7084410014100092207262) (.fork (leaf 9371810785588751548590) (leaf 9371810785588751548574)))))) (.fork (.fork (.fork (.fork (leaf 9371810785588483047582) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288241712) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)))) (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 55531042086981) (leaf 55531042021381)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 125907840311429)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125908377182341) (leaf 8412670172896167502018)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))) (.fork (.fork (leaf 8412670172895966150788) (leaf 70)) (.fork (leaf 198) (.fork (leaf 5839069255) (leaf 6912811079))))) (.fork (.fork (.fork (leaf 6912925767) (leaf 807167736395659413314345648134)) (.fork (leaf 14430052551) (.fork (leaf 15503794375) (leaf 13490512007)))) (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 1646665)))))) (.fork (.fork (.fork (.fork (leaf 44535120453701) (leaf 57729259987013)) (.fork (leaf 48933703852103) (.fork (leaf 57729796874311) (leaf 44535120453641)))) (.fork (.fork (leaf 57730333745223) (leaf 48933166964745)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 114912455614661) (leaf 119310502125765))))) (.fork (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 119311039013063) (.fork (leaf 128107132035271) (leaf 114912455614601)))) (.fork (.fork (leaf 128107668906183) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (.fork (leaf 74) (leaf 202)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 15772377291)))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (.fork (leaf 1679437) (leaf 51132727140427))))) (.fork (.fork (.fork (leaf 44535388921869) (leaf 51132458688581)) (.fork (leaf 42336231399437) (.fork (leaf 59929625469003) (leaf 51132458688525)))) (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 130306155323595) (.fork (leaf 121509793849541) (leaf 130305886871749)))))) (.fork (.fork (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (.fork (leaf 130305886871693) (leaf 8707854109071898083468)))) (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 1712209))))) (.fork (.fork (.fork (leaf 62127843418185) (leaf 62128917192781)) (.fork (leaf 62127843418129) (.fork (leaf 62128917192777) (leaf 62127843385361)))) (.fork (.fork (leaf 62128917192721) (leaf 101553901350691461298487368)) (.fork (leaf 101553310987325458780586000) (.fork (leaf 132505178579145) (leaf 132506252353741)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709085556881) (leaf 132506252353737)) (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681)))) (.fork (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)) (.fork (leaf 8855378520966094717072) (.fork (leaf 63227757764691) (leaf 63227623530515))))) (.fork (.fork (.fork (leaf 102157552558725185994768402) (leaf 133605092925651)) (.fork (leaf 133605361361107) (.fork (leaf 133604958691475) (leaf 133605361377491)))) (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (.fork (leaf 1744981) (leaf 51133264076883)))))) (.fork (.fork (.fork (.fork (leaf 51132995624981) (leaf 51133264076869)) (.fork (leaf 51133264076821) (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 121510599237843))))) (.fork (.fork (.fork (leaf 119311307530437) (leaf 119311307530389)) (.fork (leaf 117112149942421) (.fork (leaf 121510599237829) (leaf 121510599237781)))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 48934106587207) (.fork (leaf 52232775721031) (leaf 65426915254343)))) (.fork (.fork (leaf 52232641470535) (leaf 65427317907527)) (.fork (leaf 52232641372183) (.fork (leaf 119311441748167) (leaf 122610110881991))))) (.fork (.fork (.fork (leaf 135804250415303) (leaf 119311441649815)) (.fork (leaf 122609976631495) (.fork (leaf 118211661586583) (leaf 122609976533143)))) (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (.fork (leaf 48934106603545) (leaf 53332287348761)))))) (.fork (.fork (.fork (.fork (leaf 53332287332425) (leaf 53332287332377)) (.fork (leaf 48933972287513) (.fork (leaf 53332287234073) (leaf 103972048137830297584173128)))) (.fork (.fork (leaf 103972048137830297584074776) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 136904298930391) (leaf 136903762043033))))) (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8265118743802991411352) (leaf 1794139)) (.fork (leaf 52233044189259) (leaf 51133398212635))) (.fork (.fork (leaf 52232909840411) (leaf 122610379350219)) (.fork (leaf 121510733439179) (.fork (leaf 121510733373595) (leaf 122610245066955))))) (.fork (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 68725987057755)))) (.fork (.fork (leaf 68725718605909) (leaf 68725987057749)) (.fork (leaf 68725987057741) (.fork (leaf 68725718556749) (leaf 105180088500219139439820828)))))) (.fork (.fork (.fork (.fork (leaf 105181121517887267174711324) (leaf 123709890978005)) (.fork (leaf 139103322218715) (.fork (leaf 139103053766869) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218709) (leaf 139103322218701)) (.fork (leaf 139103053717709) (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028))))) (.fork (.fork (.fork (leaf 9298167940976811278492) (leaf 9298154428528259072156)) (.fork (leaf 9298167940976408625308) (.fork (leaf 1826911) (leaf 69825498701915)))) (.fork (.fork (leaf 53332690034719) (leaf 69825498701911)) (.fork (leaf 53332690001951) (.fork (leaf 69825498701855) (leaf 69825364451359)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69825364418591) (leaf 105785658228184424664186958)) (.fork (leaf 105784551419033653416149022) (.fork (leaf 123710025195735) (leaf 140202833862875)))) (.fork (.fork (leaf 123710025195679) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 140202699612375))))) (.fork (.fork (.fork (leaf 122610245099679) (leaf 140202699612319)) (.fork (leaf 140202699579551) (.fork (leaf 8265145767599913156766) (leaf 9371950412022486253726)))) (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332690051153) (.fork (leaf 53332690051105) (leaf 53332555800657)))))) (.fork (.fork (.fork (.fork (leaf 53332555735073) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))) (.fork (.fork (leaf 123710025212121) (leaf 123710025212113)) (.fork (leaf 123710025212065) (.fork (leaf 123710025179345) (leaf 123710025179297))))) (.fork (.fork (.fork (leaf 123709890961617) (leaf 123709890961569)) (.fork (leaf 123709890896033) (.fork (leaf 123709622460577) (leaf 9445746397716005191888)))) (.fork (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840)) (.fork (leaf 9445746397716005126304) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1859683) (leaf 63228831637603)) (.fork (leaf 63229100073059) (leaf 63228697403427))) (.fork (.fork (leaf 106993846205060452603936802) (leaf 133606166798563)) (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 133606435250403))))) (.fork (.fork (.fork (leaf 133606166782115) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (.fork (leaf 1876069) (leaf 107598678076773038304280612)))) (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678076771388835266596)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 128108474425509) (leaf 130307497681061)))))) (.fork (.fork (.fork (.fork (leaf 130307766132901) (leaf 128108474179749)) (.fork (leaf 134706081079461) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 1892455))))) (.fork (.fork (.fork (leaf 61029942616135) (leaf 57731273252903)) (.fork (leaf 56631493189671) (.fork (leaf 61029808136231) (leaf 65427854647335)))) (.fork (.fork (leaf 108203214782563847118798886) (leaf 128108608643271)) (.fork (leaf 131407277777095) (.fork (leaf 128108608413863) (leaf 131407143526599)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (.fork (leaf 1908841) (leaf 62129454243941)))) (.fork (.fork (leaf 57731273498665) (leaf 62129454243881)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 57731139051561))))) (.fork (.fork (.fork (leaf 62129453998121) (leaf 108807751488355205487820872)) (.fork (leaf 132506789404901) (.fork (leaf 136904835916005) (leaf 136905372803303)))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136904835899593) (.fork (leaf 136905372803273) (leaf 136905372803241)))))) (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 8855486620552901755048)) (.fork (leaf 61030211084363) (.fork (leaf 59930564976683) (leaf 61030076604459)))) (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 130307900334283) (.fork (leaf 138004616011979) (leaf 130307900137643))))) (.fork (.fork (.fork (leaf 131407411962059) (leaf 131407411765419)) (.fork (leaf 129207851638955) (.fork (leaf 9224444023324234498218) (leaf 1941613)))) (.fork (.fork (leaf 68727060930667) (leaf 62129722712109)) (.fork (leaf 68726792478821) (.fork (leaf 59930565189677) (leaf 68726792478765)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (leaf 68727060930637))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429645) (.fork (leaf 68726792429613) (leaf 59930162339885))))) (.fork (.fork (.fork (leaf 68726792233005) (leaf 110016382146554406048989228)) (.fork (leaf 132507057873125) (.fork (leaf 139104396091627) (leaf 132507057873069)))) (.fork (.fork (leaf 139104127639781) (leaf 130307900350637)) (.fork (leaf 139104127639725) (.fork (leaf 139104396091621) (leaf 132507057823949)))))) (.fork (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590605)))) (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084))))) (.fork (.fork (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)) (.fork (leaf 9298226494919463764140) (.fork (leaf 9298240007367613317292) (leaf 1957999)))) (.fork (.fork (leaf 69826572574827) (leaf 69826572574823)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574767) (leaf 69826438324271)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 132507192090855) (leaf 140203907735787)))) (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 131407411994799))))) (.fork (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 9372026984762366017742) (.fork (leaf 8855513644349823500462) (leaf 9372026984762097385646)))) (.fork (.fork (leaf 9372022478413690945710) (leaf 1974385)) (.fork (leaf 62129856946281) (.fork (leaf 62129856946257) (leaf 62129722695729)))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 132507192107241) (leaf 132507192107217)) (.fork (leaf 132507192107185) (.fork (leaf 132507192074449) (leaf 132507192074417))))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 132507057660081)) (.fork (leaf 132506789224625) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)))) (.fork (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288)) (.fork (leaf 9445818464106941382832) (.fork (leaf 9445818463007429755056) (leaf 114)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (.fork (leaf 7852679267) (leaf 7852679251)))) (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (.fork (leaf 7986896979) (leaf 7986896947))))) (.fork (.fork (.fork (leaf 8255332451) (leaf 8255332403)) (.fork (leaf 7718330451) (.fork (leaf 7718330419) (leaf 7718199347)))) (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547)))))) (.fork (.fork (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243)))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (.fork (leaf 16309313747) (leaf 16309313715))))) (.fork (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (.fork (leaf 68727329415269) (leaf 68727329415253)))) (.fork (.fork (leaf 68727329415221) (leaf 64329148571733)) (.fork (leaf 139104933028083) (.fork (leaf 136905641320677) (leaf 136905641320661)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483732693)))) (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 2023543) (.fork (leaf 69826975260775) (leaf 69826975260759))))) (.fork (.fork (.fork (leaf 69826975260727) (leaf 65428660215863)) (.fork (leaf 65428660084791) (.fork (leaf 113039213253971785714155574) (leaf 140204444672243)))) (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 140204310421735) (.fork (leaf 140204310421719) (leaf 136905775456441)))))) (.fork (.fork (.fork (.fork (leaf 136905775325369) (leaf 136904835801273)) (.fork (leaf 9445854497302812360920) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)))) (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (.fork (leaf 2056315) (leaf 69827377979507))))) (.fork (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 69827243696235) (leaf 69827243696219)))) (.fork (.fork (leaf 69827243696187) (leaf 67627683504187)) (.fork (leaf 67627683373115) (.fork (leaf 140204713140467) (leaf 139105067229419)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (leaf 140204578857179))) (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (.fork (leaf 2072701) (leaf 70926889558109))))) (.fork (.fork (.fork (leaf 68727329366109) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067049149)) (.fork (leaf 9445872513900345131228) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)))))) (.fork (.fork (.fork (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700)) (.fork (leaf 9445872510601273245884) (.fork (leaf 2089087) (leaf 115457138711704186634747998)))) (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718))))) (.fork (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)))) (.fork (.fork (leaf 9408965512754617893054) (leaf 70927023841393)) (.fork (leaf 70927023841377) (.fork (leaf 70927023841345) (leaf 70927023743073)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241)))) (.fork (.fork (leaf 70926084087873) (leaf 3162371)) (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3227907))))) (.fork (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (.fork (leaf 3293443) (leaf 3326211)))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795)))))) (.fork (.fork (.fork (.fork (leaf 3547567) (leaf 3293449)) (.fork (leaf 3178765) (.fork (leaf 3244301) (leaf 3326221)))) (.fork (.fork (leaf 3211535) (leaf 3244303)) (.fork (leaf 3293455) (.fork (leaf 3326223) (leaf 3457297))))) (.fork (.fork (.fork (leaf 3358995) (leaf 3195157)) (.fork (leaf 3326229) (.fork (leaf 3227927) (leaf 3277079)))) (.fork (.fork (leaf 3326231) (leaf 3375385)) (.fork (leaf 3424537) (.fork (leaf 3490073) (leaf 3244315)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3277083) (leaf 3293467)) (.fork (leaf 3326235) (.fork (leaf 3359007) (leaf 3440927)))) (.fork (.fork (leaf 3490079) (leaf 3359011)) (.fork (leaf 3178789) (.fork (leaf 3211559) (leaf 3227943))))) (.fork (.fork (.fork (leaf 3309863) (leaf 3326247)) (.fork (leaf 3375401) (.fork (leaf 3408169) (leaf 3424553)))) (.fork (.fork (leaf 3457321) (leaf 3522857)) (.fork (leaf 3195179) (.fork (leaf 3244331) (leaf 3309867)))))) (.fork (.fork (.fork (.fork (leaf 3326251) (leaf 3375405)) (.fork (leaf 3391789) (.fork (leaf 3440941) (leaf 3457325)))) (.fork (.fork (leaf 3522861) (leaf 3359023)) (.fork (leaf 3408175) (.fork (leaf 3457327) (leaf 3391797))))) (.fork (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3424567) (.fork (leaf 3473719) (leaf 3506487)))) (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (.fork (leaf 3473723) (leaf 3522875)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (.fork (leaf 3440961) (leaf 3473729)))) (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3227973) (.fork (leaf 3162439) (leaf 3211591))))) (.fork (.fork (.fork (leaf 3227975) (leaf 3260743)) (.fork (leaf 3342663) (.fork (leaf 3424585) (leaf 3490121)))) (.fork (.fork (leaf 3539273) (leaf 3162443)) (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3260747)))))) (.fork (.fork (.fork (.fork (leaf 3293515) (leaf 3342667)) (.fork (leaf 3178833) (.fork (leaf 3211601) (leaf 3227987)))) (.fork (.fork (leaf 3277139) (leaf 3391829)) (.fork (leaf 3424597) (.fork (leaf 3539285) (leaf 3227993))))) (.fork (.fork (.fork (leaf 3277145) (leaf 3178845)) (.fork (leaf 3211615) (.fork (leaf 3244383) (leaf 3277151)))) (.fork (.fork (leaf 3318163) (leaf 3342687)) (.fork (leaf 3408225) (.fork (leaf 3473761) (leaf 3490145)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3514795) (leaf 3228003)) (.fork (leaf 3375461) (leaf 3391845))) (.fork (.fork (leaf 3424613) (leaf 3539301)) (.fork (leaf 3424615) (.fork (leaf 3539303) (leaf 3178857))))) (.fork (.fork (.fork (leaf 3359083) (leaf 3457387)) (.fork (leaf 3309933) (.fork (leaf 3211631) (leaf 3244399)))) (.fork (.fork (leaf 3260783) (leaf 3285391)) (.fork (leaf 3309935) (.fork (leaf 3342703) (leaf 3375473)))))) (.fork (.fork (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3506545)))) (.fork (.fork (leaf 3424627) (leaf 3539315)) (.fork (leaf 3228023) (.fork (leaf 3252619) (leaf 3449251))))) (.fork (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (.fork (leaf 3391869) (leaf 3416479)))) (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3473791) (.fork (leaf 3506559) (leaf 3539327)))) (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1138823) (.fork (leaf 10469212167) (leaf 10470088732))))) (.fork (.fork (.fork (leaf 11543830572) (leaf 11678048302)) (.fork (leaf 12214255623) (.fork (leaf 12214919222) (leaf 12483354682)))) (.fork (.fork (leaf 14228185172) (leaf 15033491552)) (.fork (leaf 15301927012) (.fork (leaf 16107233392) (leaf 16912449543)))))) (.fork (.fork (.fork (.fork (leaf 16912539772) (leaf 17046757502)) (.fork (leaf 10469212171) (.fork (leaf 10470121500) (leaf 11678081070)))) (.fork (.fork (leaf 12214951990) (leaf 12483387450)) (.fork (leaf 14228217940) (.fork (leaf 15033524320) (leaf 15301959780))))) (.fork (.fork (.fork (leaf 16107266160) (leaf 16912572540)) (.fork (leaf 17046790270) (.fork (leaf 83572547584016) (leaf 85771570872336)))) (.fork (.fork (leaf 86871082516496) (leaf 95667175669776)) (.fork (leaf 100065222246416) (.fork (leaf 102264245534736) (leaf 123154966773776)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125353990062096) (leaf 131951059927056)) (.fork (leaf 138548129792016) (.fork (leaf 139647641436176) (leaf 85772107743256)))) (.fork (.fork (leaf 86871619387416) (leaf 95667712540696)) (.fork (leaf 100065759117336) (.fork (leaf 102264782405656) (leaf 116558433779736))))) (.fork (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 131951596797976) (.fork (leaf 138548666662936) (leaf 139648178307096)))) (.fork (.fork (leaf 86871887822876) (leaf 94568469331996)) (.fork (leaf 95667980976156) (.fork (leaf 100066027552796) (leaf 102265050841116)))))) (.fork (.fork (.fork (.fork (leaf 10469629980) (leaf 13892812828)) (.fork (leaf 116558702215196) (.fork (leaf 123155772080156) (leaf 125354795368476)))) (.fork (.fork (leaf 131951865233436) (leaf 138548935098396)) (.fork (leaf 139648446742556) (.fork (leaf 95668115193886) (leaf 100066161770526))))) (.fork (.fork (.fork (leaf 102265185058846) (leaf 123155906297886)) (.fork (leaf 125354929586206) (.fork (leaf 138549069316126) (leaf 139648580960286)))) (.fork (.fork (leaf 100067101294636) (leaf 102266124582956)) (.fork (leaf 125355869110316) (.fork (leaf 131952938975276) (leaf 138550008840236)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139649520484396) (leaf 100067235512366)) (.fork (leaf 102266258800686) (.fork (leaf 116559910174766) (leaf 123156980039726)))) (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 138550143057966) (.fork (leaf 139649654702126) (leaf 102266795671606))))) (.fork (.fork (.fork (leaf 13893025846) (leaf 116560447045686)) (.fork (leaf 123157516910646) (.fork (leaf 125356540198966) (leaf 131953610063926)))) (.fork (.fork (leaf 138550679928886) (leaf 139650191573046)) (.fork (leaf 12482895930) (.fork (leaf 116560715481146) (leaf 123157785346106)))))) (.fork (.fork (.fork (.fork (leaf 125356808634426) (leaf 131953878499386)) (.fork (leaf 138550948364346) (.fork (leaf 139650460008506) (leaf 16912449615)))) (.fork (.fork (leaf 17046683727) (leaf 123159530176596)) (.fork (leaf 125358553464916) (.fork (leaf 131955623329876) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 131956697071716)))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138554572243056) (.fork (leaf 139654083887216) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 9] (by decide)),⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 33] (by decide)),⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 9, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),⟨(m.upC 3 0 [1, 11, 35] (by decide)),(m.upC 3 0 [1, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 0 [11, 19, 35] (by decide)),⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),⟨(m.upC 5 0 [7, 1, 21] (by decide)),(m.upC 5 0 [7, 21, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)),⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 7 0 [6, 3, 39] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 7 1 [5, 3, 23] (by decide)),(m.upC 7 1 [3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)),⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 0 [11, 26, 42] (by decide)),⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),⟨(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide)),(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 3] (by decide))⟩,⟨(m.upC 11 0 [10, 15, 3] (by decide)),⟨(m.upC 11 0 [10, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [10, 3, 27] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [8, 28, 44] (by decide)),⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [15, 12, 10] (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 0 [12, 10, 6] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 6] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 30] (by decide)),⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [15, 10, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [12, 10, 30] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 30] (by decide)),⟨(m.upC 14 1 [12, 30, 46] (by decide)),(m.upC 14 1 [10, 6, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 31, 47] (by decide)),⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)),⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 0 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 19, 21] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 0 [16, 21, 25] (by decide)),⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 1, 49] (by decide)),⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),⟨(m.upC 18 0 [19, 16, 22] (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [19, 22, 26] (by decide)),(m.upC 18 0 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 0 [19, 26, 50] (by decide)),⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)),⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 19 (by decide)),(m.upC 19 0 [18, 17, 3] (by decide))⟩,⟨(m.upC 19 0 [18, 17, 51] (by decide)),⟨(m.upC 19 0 [18, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 23, 27] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 16] (by decide)),⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 52] (by decide)),⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 5, 53] (by decide)),⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),⟨(m.upC 22 0 [23, 20, 18] (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 0 [23, 18, 54] (by decide)),(m.upC 22 0 [20, 18, 6] (by decide))⟩,⟨(m.upC 22 0 [20, 18, 54] (by decide)),⟨(m.upC 22 0 [20, 6, 54] (by decide)),(m.upC 22 0 [18, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 30] (by decide)),(m.upC 22 1 [20, 18, 30] (by decide))⟩,⟨(m.upC 22 1 [20, 30, 54] (by decide)),⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.upC 22 1 [30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 19] (by decide)),⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 55] (by decide)),⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 55] (by decide)),⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [19, 31, 7] (by decide)),(m.upC 23 0 [19, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [19, 7, 55] (by decide)),⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))⟩,⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)),⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 8, 56] (by decide)),⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩,⟨⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),⟨(m.upC 25 1 [24, 27, 29] (by decide)),(m.upC 25 1 [24, 27, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩,⟨(m.upC 25 1 [27, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [26, 31, 19] (by decide)),(m.upC 27 0 [26, 31, 11] (by decide))⟩,⟨(m.upC 27 0 [26, 19, 11] (by decide)),⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [31, 19, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),⟨(m.sepC 28 (by decide)),(m.upC 28 0 [30, 20, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 28 1 [29, 30, 20] (by decide)),(m.upC 28 1 [29, 30, 12] (by decide))⟩,⟨(m.upC 28 1 [29, 20, 12] (by decide)),⟨(m.upC 28 1 [29, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 25] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 21] (by decide)),⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 61] (by decide)),⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩,⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 62] (by decide)),⟨(m.upC 30 0 [31, 26, 22] (by decide)),(m.upC 30 0 [31, 26, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 62] (by decide)),⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide)),⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),⟨(m.upC 33 0 [35, 37, 49] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 42] (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [42, 50] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 43] (by decide)),⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩,⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 43] (by decide)),⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [37, 35, 55] (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [37, 55, 7] (by decide)),⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),⟨(m.sepC 41 (by decide)),(m.upC 41 0 [40, 43, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 41 0 [40, 45, 9] (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩,⟨(m.upC 41 0 [43, 45, 9] (by decide)),⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [40, 43, 33] (by decide)),(m.upC 41 1 [40, 43, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 33, 9] (by decide)),⟨(m.upC 41 1 [43, 45, 33] (by decide)),(m.upC 41 1 [43, 45, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 40, 34] (by decide)),⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 58] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 0 [40, 46, 34] (by decide)),(m.upC 42 0 [46, 34, 58] (by decide))⟩,⟨(m.upC 42 0 [46, 34, 10] (by decide)),⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 46, 34] (by decide)),⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 11] (by decide)),⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))⟩⟩⟩,⟨⟨(m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 40, 36] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 14] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 39] (by decide)),⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.upC 47 0 [45, 43, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 0 [45, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 1 [46, 45, 43] (by decide)),(m.upC 47 1 [46, 45, 39] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 15] (by decide)),⟨(m.upC 47 1 [46, 43, 39] (by decide)),(m.upC 47 1 [46, 43, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [45, 43, 39] (by decide)),(m.upC 47 1 [45, 43, 15] (by decide))⟩,⟨(m.upC 47 1 [45, 39, 15] (by decide)),⟨(m.upC 47 1 [43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 49 1 [48, 51, 17] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 49 1 [51, 53, 17] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [48, 34, 18] (by decide)),⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 0 [58, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 19] (by decide)),(m.upC 51 0 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 35] (by decide)),⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 48, 36] (by decide)),⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 61] (by decide)),⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 22] (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 53, 51] (by decide)),⟨(m.upC 55 0 [54, 53, 39] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 1 [54, 53, 51] (by decide)),(m.upC 55 1 [54, 53, 39] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 23] (by decide)),⟨(m.upC 55 1 [54, 51, 39] (by decide)),(m.upC 55 1 [54, 51, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [53, 51, 39] (by decide)),(m.upC 55 1 [53, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [51, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩,⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 42, 26] (by decide)),⟨(m.lowC 58 0 [59, 62, 50, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 59 1 [58, 51, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 59 1 [58, 43, 27] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),⟨(m.sepC 61 (by decide)),(m.upC 61 0 [63, 57, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 61 0 [57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 3 4 (by decide))⟩,⟨(m.bitC 5 0 (by decide)),⟨(m.bitC 5 2 (by decide)),(m.bitC 5 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 6 1 (by decide)),(m.bitC 6 2 (by decide))⟩,⟨(m.bitC 6 4 (by decide)),⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 8 0 (by decide)),(m.bitC 9 1 (by decide))⟩,⟨(m.bitC 9 5 (by decide)),⟨(m.bitC 10 2 (by decide)),(m.bitC 10 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 10 5 (by decide)),(m.bitC 11 0 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),⟨(m.bitC 11 4 (by decide)),(m.bitC 12 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 12 3 (by decide)),(m.bitC 12 4 (by decide))⟩,⟨(m.bitC 12 5 (by decide)),⟨(m.bitC 14 0 (by decide)),(m.bitC 14 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 14 4 (by decide)),(m.bitC 16 0 (by decide))⟩,⟨(m.bitC 17 0 (by decide)),⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 19 0 (by decide)),⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 19 3 (by decide)),(m.bitC 19 5 (by decide))⟩,⟨(m.bitC 20 1 (by decide)),⟨(m.bitC 20 2 (by decide)),(m.bitC 20 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 21 5 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 22 1 (by decide)),⟨(m.bitC 22 3 (by decide)),(m.bitC 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),⟨(m.bitC 26 3 (by decide)),(m.bitC 26 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),⟨(m.bitC 28 3 (by decide)),(m.bitC 28 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 35 2 (by decide)),(m.bitC 35 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 35 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 39 0 (by decide)),⟨(m.bitC 39 1 (by decide)),(m.bitC 40 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 40 3 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 41 5 (by decide)),(m.bitC 43 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 43 3 (by decide)),(m.bitC 45 0 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩⟩⟩,⟨⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 3 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.conC 10 (by decide)),(m.bitC 48 2 (by decide))⟩,⟨(m.bitC 49 0 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 5 (by decide))⟩,⟨(m.bitC 50 2 (by decide)),⟨(m.bitC 50 5 (by decide)),(m.bitC 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 52 0 (by decide)),(m.bitC 52 3 (by decide))⟩,⟨(m.bitC 53 4 (by decide)),⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 54 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 54 4 (by decide)),⟨(m.bitC 54 5 (by decide)),(m.bitC 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 55 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 56 2 (by decide)),(m.bitC 56 5 (by decide))⟩,⟨(m.bitC 58 2 (by decide)),⟨(m.conC 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 3 (by decide)),⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 1 4 1 (by decide)),⟨(m.pairC 2 0 13 0 (by decide)),(m.pairC 2 1 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 26 0 (by decide)),⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 0 13 0 (by decide)),⟨(m.pairC 4 1 13 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 13 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 26 0 (by decide)),⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 13 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 26 0 (by decide)),⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 13 0 14 0 (by decide)),(m.pairC 13 0 21 0 (by decide))⟩,⟨(m.pairC 13 0 22 0 (by decide)),⟨(m.pairC 13 0 26 0 (by decide)),(m.pairC 13 0 28 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 13 0 38 0 (by decide)),(m.pairC 13 0 38 1 (by decide))⟩,⟨(m.pairC 13 0 41 0 (by decide)),⟨(m.pairC 13 0 47 0 (by decide)),(m.pairC 13 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 13 0 55 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩,⟨(m.pairC 13 0 62 0 (by decide)),⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩,⟨(m.pairC 14 0 49 0 (by decide)),⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩,⟨(m.pairC 21 0 49 0 (by decide)),⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩,⟨(m.pairC 22 0 28 0 (by decide)),⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 38 1 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩,⟨(m.pairC 26 0 47 0 (by decide)),⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩,⟨(m.pairC 28 0 38 0 (by decide)),⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩,⟨(m.pairC 28 0 61 0 (by decide)),⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 61 0 (by decide)),⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [9395408896,36243148801,37316890626,39464374275,43759341572,39464439813,43759407110,39464570887,43759538184,43759800329,28589718409227,46181904453644,81366276542477,151735020720142,46182978195471,81367350284304,151736094461969,81369497767954,151738241945619,151742536912916,310099059052565,327691245096982,362875617185815,327692318838809,362876690927642,433245435105307,362878838411292,433247582588957,433251877556254,50583172648993,59379265671202,59379802542115,332092513292324,340888606314533,464033908625446,393666775060519,464035519238184,94567933251625,94568470122538,217714846175275,367281180872748,376077273894957,499222576205870,376077810765871,499224186818608,23356280881,27651248178,27651706931,57720213557,62015180854,53959954487,62015639608,57718050873,62013018170,178140481753148,230917039886397,195734815412286,230919187501119,178140479787072,230921334984769,195732665831490,459649822396483,477242008440900,512426380529733,477244156055623,512428528144456,459649820430409,512430675628106,512426378563659,398961164933269543421546573,58794086478,63089053775,55033827408,63089512529,63086891090,34536232497912903700564,204530908565589,178141553659990,204529834561623,169343313154136,239718501879897,204529832726618,459650896138331,486040249208924,521224621297757,486039175204958,521223547293791,450852653797472,521227842523233,486039173369954,521223545458787,21745864805,25503961191,29798928489,21206896747,408630210234900743977504876,32174977212080062009453,195736426352750,208931102888047,261707661021296,208930565886065,261709271634034,208930563919987,477245766996084,490440443531381,543217001664630,477245765030007,490439906529400,472846644777081,490439904563322,543216462696571,208932176760956,204533591281789,208931637792894,490441517404287,486042933760128,486042931925121,490440980271234,490440978436227,481642737930372,427975384820241810414702725,34536448719079703908486,244119770468487,230925091967112,226525971714185,244119231500426,261711417544843,512434434576524,525629111111821,512434432610446,525628574109839,543222907768976,525628572143761,244120844341394,239722258862227,244120305373332,525630184984725,521231601340566,552018464051351,521231599505560,525629647851673,525629646016666,516831405510811,31947657372,33021399197,31410196638,31409672351,31408623776,33021464737,31947067554,31946543267,31945494692,33020809381,33019236518,26577834151,26576785576,22281818281,3664450022650534889795930886314,66311590059,67385331884,65774129325,65773605038,65772556463,67385397424,66311000241,66310475954,66309427379,67384742068,67384217781,67383169206,60941766839,60940718264,56645750969,302267762492004626020765882,274909317206203,274909316681916,274909315633341,257312835670206,556419732115647,547622564827328,547622564303041,547622563254466,556418657849539,556418657325252,556418656276677,538822176313542,538822175264967,538817880297672,279307900653769,279307900129482,279307899080907,261711418069196,261707123101901,560817778692302,547623101763791,547623101239504,560817241297105,560817240772818,279309511921875,274910928015572,274910927491285,274910926442710,279308974526679,279308974002392,279308972953817,270508584964314,270504289997019,560818852565212,556420268658909,556420268134622,556420267086047,560818315170016,560818314645729,560818313597154,552017925607651,552013630640356,379611858025047785011482854,25962752060549764190518612958613736,18986355933254229854498149997875435,33945864616760112255214,374793864665728548109258994,295012731564574974149791988,196734912055399041382967610202922291446,2525699939344351588941450088696,25962752021863252519119547878772986,25962752079892577304352679485509884,309522645737434884140306685,295005647204103767823323392,3367337155829698736959615799553,251482546378130106297258243,25962752021863695240977312612389124,311907879299243541086212358,23909610725211147211015,2416152841,4026765579,6174249228,10469216525,36780085519,38390698257,40538181907,44833149205,3490025751,4026896665,7248122139,11543089437,37853958431,38390829345,41612054819,45907022117,129756600832294,129757137703207,120959970414888,120959969890601,129756063437098,129756062912811,411265941475628,398071264547117,398071264022830,411265404080431,411265403556144,391706724319651455163306289,33650680691584670011698,31289353326164871090483,33650536567599693697332,33650680691583862575413,394124871286943072905269558,33945864629959086248247,191337842970936,186939257491769,472847183614266,481643276636475,468448598135100,481643813507389,472846644646206,481642737668415,226526510551360,235322603573569,222127925072194,508035851194691,516831944216900,503637265715525,516832481087814,508035312226631,516831405248840,2525699939344351588937154498889,25962752060549764262585005237047627,229719520423821942130184524,2476167837747515523381427867981,110874169678,86178107727,2476177510334501902959958921553,220047817025446136090661202,379619974628471217820340564,257527913381994995692802390,2079965361398734984301899256152,276870726549865660946780506,3179184782133857213496648733021,3109892780192054758674024436062,111947714911,111947911521,102821106018,110876397923,20203726429766389912307142815322473,114094936426,4209126706414113260082641113451,29856974723800339790458176694391148,461828554846805744978694510,473913975381508598435877231,2476177510334555939557612818800,494455678061052546466845042,24339961177120204072243441976840564,2367220645020199975997378335093,2060145022143449308805405741430,2476152119350389026202514690423,2476152119350389026210031047032,2476177510334592010144664064377,102822875514,116243075451,301056917940763964056211837,291385511383846930658562431,36750364204313750999425,20771653705709708026163038458679682,461828554846805749273661828,278084965896596592349352326,31288614639056880046472,3268312835528038054057002471818,126291426936989628764777006963582243215,84567363985,110874038676,309521760167592166357209493,2436538037502888989452999004566,308311653576219430940381592,1709784646780773366659653855012440492937626,102284431771,3773395991840173693419877044636,696981374102783336584288512231770890441117,113021522334,110337495455,696979375635865440794415236090395668844961,83086161844304760700203810415336296868,478750269027835068952154533,484784271504135513069195687,102285480361,3819501137640591787,301058098658518453699350957,309522350427382525748711854,37783490022612003590577,2198811231504886504404969623987,162185370026511246986551563982979010996,113022505397,27747218134252147839415,2535609513438380717716632736184,37783417958417406103994,8600633083084024076584563507335615,2466236504464184582819367489987,170161387127468202615645079795671437767,470287788290532664729211337,105505984970,20771653705709708188292620749050317,8600633083084023788327799076557263,36750364151517326021072,470277161668759962972721617,67797605706495997883648211980384342485,664302963572076130396118206641637491347929,3070244840157428127491185906138,2535602259293131225968621687260,302266286590364541470970334,2535609513438380735319826698719,2416744297419774144189433156070,309522645683402684265075175,20771653687573164220604610439746025,83086648552810605844948581005076337131,24015492190628864552925920927945196,85080896402656397139494066357909393904,2535609513438434782898367205875,302266581756288517379789300,309521760167618551144026613,309521760167618521347166710,309521760077484981921518072,309521760077451992008266233,170161387157184808187556202357419348478,70456386216624327301416111297609929215]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2168067595318479832645204870787679809031523403564804744916060406794686872029164745916510712578416615161341889274169314188149011409598287341980244932577198798854287760599694255651175385084484170912216049625340399820068826254490052950377142395201577490036561915250542034081167395838001113647718006361578693874019315351683078610611203205793740005345822200518070235586063213218575923282983532742518057814777520631935945721392855483084221410924521398163542679013564552534131753611433806425372720528148999094475272561569568338505581701712420315159863067823058954168582176028323100339151014957624907705898232221985187872679810565145275907171973503872026520120560865661470177265082797997324953201528836453832252483254979562591330308626594175588100457648280625904979009312664310057650763857408900427181417099340868633624499104848788141826742058376690558076455610279029426225115894293645593492471104484251637122436862441334802361529934003179590806053314858474936784720842814930955754352939260925137201480095443572659336780482300650613281024148921722297377556619711755607485132469395825086283946939247314923959642762502161705904334268721859767715988470229217622762580592169641509582833396435420696166700376198336827370308139078428269871446460849927341255822688727710174625607551509297049858555218184691410813338149413361720979874300010153929894310660158180236752430039922583635970608203336173137970937747340240231311355927377369040688007177555507854100762554729347203782361347316941673389244245983452188513399639825847746862328917848360179134192188843180166017569393049683155403193680556910550671231990190858728068736086160194717395402056445406053866579319787851085640783185037359061219028491699959004478434697074890508426662194425024879539080354702569194792743095248389913111287857926782530532378790539535899761266071442366574813085227840175328846948586138540963905738307647641217965247081598705301078242867612942479191352059280757274875319691362471840847973313101748396107909092016887653311094839733115728491755236826333024394538074482392724000068509061838139171268180898643250078747627140130656903203215379064066910409631393472814082284624437218366794468223630571248983765269464325680618802841478639576706234658461826214573824176300310725530344480982306910847871021702636585919853835471924583926071180947450890336572344753372841398418456448716363833684799521600198839552562367976815993354263423414372763697682247519057695949798813500352268585814140598320968901089176032348748914307158297880677059515884396311199242348520489913315361622036386827302372707698904921020772555218099315721301882142441868202563928554992628921548336187755901437963762790867648592559343814370257187874264678191271679317812702653073587516180147435460141119808804152687301967256117850973344397377268271300259826467595589476370869389816825080327125291581521814876239277564856393553387540807792270904463246143374678504285328068022736133664289778441986168874225888012722024192937889389928990952298433180157378127079957101952639128976745692296048025815986301150538345035846302124368097972766788870826147688849479027645912609126666799636999363875958413970248249956302728478016940428298255898022921203200463236658104028033313466425829752712139669634023236440055103454819758452446295135085048562761632018451726413287077155820924450052443687391575173579468600730080130856222628170459690096898313231736158220944463387730537224144350603970967840494786059587679407883790119481260048068538171592394562650895097720154389484076357407423074187692515213570433796193504859025352911063346596941628576195497189178742545505446901211846119859847368221036703198015504173548533653966786360526868670260518873648369918843922984697975980068594866632690675022259097967194112756826666477334073824229454705408197792393452428880382574357843947004102402742112589557343816645942959684761405798974239551087952517117352158637954567625599068221166073307195175516729413993828689431606418241039998420276450828284022873983528989092354007873738682387623832743625764968355532393410519394519349370363057726613441808812452512068825720808366955853446658071829345152427948959435216921506156903343543941073593484676884552076563553880800472484091121366558550874915988864059949593052555342374796291734323595936925114327162683213020995294599992767777774495055420698585214572641524625958293075606055223074911682698960432842037382548931732915417595024579546987888642)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [111948763648,309522645665370692764242437,309522645665357482517565958,2535609513290716715134036709898,25475914766627096899847914416869899,170161387176991852063163601292348789263,37783526058004213338642,102286004756,37192671763905632932374,111950074399,3783299521305122734857978090016,3525801946881099906468214346273,284130628156466261864092195,4169529558678970041954773570085,114095002150,102820975146,116242289195,2228539926482603772240298644012,284125610047548079492993582,295012731672674566863458863,1881880445346907620353327534640,309522645665377284733538866,2535609513438380752900200043062,2466248593722380715915632448055,297430878405763610013012536,2535592586705838537843216519737,2535592586705838537842948084283,309522645665335495506235967,2535609513438380695726400180800,3169281252668854067275066937921,24339961183164980636176186984206915,309522645611292299977790021,114094805574,2535609513881156618677163889226,20771713137710892578834817741558356,696981374102783336584288512231770889917014,37192671561568915329624,3763492480381408740881655829081,37192960000856571286108,37488324078818037895777,309522645611314291016176226,24501695552863879513411458949485158,23203690671332491853376231406244456,29856974740725743986936144111047275,3793203039553154298817187156589,696982703330798953933988280747377105998449,30830530399284500837764638853993074,308312391481982579375968883,86177976948,3080073407070967122474071757429,301058836456188620449813111,3773395991840173693417729036920,70456386216624323759461067773664432764,115170382461,94768239230,461828554846790351815905920,24177890131257704209623073411109507,30992789678531565876414272769593988,116242420357,479948568225676996370371207,70452816175774495827795735522111001227,479958604479581744309408397,70457359891139638563532955323616924305,110873776786,86177714835,115168023188,24015403004544226530929624579445398,25475914766627096899847914417197719,84567102105,3119741889989765757008772010650,22717170333583424789525594194350747,3783299521304960605267365434013,25151445798269497118827035401425567,2416735828444972180940004954784,114097164961,2535602259293131190784249074338,83492639396,276870283918123871910335141,116242879144,309522350535497500080345770,3763492480676610742045980365483,3783299521305122734856098255533,3783299521305122776637540635312,3783299521305122741453168022193,680641837828544599656069614922436250604210,295009779797257605868327603,24015403004544226548948421135438516,2773092081588683954088936247992,25962752021863695313052498836361913,253892933046530587658666959617190630074,102821302971,3793203032468739777818262508220,696979375635865440794415236090395400508094,36749283285420354081475,2080014525801965732134944946546010033033925,3763492480381300654491941311177,25962752096817538850997489246409419,111947453132,309521760167611944681116368,113021063889,86177518290,3763492480381408776077034001107,374776154674522877107835605,3070166259093691429063660081878,127895220370994013727906730510039206600894300590810,257527470516024240295744219,696982703574227483259065458010140110721757,3050424501787622185336264856286,2476177510334501825987165655775,114094019296,4080405121582948001594859852513,113020539618,110873252579,302259497341767517918794469,25962752021863695240977312612127462,109799772903,2080014525801965717620751525415156205392617,461828554846790343225610986,2416716485041508486718147039979,29856974723799011120428926998319853,309522350535497504375313134,37339633152170875228912,696967412583903376551116235834102146798322,24015403004543193405155310282773235,16876856554859709451751321611014900,162184314905398927747515689559831188216,25151356598887265412911167240442617,3793181271361012626553895588602,3080149569840360739476367479547,25962752021863695313052503131984636,388084079850297972158829309,309522350535497500080345854,305893801864919384413311744,34831632655246777520898,3050424501049698372594478256901,111949288198,276877368242553078756578058,3070233959382329738058779628299,3624823851101936661010415194892,696981374102783355927101626065837685216014,374784271350003903954096912,3466348180898822679940456747797,9612955464063916838501131592525276676139279777032563299098,3783299521305122770042350179099,361484464525216039005655838,70456386216624325530816945786311742239,9317956058027188911068416241286539404453251273538647954211,32470161148251430589221,99063206694,696973397761173752458366480077895551161128,25962752021863695096846731642180393,224883225155995071631201066,29856974723800339718409370964759340,379620269776376397172642605,37192743583977506771761,37192743713720954688308,26043881735241000870702729293337403,85080896283817780883480220993607144252,696981374102783361978372380764608531010366,85080734054267234404707669726008054599,85080896283817780883372101615322370892,302267467254038449236808526,188614860271684261275112271,33649779844097590301521,35420667275173707649875,26861378024972473799509,20284846164662158320711406885868376,696981373615926245292694270235690526577497,37487062721259958670171,220050178208687569570337631,33059484033738884518753,3773371812585659403318149387111,3654553752791684163433583874922,23909772878986988360555,32321614270791040504685,37191986873674107360111,3763492480381300700669818606448,696970071039894946381681397786508253991793,270822406301289403860783986,25962752079892577412450068075025267,304672329250560597161808756,37191554706249824998262,270826244341085788651361143,3773395996563116707419159270264,3763492480676610709047746139001,37486702611429177889659,470287197922664710911759229,3763492480381246595901639005054,459410703171527897864082304,276870726549887653323346820,10385851581424081578169382155883401,23204007622672750039024606754149258,85080896402675740690495679971961869196,680637185043761743939122031412482794525581,2416724952245188739340851319695,3773395998924588214418801169296,85080896402675740690495677771059336081,5709671416650001142840272022768066078206071698,25962752094399687247816819125556116,374785156793719442012574614,3783299521305122770040470344599,2466254643221347166923028042648,468280382616925646485327670351186534470554,282920816586768156946469787,2515763782460643874219018294172,2515784337298990773598057010077,2377097571032919136386000229278,2515784337298918592858716771231,2515783127635229215281160000416,2377133843235266624492458087329,301058983453555100071367586,278084522940441686430323619,2377115705658155273126285284260,2218658173032152608243228480421,2387030109256473946003744887718,2466258271770738283597288838055,170161387157173928150219427905388024744,2218641246004390461198912328617,2278072040624018564600384328618,170161387008599358048061608591216219051,1393962083348219515827363953210204632257452,11419359170176116443962328216574487594611381165,170161386850106761112819767827302847406,20203657091823791278934541986567087,170161387157173929478096770836324029360,2466254643222373994235138282418,3763492480381408751883483222964,3644650234838908650420291539894,32174472690159777059767,30108185147923100734392,32173968282603196322745,32174472685761461818298,34535655966782998516667,33945288098829449794492,26861594246142497985469,34535439789602838221758,27451890065298370401215,34535655962384952005568,31584104822205959607233,29517817271173190390722,31584104809011551474627,31583672463447323907012,29517817271175069602757,24795162540335207420870,30107896891158669956039,30108185147923906335688,31584104822205691007945,26861305980577678693322,309522645737445879256585163,33945288085635041661900,31436639013189729227725,360275537912893099765470158,340930363327552033328272335,442485446296811935570006992,360275538129070279925765073,442483380261475680100226002,336094069753274360757031891,336094070185619924984599508,319167042135229309839872981,324003335781555780356019158,355439244482743809409618903,423142632912737698656752600,423138205676134613663028185,20203726411630140552030784188191707,308303831273901293110203356,272040779628476411782599645,253902021312832249476518878,2317670402008572980256427611103,406215605402765844656952288,406213243949297436000261089,19554540751508868847430991642235885,2971186666981249111185874326510,2773092083064675681564833223663,3109856503562975099229216084976,2476177509596668168808595821553,8600633083084024328786146398639090,67796956609947007405797159546214552563,493256788495342665231176692,4278446517043463291804777190389,493257378863210619048629238,483583611051007752809288695,4278463445251997265129083442168,4278468282136083506145896502265,4090253029095270880087980479483,4090272371908672979719595070461,4090301394983969988251246466047]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1370751141434061717989448175763229512068039311288529239966281666527109990877379881063682836048752759383270735952508308457366296245794134263150108593495517380459148305769133692045252479222227194402959950505655818897075710257036323885993326093818402218708072534182974176542872669473264516820786936143086838874853041256089540271550736371858131511360990433329562128324410308699946348136660625347556152253509175140113631438496128100012525057940813853880165716232826505017623155639690008664802972585672550698769288536296727255967885094494462591388120932995437064300020672790750616695983133419900802156726327739299469883124741877935611956460924371048252825665175638089735871579737064571100128971484020344659480644647839622714827865894952451617527473918642361147329462851208207624627499223638435876786328250669053008437784066997655851950595756031386565038275499433373304084502098552874706832934735315389661811185337888225185808104384318964203307087856614735510781644184588663489167118289952283717084817887180330025250734646752760064151923429740240819182830679306087940708207638735309513331403324449520601398198086422599285332562495292393326510451943517097291027032464423921633085093176363695385576803253769362438249084243578937673092693973830947704185035740958016916682966525242215332042011454252854790268255362637655692302996039894395455411321892424942556108545436409442974413466014817929489870616586941366041897758080223444822841713553004654548960457802307259919720438450199872353222975240862226492767749331587324212165833938429521534609166251128035822295419249018014609431710986283098476240500962246730337029982145943179494994382585673238159618721232981722401057385707202544816258150825106000334798460615634721590416314449113618259988504740063371092494257040059665741655319000050061884862706551771612714900924107487523842966529438791679604851312186109780440731008833660762895979499156967113902187120819509718067972104752048089326888831090637731949295350805902886936307322454982251392893961775121739428137391979307854564361616753429926694556212945703204197063571615234153787735828262905429335571555192957931786478639018039105515209237585967689392712652754483886896454917521611229183160612207835337575284231426085788894015087604476834508024290356052816935035544290974898839842469347781212574071360889949739666498034010306795310369862083459414077416651658670140094859361964000753454452219112889382594756879397909791445994694523076524060572974043944988448596997678488825293082154015728897314956313234328527903225290399528781920044377316904896167395392530338984655177658000657091010360865267497813232559912260800227141588751090873904250939286899391247812779404222693363965987617493056023107237409945705101421085228741018354677996312593937737012528772348141372462148868049325005696154227704660781161802597772754210505654008400873762545819201461745398993136995002587378610330308352893855255229628017124587465457757175968965120547743965508935171365289750530553259380426975465672311117806947906771355345634233126313890871338268933880816214994705910217034804310030857379596830047015689882863037219181778893689006844492326249044185696833032625767766601625019273422651555423753099768536105149362557813377627252983225373154550979596324358203183721733947724839574887481580798858451087138497222618240020511870622045249254658049687366009388102147051843920911816005436953456913581031567367700362757886367328216275836031075272480963901357225136068088600264331427380862953895178583772662960857368893405256982720254288373591046427060228089149277573220503245487761481328138512232649100115231223914972500163242448684524260011254714163645383464117388626809080755846960007158083480479204699184972930501431841112878245040329409394523261248587731395498548667417382636504542738030310138805401979312480877309273655024240717496164715642614103592706269457588820747381123171126041291365968049062190115743681304647451047085493859474564133699345772302246829448865100734578489932721840214327775505886203467755552239655383337710)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4209143638755366494641562391553,115168220162,4248735956100614165207198209028,113023030277,4169507793586349827613654258695,4169524721794883800937960510473,105504216074,105504936971,475112864947218479671546893,475123491568991181428036623,106578023440,106578547729,106579530770,106580186131,479956833592163865285170197,479959195063670864927069207,3931849907134657444862888711193,107654648858,484794307758040261008233500,484794898125908214825686046,108725244960,108725638177,489619974782594029768021027,489630601404366731524510757,109799380006,109799248935,109798921256,109798986793,109799183402,109799904299,282920816586768161509872684,282920816586768159362389037,282920816586768155604292654,282920816586783554941097007,282920816586768157751776304,282920816586768158288647217,282920816586801147127141426,282920816586768156141163571,2317687329479273155656084755508,2317687329479129040465861415989,2317699420803900954982858232886,2515777080644479486748745667640,2317687329479345213251196425273,2377127796244516895956285658170,2495970040015913402349822809147,34536232493501968684092,30255578934535570723901,34682797512225863111742,4863988760683451457,4863953572553266244,4863988756925355079,25680714368654209061962,23319495072034088424525,25680678313468911031376,32470161148247404024914,1267804147680352996499180033108,295012731564541987458782293,37487135036140255417434,1723408403692193909041206793310,166173459780896683451945461498086233183,278084522940465881591714915,295012731618624756815860836,2416697142818690463010056737893,2099742175634949512620741104744,302264663006639271734514795,2436534410725430145565474788461,3819512132756706415,25962752096817538851023880478266480,2416735833167861145145346495601,2525695107773648276458404779122,2416739461273719756116578145395,4576066273292424309,2476144861072528324441068770423,2387034944959824477513550009465,2317670402008627025684533744762,5709671416650001251793502589716905819424724091,220051213280179667255104636,1225164080639265300100519707882540241917054,30831778316589461103425851427263617,876652457922480888053030808766948027667586,270825064199759061132022916,162185370066125326029101556459362981001,2525699944067294602927847085194,2387034944959824462117971301516,37192960029468036306062,167502525477800362327216208234809529489,155537688445777277235920120474265064595,295011698492852656843920533,302267467019820483630142615,302267467019816075650634905,696973397598874853089400212353379520746650,2416739461273719753907621893277,208703562655783283247874723706804442273,94230647970,156867889997223168094090569998993855652,63810651965122397204138449283530167464,80271873193,2476164203885642158507327034538,2525624985795799388758018593965,155536227646769579642156153874609476782,2129510768264001333967905723567,224883226236867782588110000,188613679680063543058404529,308312391481982578569745586,2337456890013122228009368130740,264782796933714012697236662,166172485977601756558102564550025909433,308303831273901288814613690,34978161647371867460795,2466254644403037672546587514046,411048357058066173695497408,270826835087190140470203586,290175256011325970941252804,166173297343346817027320409715485775045,85080734004727866412452671873484854470,696981374102783355927101626065837685740743,308312391481967185406956744,166172485670591416561234960056685761739,10081102089497421340724027127547248812059661520,2535592586705838537851002164433,2069153403604909313644324564816465576989907,2971262836539134610507591455956,304684285551311819914482901,28883389355890008650011861386040535,24015403004543045831202720606360793,2218658173032206651438756926682,2416745504574418062178744145116,2416730997464582686614689027293,3763492480381300674281539540193,29856974723800044570495395517994210,309520579431788082558932195,2218658173474874466012257719524,3921925832277013384419533460710,286549955535098258517791976,37783490024808610927850,32616654085183168976107,309522350535433726526887148,3109852882245806566348700849389,2387020434897429170862703908078,11419359166853939276727489570301692967058806002,3109858921414632362678089487604,365107256982870868519884022,4040787420632753455921579234553,117291216067217618419757989511375169434893341103373,309522645611320897482626319,4107742508908418320,2535609509748491449034037269778,309522645611320900167079187,2535609513438380746312258524436,37045314008291889779990,295012731672674566862411032,2535592584787124932802786137369,32911838036754411623706,304682365396367954632742171,1328615238961551985236105982890215088198940,2297893588806168727225953850653,144902403591351316127886677234905126176,15172846946064592977805315045987619,36455018197933184128293,1285060426603059688524797302272658282255655,27451889966313866499369,34831632655242214118699,11419293828651806578139780986464524382600303918,25962752096817538851017280992875824,20771415994624026314210533200500017,2159214076980386613859214824754,35126023839124121130293,25962752021863400093072131648689462,309522645611320887280112951,20447154954256206821151155791467834,2218613433034261641730739705147,2535592586705766480249178592580,11240887867063642683024572968393409881541842246,295010370201167567220512071,34978918342278345528649,309522645467170511610942796,309522645467163914541176141,25962752060549764262578405214033231,309522645683378491520423248,3109856503562993133419739551057,3783299521305176813237878625618,28042438110221288936788,3549179592655148374,227305653569584767202825560,2476166622032429292946103637338,25680714168521618855260,1361289658887129437629985866436475190383968,2347411190672011249859039204705,290167581445112009000785250,309522645683378489909810532,1285060426603059688532028570113119282402661,33208084954392925541735,2476146074573644942872926819688,3783299521305176784648696468841,19230042004891512724025267222091114,19554590269110882462064580295005548,2416720116099134423836301366637,2436561009897618968197820126575,3836152894397205858900489783390719197829010800,309518217906306064357266802,461828554846816746537981300,1393965405119936693077053356525275191317879,30992789678531565876414268742538616,304684728399169200084915579,19311171596153290128352630305920382,309522645467199112336872831,301058541308287839143499137,28883300220580402643788181124978050,2535602256193645803445099730308,2466275195846841234865666266502,25962752021863400093087530717975944,34093618750726335108493,11419337388782862093811134613520950023137662351,188614860848215382859584912,170161711735163218228594813644361831826,170161387157184803759436836566828193173,4143813095423579542,25962752060549764298589608973473175,273244834714925284021343640,2218658173032098565047700034969,2080011867345974132072969990744461946951067,388084079850297963568534940,3773395991840137655824617051549,696981372966780223431342817348940668376480,37634727000958949561762,1792746344074731647347022763432,195869006944570802757834153,309521760167550372834743723,555407955725550533873889756378362844353965,25962742176372263129399068762052015,85080571794990405781694210867874370996,1393956101173092447338212179355307548218808,2466267943767591010989392139706,304676020545159103629891004,20365421138231644363140675460994494,2515784337298990635059591910847,74445774203715787254945616538280203712,23909772878988867474881,5709671416650001251754816520731342320740636099,2535609513438380730910772794820,5709671416650001301324402345093825744422081991,170161386850106764802222636759857894856,32617663014660034663881,374785156793719442013099467,2535592586410672580881959851468,3070240004454149668973682398669,3763492480676610709049088316878,303470489178635823590806992,135596509794256877749549948823650833873,1383073708244919693518825412260563230987732,309522350535433719547336150,309520579431856254428026328,34535439789602838320601,2377133843235320667687986533850,275658110444597381373498843,85080895838114635599865756829499790813,270822407868612443466765790,25962752096817538851015077942564320,2337456890013122232409830594018,3466348180898894686956422927844,19797493857452180447155474391045608,3763491271455481086042254513643,85080896402679367025142574303210149359,631635859755516942799583184777927449515506,443686401555536114834609652,305893801954896804196718070,229723357652873638582654460,32617194543530491057661,309522350535497504375313918,286548036172994667250324991]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 57321120345200272947085743550688933747852902661213630270822846190773343912757244249014927373163053717381238913107697309352712403190257865976371059831965154965295901282306392075711836798711144247969433585551080089698907895985414477122755971034270096694151331210397908788011516353403290922311610015189876139703013195354551252364821364181497901137202542204137462765816779622025182247058147583261946620204856656396048990634392033856024423503536352520404542008670405496489171610304296425877813507975580522847988611827875355877239214663643891105610791333945036136603508644419792986383083888080358172854501656020127080767465998197441979899438478563531699817456872171057730774392413859465884756183131135536451525801348493446998912160562801139314995786216929697824300755181735148146927175133575098982595035209760006944904804290181063100719482052226656994832523665337544051645486663787816353497272735956003810606417184316541834877950663470387349505725558048455570588324763253437832391482920284817784509407978454502264339467349980221725453360019954022808411465389547595190075072073990028598593688498895257194463115504235378323300736775514959870609385306183377349198914510601900301443417625874224159913199709805175142685935289798822592129233568154181607709136422994551767921455824972244016789094985818550804810751661177645824828366062904790649356005672850806072776859779590753011718017371627373788516443635957589639988461139832488346446613810550596185804074754454159502152190517251712973911200308405064299285488938289532988947445430979546184377611661591877058456659123202839818277021324824977362323778167398439840703431324001225211757542590314545575888919429589141733700016620766429556003791081205728341964659925161269149339051651933455127854288950423892088200450104650400714070401979320809744956467383703403576041269541988933535175897401785952529923468071491325331215177687283075982810759071405969015003083746877581363212511190312657353944951784552614147180736174536980121848374401501514477532695883960827198574042518548489919638291692143558864183085459474689828788682887558900092133889310386175310337133106404808823276085627088070120056084712237637051835414376461598114857388049284634438600160758380026769880171378292635217982767180349752897499638511609305104129486433685798061567846751794937448265762159649463304964851312837510314299292379055326696851341305665496020435984681901151760590524660988582342596496477070356413836752403179796782078073702851658317593871735218097723769565621557116903848535391376608340228348858746892010136653350999997774470858936724169340341474287348494921005806885230374128616262503335592610172047615338326645902143450894541808055027156852651660904608643728500225493560980833140665821901384499486775250607963136210922790158613484660714473451822752507100169140687433013338068092407584195792262370495580439288034080848292124914207078572803574401608198146608083325128720871958024189549295698461738511592588135645171638225772191948720657312386057399331839239358453867610612564481757135904642888414692510346677742500848225817037927843694801911849742086060034102839068645658362844366300835326350026337372449109875858972697299623021259370285953245518978100564643090492245211023041941580403310054443802005339928979923482907680631424519169298005002549749084290511625990224229784446777449744650962577098789914536265419196050111758479111415557424718177013770874119909394354736582366365468779207014480018650356142843871800548511554022799208856539029282199111933271576508824208730628214134634723418652618032341219247307061933331652666186005596616525166283167941020035550647201060497473674198682966515665548245207615655645762233434817268854706740519791911422227640163072300655161444218924792012591383508358919442881215806507890435848411229618482377696147713966719474713493360658530129647497600521450122024328938641718885893868366287418338646589185313463495922629089794344341900079662898209491010948848987595725240170512777958)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [170161711735163211439886749744585643521,1604558906218305766707298178563,305885979526585640750290436,23909790886787887797765,3179178727911263133164805330439,2535609513438380704522493203978,305892768721132856131065356,2416735833167915194939288622606,2535609513438380717724418381327,305892768648932309475399184,2218658172441802754688994383377,1355848464654430051047490533063173717497362,24015403015424706445376282373133850,1393954107331098769964994128267992655336992,11151712112846314364934975364545932863846323748,2476167837747515523384649160229,3070244839271966386558696986150,2436557382677474330519436203559,25962128096456822802563099775243816,28558890586300848794977315641628201,2535592584787124941598610724395,2535592584787088910602568504876,2476149696628070683185024570926,302264220284781517201020465,25962128096456822802563102191654454,25962742176372263129407868882032184,2535607095438789189509510108729,34979170576848733148730,1393946130908349612467946705881550094341691,272040631477986096472168001,11419364598742845947864640156965083154977003078,37487819466748268156488,1742394604828461926028754881976698865063497,37488107906035924112972,25680714304861597832782,2248773312146818621128288048869790425093720,302267762492004611255801433,5040545601560716992998840440027482803316921946,2079970197102013431823213237853,30992779768966032055331598674663006,3783451845220452324605416937057,285334093019179959473772130,2515783127635283258476688447077,85080490189924980418096507144166086246,13827159004460654736820486876101890863656539752,213351479155266679680882796648219743855,1393966071762413254568725784150021478684273,170161387176995477069626962895728023157,3070166259093691409269766526582,295005647204103770776639095,270826097397764715659138683,74445774203715786664649797383481398909,2505882017350193135371082405503,36749301299813494134401,284125314881608709078587010,24014927624686742370886763183380100,257528356446190115056555653,357850307612056555664676487,272040779520321841877620361,188614860271737040517600906,2505882025615091047742397355660,3070196483124643542324197758606,24015373314535170207209913720805008,25962128094038823589387852846208657,34978125583382422361746,24014927634359182107612508970030741,478752777568851908727477912,34388009943404070901401,281709381649664939238495899,33507511276721658901699567054591644,2387025270895963620950886192799,13381808374877890243751935268309838320681522849,2535602259293131190783443768994,270822407382285270320551587,270830672082147016885278372,252571494337873805696005995373471340197,2069065681615862216261681204171474283140774,2535609513438380711118757664423,228514579497248394639709865,27894846130026611873451,3644650234838800546445638768301,58491062406781639478676247560183125680,3109856503120181183866148918963,34481304688683962324103680413308596,253907698650631610280138872415893886648,37192869922289237235388,33797822254624552359614,276871759909884328860096191,2931567749578026543114636859073,22717170333583424771511195684869827,32616690140372225660614,37192960029470452225736,35422018535405181605578,30698553024673011177164,304682365702623716356658894,304682365846738904432776912,23319422840687685048018,307104349412525485645633236,26861720371111921391317,37635645810052944598742,35421856282648058959575,1792733045892301342618720016090,37783526058003408852699,31436639006588096059102,2188930684470542962700757898976,37783489989615380240097,37340461887071689807586,1604558904890050121407663052515,442483380261466868974720740,459410703171512495842432741,308308554216915279507199718,308303831273890294772242151,276876482798848542256010984,264782501767774642820323049,20771693307695065503735883561309934,20771653668225480265546984024053487,272040041236183747312162544,309522645611327484350404337,309522645611279105838257906,309522645521233511772428019,459410555597559907776632564,301055737187024657055356661,2951402603913293970901254084342,3525804362961725590651708675831,2486073775323033812326495164152,3525793483957514632296224036601,162181069680248262223097648416061003514,1109328479248702872074074789627,1049896472307865294177635112700,165508034338067274143234313648702625533,2990941722028486155076035450622,1267792054142494204109090363137,4090256657200985375872209491716,24015492193048044501874462109603589,19797890003100454939208970683389702,10304553583165017528449757380318983,10304553583165017636569135665092360,8600633083084024112648552952436489,10142324032618538864017868066002698,20284578701906152033814639065143051,7789386226204146541703005213366028,1312287004208619690570958978635682527713037,9087618921352024811390322480584462,162181069650517147179861609111366801168,84416120145510086074261989878813660945,252582202588480234453816423091140695826,253907698650631607918955630976775788307,83085512698250258351621328679371314964,57163132643667681455728475384666265365,85080733846238899944036504130804291358,169496854308714830139764693340192053023,680645826161777091258467295845198891095840,696981374102783355927101626057038639699745,90989450175546810246625740669043580669473135138594,555392668548685893131951695983097139042083,15612209517943605191394862202922440310777485092,14317775398827192630992840816747663542198671141,128617809089700860333219428829049656055407378110250,1137445807864647083870656279453923267145172274601891627,305892915610443749014705964,37339633152170874705711,180796912904545092915170873944362456880,226095842306254599969642293,2505877188731220968510434711354,10884048715314325628350915348443376911242893115,2268132247813176961412035647292,2505820363018980637599341614911,220047522994438063445120832,2228535088418015971499210839874,1383067065512405376094352912951174004348745,1355839158516491257757739176835194941216587,309522350283243140362934092,170161711725194408983950757344156981073,2535607095586705494857716995922,6277850113386630585683519905906650463059998935193440098139,305886274782577214113617756,15172975706336231232647801678468958,2535609513881102575485661976415,2060180080992452322434877003618,2228539926335264039821157898083,696982703574187846202461666431055875577702,691534862065506381993547226121776928298856,281713808976379604833343338,15416364608281867225941056737023851,568767850125938101635598471981375097205812240438925166,69429624603336031361067983527409685141138795534202,11419206696423722363095942755017881215807920022,309521759915375181981063063,1743228743095197694121862141849,82218566838479671345881258259142988210561352603555,1842262738935684133750389151653,4659343235076331685799346800211446158886702006244729558951,37488324114002409985965,766340586893992888880409836332724759972992553459783599,3109858921414614328486222698416,309521759915375181981063089,1355839158516679454867298910969048341551029,142243623358550576223581199858173614007,50222282473774241574167292958976851361633266490000972064888764,224885587978555571204659134,149553565999368174913347941166700074947,4659346226404317260092984284220679686925000061541311584199,126291832634695676591925466907932497866,82219369763317445609812387722598224954527704192977,3109858921414632362678088964050,76738991798911685016038167299531282260972196413661281750095835,573444107519332193817458730356514839900443028111357396238017929080119751533619317443866112134636035250175]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 105368113828842960188014958498005515646099770951747859911794845935090272369147662123020270430947936362441846776973422449435347481906978992835595437804383642744648840546414539175961299805409066866193431059806337008985373433328128588315327581314110964315459399842559845277626385889764435277045437707330987521591907592997346204769155568197878702450971918160672901908500929721946630104989751759119282353790282518136500245181389669595245985802115271849954426404161558981057556689391023147543130575674632843713081888465152356561419116376856963457858630716801990224007701666317344927041033690176244678943171288879217454366597809537265409272629073727329101072800107624229821719243453146119789808518102425102895861739416306816016604304213020917502882386249360209252340134095381269096562667825942933826271895073756353674992357021763448671941453186726954967654399098046436480156964805511947404428395693287161111814227162673412686180533804396918856628820377527630040641369107571202595481625530292991214803000352305590543531354727756893441692928777525763846706107288372850601201686552526037965906460882999025698444482157850639429173083519284089095061615595178896497188914670721407641173613535947654633858322200865914895401229968966200087515904154564246892444847664160164393505837057964687813024911839814018325756022474677514959005832597238189789362278228293243026551686751348456878535125785903318671926483223622911185671319029443624760493980758082638358682740986385207560139341794882678227542706283201950533039061546537248580900030246553295933984599919467808729113872960539278033701561265448073169411687352082438084539943897585703445410132293364302692741889844973369107900904236097698823345599346396973656215443705995580089531302000339638697296256184568965104930604214341957865211357119252939715835310759240634171872074852736269941321853763006770473547015784942654359711079417357559754135221225971274624122776283041406693623735662728976949860295678190139387528765843340079227741582475561453226167078408266763698311407181365310953135158424633403480107843943961990752209336568706815878534392346263600740342515047969642627284583046691737046812250217203283089513837675414818488965207130394994294145406609896663257001013039981240416164935781629015751867159090967908765405239309385167865068678541685048546941439959751121968952649143589090894084596491133577111200028157078538229143881331929214571711410558350508742421383631100443635058780855021737260450758433838191558562499526593495312180204446116697645989371268251537308708410435075230710851545519684185468669994182587269045026254909034461830300414122675527568742959756292742803119560025597933763743263463536763664159797915432276311639150784659562934423600877422148635361701114609316936023084381755032628560807751490589181524583388064431702197792179069453085459325433768207512273683331856580657361947043475444045514153692017764956451277396680134425070486053331889005252158770812321071489523212623280863728044533688572216411805157300568745929304560395046943343925314420460291268568934847905482835097302658082845908933509651650463972012054703397770231626816452516729712113054172903993055156475980941403363858630228079199845138638765982306012336070050449487186414012601531080214683248068727905820062626305680767535306702809058058586833645198160857037707442193030134511841458490130524570442919881770286341726628686778440562993872221307448396594602495554976122748936981557191671912399245630528614992644202906530129713919225072835644753068442524755351154324263408911686921470484329711223221958191131386750695965883199791919745736339560266973669310495289575282813043146569259084557370732750712864152241945040574086966783965254380749631453291749133)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [307094018911444295491033305,69429669204826428422314266599288952295630836734172,1225142812747953741812305681068499315595498,165504139639996363151761309276721518873,461847149182795861154797851,32321794436768246929750,24340129601038615233457584094714200,696982703574088819461061451322750323267930,281713808976377404467911004,165507709779868097517980824092900464992,93547211785429467276546133762225044518867244423544,421299188138409021004714777452321790731986820124173609434233051540,51428123552052613554495184155450572155561706716470565399304632,15543233679286778713166938463767483804437845057331039589087406175877629426493027129804,573444107519332189338999560714049798206429533462844375359363306903286149780074178420111853261403282348513,15543233679286778713173520481849649060702781349426049082316742558669206690840141765119]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 683857853200834894000881419736582496568961153891732065886305402148647015968351147132639099449079557633108877164745727497041185211315828743969991780873549220471655512195889194133291887414776298951205934258180696823076223652963711443542144137684929820266530872752529907466485410311309776272336401051675924975047750548072444266640638653984119055700952590913345243850654130069644595364134306772176461130369861736380189808873473313171931055118994283261216850751957416070419043397736572266405225426640078597651030926026450212573133858272666841088451116627357695811024681906740647338442713946139175353897438292508182455805280260444203065599800238138690525758352984826058910394065309226429200109943978404625659433086027842708805566329943158277706758372718742169383670914524776647016622005336308628318907525770016816768396358497063992512930644133633317270214204358972759631103637047116313256960297445501680595276290748195257020765335809581618993409977338159465544249251983020898209129333198350719140793137258537935001192388080063360536729927377931517060606707530825402889440522321259558153235051363182277377791318776617655802361152301882298624200466532705470078263438142217467011240886605819689390322460081653689057315353011841350052914212789953301135727593459752254695950533742391100843599153472385980958579747086317327076960668048933040295687514741492993876814226556057838213393383835682707117637843518209299327712955794832005863657765783170433556525395217560343557094590616192967475073347589927078598543148315283212593505126946912004533992950546010790080973141316703908286668204414414316435153682931209080048529382514003663204756176416792349687614781113880185037548864242849711059303284058399174281954991261289054509362837531606229877258601444444269236792522484900831875853119574163523592092498047088651258994097068892085098055580830018417259022285401950212852685728825879353385162473132806091787718480085609772668299364860674581555423702758917408219594175944885050587031802014013464145836736327275428281990727305345826100987163039480310773701541997907381917971396529358624785465708034571542136145934378165724567098286691004231388654507392758691755036547560128339109530044223497645359849733002878329346325505990275471352426484438904118490585024596514088083218833694132594115889376842462499704472350755381985834742692437870458003346728791326878576142771626719707367760558017870223246474348089634492459342288674614354411844043026798646814221839112373230855954580728193929154651525599325224890284752497236810785207345337248320168752142254395801213887249146540519838976188254213958863039021507032919672880767083968727573600787964604136031799844110989357584248560914153933137470512724640197383067236830468542784110956183988787532392438410493735667079554530874105946495906495141077889436714037355418287386200716787349579852686722702399071037544487288934075796800181479279690112067744301600)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2476167837747515523381427542555,295005056854228226041059880,2139382856949714265776266058283,696982698705854903083654755735878830332502,3070244840157428127491186432619,35420847241015636302444,2535592584787124932802786138733,83086161893841705527436692252888701550,158853131347909094924589251951685048943,6277847113287672509482819943592012697980617739777602230896,2169066818277832860359635901043,272038565226472660842093172,10385851542738602978499239236573840,170161711725256063757578830718813739665,309521759915322405422930578,430393531643407235837729428,19797890041790804217986280237177495,2476177510334213595615309437593,34536502762275232357018,35420883443539787684511,156867889997223168094144632985731603105,3070233967941727076852239112866,2416740668871193653455987448483,374785747035486605189782181,295010370147117765495495334,461828554846755158048348840,2535607095586795531661597350569,1822466577016127052733388954282,2525695107773648283055474547371,2525695110135119790055116446380,10385851611655196043942966307625645,3783299521305050719057461844655,37783489987422799665848,3783298310312817347042902776506,285340734711847580704873147,10142324031407546594694035724638910,2377115707429132776194949651135,1306833179064121059883355887641496579349186,309522645611292308568742595,309522350535486500937538245,3763492480381246611295070231238,3763488851832612105955277445831,379621450331966117467986632,309522645737445878182714058,305885389230764286928853708,165508034357877941549259241934612732621,295005647258153567937764046,160191284663678515975019082395018631888,25962752096817538851017276697385681,270826097595949486737201875,309522645737434879845341908,2505877187107096842091067480790,25680461966938727553752,22433835080338885352154,290169058301530614695238364,4169507788863406813614909299421,2515714207646557479394593348319,22433835009961551174369,37486918810581583502052,23319422911065019685606,35420883269812655266536,307094019776269566512962282,1230603282409353191006350967718170017536747,1802636564730466371827248962284,20203696714369596246749858442812143,2941500285440398139889424538352,696967412583903371714232239643079863737075,116070898748993955215153909,150905753736704127701821282953430936052896224910076,291385954105731089848113919,2832519253416520878227651762945,309522645665377289028508418,2535609513290770771524779252483,2971186667866800910915966475014,5709671387402847277358333035455413774404754185,2535609513438380717723344640778,2535609513881156653874959260430,20771574470293638699976293981854479,170161387157173929478655217190117972753,25513133222168874695677458120313057114057592465028437794134812,25962128096456822802563097896196893,85080734143406172115689785660422920992,85080896432393562271902303833058974499,461842574390338157274929956,24502240263407307255064124298730278,494463942418609938515958567,304684285785520993186749224,2535609513438434796092506741546,10304424798714567805537474441616171,66505283028040727906855855776673368771733427723053,305885831898583260891945775,275666523384999464892767025,33507808469383043726390169877912372,276871759909884336914471733,25962752021863695240961919449340726,2416716485631804297076852038455,11419359170842271994150201006772151561535494968,170161873994436420517592073447528209210,3842681952546502449131768650555,3783433712218764051448315222844,1393966071762472687780312526587237726493501,11107056169294772185209046764598586060370221886,309521760167611957567560512,309522645521213707139390273,309522350535468914121022275,309522350535444721643166532,309522350535468915193944901,309522645665370679878851398,3070273854377098878590574172999,20771653702075403214756600915827529,2535602259293131190792571591498,2535609513881156653861535980363,2683990629285135320800701913934,29856974723797830474765014058441551,230932430686051698616441681,2505894110002770297798628612947,2991069877462884628882886171476,85075865770817532749033080858889460566,2347411190672011249870581930839,6958300782324171266577466914652463960137276249,461828554846766162560097115,17039707665120274088873382851348301961787218780,1747775317402283200554601264791981019765600,2693850619857224027070871640930,696982702600533162111968560114199327710055,23285474029140240649479316111661931,14686178061553964918808936002231149,2466271563903627561574280108911,2416697142818690463012472658800,220051213172135061398166386,4090275999424091667344141687669,253902021709162212166835062,3070244840157428127488770415479,1377607923699807780424134752058422789544826,307093872184388361979370364,516719769405069993941230612841532339605111584609154451391260629890,383170292933779820497694561782765244086701916571966358,29856974723800339592247008747101080,29856974723799454220641849069542298,2535609513881102575481635445659,3476289180570295207458482756508,3644650234838854613822638234526,849415240650838179300410996046792847661983,1328619227943643237373080599403359978265506,3109815400085126236027799542693,5665004554150949560382062998884515370742193063,170159764376226661377595727948095331240,374793864827864733374978986,45749042318667342388140,165508034338052766885824985508929739694,24015403058946036005546125238115248,24015403058946036131662312263228337,34683914569881133915058,3783299521305122741461758974902,85080896402679366139698865363563617207,19148912316906225125729595191335866,605605137627333441331759074113301608635609162546789520916630870971,605577015524956008267683127116318517067275131454998381512012012478,1355847134290500465535451398909850114988991,295010370147117773816503233,473917517606792294112369602,2535592586705838537842411215811,2535573241236033231804097403845,2535602256193555731454431828935,11419337386788614432134642272214211835917638604,191033303629931729860303822,2218579583702166693220635777999,169496773129572119229017090195689708496,25962128094038823589385652212341713,1109328481019049873395005070293,309522645683396082897755094,28042221911050895465432,1393965406418209002295562605060027151424473,117291216078102665422525656852680589960493959257050,20771693310112031555103613344685024,78429725772089539681106878219762539490,849412585440368900802466848523251121003491,849412584791272351811988817320238276287460,3892272080959114297225393609701,3852657999701982128428621634534,3971500243473378634818937560039,4011114324730510803615709535208,4040824896299801541337764731881,3921982652528405034947448806378,3971500254099820245943413775339,4011114335356952414740185750508,3852658010328423739553097849837,3892272091585555908349869825006,4050728405987642972412481510383,3931886162216246466022165584880,32128881893141095034789059252591601,33102437573460959558703639044168690,6958387909897279970693017990822667154052848627,849415244220879029128342661379044401093620,849401950967306072486038748647070502099957,103688871290144790111308341024348052470,12657332921157891047415158877854711,849415245194553544443146553105021904559096,3921982655036946051787224128505,6958387894610103106052276052816319484069551098,6958513139126598181903083223097701277492255739,7871364076530253328461340161660147829195118976519001807868,849401950967137695715439116254715748588542,6958387894610103106052276052816319484069714943]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 554134097476420792852434959820616104826903165029791163896385220766297147203064779338579174853475813001351534307029417332276887778373759024166153813409178023779841697186196002763723131837835137155474290843252307417405845086726766461156466343858341499566603332610414655735006863625852163801006633789710794378083786119827791279756366439154195517357712445959053387056604665322525592782191222711542308426121713611361194072056525552202974769339834430569892711240582806117444055477257928927851923453647001058006247588912012200629629557837784492912482023398278232226243126247702107712220512864415813629828145752747776684780151460988070575397883999543606603499192156551812168171418043288626566864726694606623033853006940841642836875070169096648293952750770493184349787731959372855430744601778353970602241308570444119375342264875573100385985178875477620146851691415781977083924859043659726031896824420464513665416496429372403790486321022540359204136378798043909571333075369234338702529216602283087235047785683137215955468953164298421543961676332104121017952687124199792319367978672750447628487989214830154711151341068800151685010965390188797476197206915487573680153682642988735160189483182451622855000649693630007173016249353328896802127924114118165145539873987591026966992171260984627928000387489700355230750162326708328854726280739154995086742236081136206629987086946407332615888656912814515747331985295981305213681889289753306695138675858007311268812651752780944939065602956781548166996304391128846768506176788843938128417138050269764550648337670695214600006805127285692856963270793988649793035432052701972205132561846099114588184663421051935598490188700912348556142557476542527514596489054748318692442087578995302951007535517689124770886830258955690133542072667461551394703257481807222740617391736442709899164789626641522730931883810325937279391332369181356333174695287145580553525899780545964099836641081574321407670453803720374855777855618796774799524882897804306363016634569081836703446109553964170293467460405763438900656353236602623142949971636890817635097586148282610400499432769215862532163316010072913337218961869181403688697200405852891705221886388463565132792510931148642320045864049151090568067920446302840070805262240739852737841898530474925037422768499592426082403478703387070083895070481017367526706904598554200956931226298265692982564162519864410429887522669688154562865159774582442307531892638526294831575637055576427545017857621908234231052579986370515955765076909670360207573626086472069480099986073271156264343329535763066822707812125028305265726148864160074138768680403568049823968047501067721674808069998683070676005080420929205968691309004997018316768075879034696912924571177432117557826942068681519363598889208752601961753037608629241073940268007891087031376033957531872791215328480524071062378315965093806559181580043852631065612331761807022997381560018084075137212705619597665114857764756518920642189921290080647762612945632062263375778583135960771999551635491774327603193924305313707965137305971697644608489170069358052777096975610816498472974731407434581076443644640019307794442859049206256205328637612526809859957876470463164568147049908117260557796689511567985257336680484002491416205389061952673504743270781677435056389070851100747374111073192802945871854891153930476675999926137430893553838348609768221240378043526958178941734619412881228152976603909085120315812814950065175406984705619949487306605237907878264586547112293196704255211154897087703384203344748171485451649371998588711969380721449039792324328980246145219010373434314719161284488694414668722698404913301416655646711645470975949835629318322084739311493)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [35420342837857370807298,295009779797226828402891816,1263039895523878129441260299866224791369485469610015962404772836530463103651865932798456175680,166171430985292026674336877205701434433,2466267943766762339862671662152,6958524029490594052434101684971610074817699038,302266581756288501004999903,56377825827973983313120,290168910709783553533025506,5709682299703242670097402973287401824896294116,295005647258153567938288869,6958387899927501728364678680454292187407129838,24015492194255642137883793501068528,28558900526089675608296524681813235,92815970170697900034617737435887335634284829351157,25962752096824622490822376517246200,302259202175828141595270393,19797493857452180194920909369122092,270822407724497255390911790,6958524030821525810249477257100132283347836208,191033302783254999914650929,2466273990020326920764349259058,6958524037466935622428325161483905483703262515,2416724952245188803124070227253,11419364609377968146825804879265884634795089206,1393966071762472661178631184192247465712951,3070215825937757376390993780025,26861594019615182003515,274490611761449387114373338842778410303,31879288760580645821761,309522350427382523064327491,26861305789239030291780,2921727090159376161704480218437,11419359170177008879913799155379145361662549318,37635321559668350360903,309522645611279106643565896,11374719538242273586275147667808047875784318286,302264663042668083249225040,257528946742000473761553745,696981374102753636903678039636835883294039,10142324021732450346710682190519641,11374398296402021657743469043825362634095336794,165508034338052759654557145047929593180,309522645341069726071627101,290176585582277488735952222,29856974723800044570495393638948191,1388508921113966684508383255989116174474596,90989450219105611668418170602738304879617486232936,309521760167576760308505961,93547211899800236180552425447188943238418886696300,2525698738978325704633291054445,374784271350003903954623857,696981374102545643634264981916586035649906,170161873984451891250598169956534951286,20771713132865448842844491863694712,2535609513438434760912161185145,487100687029997315426555373994731619822317924205768915472999456136,696981374102753636903678039636835883818378,3356901735496777454689584468426147136650671589367319788518974237318555,85080733578840224238141605506566135245,421300393930570180437902167227313931733161575103892880011968781813,290412348489113273547057110150516367093183615737083751646596645556525291740671]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 9732414572117063924016488711495143785219161021562117175964066840416592821671189368514717057327098207561299629616086459556065954210903864549595299340906717614629408642821327135518666467667002746107443329855812522640455146066462463530493358137688498160811779769265653846558526224743894855153354009007683686959766433710814549560306721379122357979837611275519624728087511315911194443417555700124700618946280160500279633817940849660154019071693297759056264143296142659878479701156254677113111813453711337488642724338064876724486007552572340684234995811096183290777920893997217848366423402698936410368850941857575968998738101467311929408345259336768060312544281141777370748477655545908345386880557629782694091329965038691742436178114745802927140496754686451931682143766349482919552733353085977087048712825300430169302159712365540538556529319102072508760923761428906714889756277009567358552272593575018171432308172149117409131487627133813416806250519019431562600284996406436289958503789552196110093260804784233625656463194684208332019191166345406471800026055609598795943866378583585517202389681076896998663888621220023816720027450642322178398224265610686543157107456999207105021907127625586408044587166971508840025381456193081503980335738748532733534140584087796314894255540641545190850443586996811341799204388109854932346683666352470381290173017403784031320082284980235749868418861791930811106253088537822354400657563507111206595452499349160446716984311684028034224332192482941390202872668145281090717859474949759260812393845912186356453369275279258732532119442537859167991932198468340030324953046483211922417219471360741561117793397520742866056329506984353339661897781546673463444228747965546789923622830880775090601743734193314844613326095731063181599003350266707057175731966321358756812749493640110513226793354425116410021537543298036213755229116725903225030928773669190171166444181075139312385794714716924701207738793185644932218309092493238241337752110109174258952884183391309844472823907072236797836753711856306973463175266181756199436775338682181947690166366089221121621429568840036894380583575995405779299793921496078463464908022765129595854594199176336353113932938858027516851061714402357852810935093368505736639891323037012916502467467736624049510725712505612515430660415035660220271672842094890658760171757067256949892770736458568263012287104069627832553491608634238737819734116368419317127278555318394128307404575802028432809006737149848680950932082319749142743522650927114817541781019517193660626487247539442880929195969476711770644769401898756905192541764226205674357121881556026319126357320503525604328860306650350584024521417769038823305716477581076937565029605806344304716334107486652374079764318876351298948731072005698059242631984819722507224749151595811284980678032162206414015508139932055646437818067157733222690387572964556188535856085897066331898604244545361369524613468182875641038337828448316752377356436416530909138813198686917880699504832536676961141991767734970879142081440175842131325230770353249810935323324962078416930451853780976826070621470254662310309964553905)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [308312833789489383155113579,4960886911180758387780826252750279321341454078734091549087745460870767,2727365992437775764586435475364630521401264459017099567651779359250797328283344511,229721881895335532666101380,103688384304306522110321333690000023173,849427873185061764154382066808130265226887,373643101703520134078226061033760295956058526049394143809001079405100656696970,696967412583883564674636817351792330415756,2773151323824055724554484129500,25962752060549764262578406019604189,270820635972375050818723550,33059303885337755950816,3763492480381408787072150281953,257527913670236370182446818,3931886165906009633920026549988,29856974723799454256633254908501733,16949807849846022768095921605087410016044850921,3773530191904228770297868197610,17282643431280419404746526927560430,124297503803767901444785423395356286728,20203142049525213603399820840279818,1393962082942531727809469247803142840393484,57003113632634665070931797894431308158564154154765,18499667235662476670417514005667598,46773717399143044494347480686372710446607534792511,304676167740719142908239759,304676167236186240122658721,766338759615511000372458059012818497306999785748570080,10385851615274890025139938101010401,93547211867127807662653571656838195366486313148386,3138931044100125487893367404670953082552917337849596256235,259945322245334287285592044,30992789678531565876379096182628333,4107749086650343409,1634276720863646549063301472242,37487135018548069375988,1611680981854367000052883626449028701364214,210375525024782773476138999,1742394607262568984937386479623791860785146,309521760167611957566513147,139586609103241462148002077285587719258504940363775]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 38070828898673065120409592097985013107498872910690649405977137840162974520840462750719688495891221828954707861052667277541733117059456214750922921443339229462689572287811631175402580083841838014437549131474788077359984559990949149860896706390325473008463213938402094595017663876504032630813088603480150417363024438220901936598160405191319316825175276626518516133223898406537948996525567834260550655582150224353728707934939242194771685748073389703170481393722012636739949943467725991385832590949342188858537105651972685361708089614048126499218405341252094653784077572506788056168932527156639334484101705699084812193951835473436678741756931361972906615988050231850775289832744946943138080240427368297399735409406561493711335966748121507372053908639771762749651902967529013805417288293115926902864133182227957881937679570452866245623967539121973937580009545002794383626668657912468084497086551102633323525801082375780498449246581838743987948038985056029511687445138152929264513953776742878101086241882754751513807666328436355644092404455311178202412049131084664668103762369213050373685419084541705375796266954378319021464444050550968614566543949162974672902139597923669885736587365716859713128067322997965918880554693497148703019383123007669339395676431719207348638032554551043946888262591104621495799186604410919525514459639826322995177278645769630336081564153694010410128569055257784238700501307264888204147727404021611751447954771343994087872546849361551139132560195696023778205739694449684294060072275299630832840253024634105050703578041672850378672180569322880955792562599464345034147842522227698270624112747878235633231462331724322541781224731490062404645117208137638168731273818024294388539327553493475691948076383705249623515236022582628387116963945743274013525205317657453315900323316424809981116998277389303662269484587318498048208958563806098143033593210909741670078949534731365640102841813602123496569759307918501168294780091590726432364776227888105849251701592304766859716011983447976110837675871843557512546175671142615199207635817223474364239354370025263051172865571766842136864765079027411680103703979942793625982447098469808149520816037350544239973108843471225569007619329500477639438945442120603448651328473336084543794384340992195869906328442447184416508004737689645979404790674121633273655876862843605105528988374737846915176190689717349291314366855836875651543724194471023888047385064419705968868499460242277386626818808405917201753451649131990629541658374492334480053585742598644604885822695165957944573271269757799488925207696077463522701546112967124015126185209433402974398735665780509985246115923351884166505148255919788484451516686262071209479124448852897058104820274800027008431123487637430724847182954867876515774878548354420166440630937808416570425626522705228662002673958898073693134522270148536636867919714637453579703027502503117292828680040207589278998789955565810023623321815222750724698411445062766375110964941773443113713477733251951586602811677141838878945719753789)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [33059159596418252709890,3486291835015143846479257411598,1393958760278249887178221021078019966640144,22716853391916786698027702912458769,210376115320593132181921810,696981373615767788967370575634326090686485,257528356446190115055902742,696982703330798950301454735186554700963863,72450228210301701258760147431847206940,1611646417787993512426667780920270888542240,30830500685095894815801069962928162,2763270775757289097641868533795,3119751560953744949054744600615,206047540553361057245848460719685935145,2248670961509706490331322045985120718823471,2535609512109836822241314644017,309522645521220304209158194,31436512846421143691315,2416720116099134412839306043444,2515714210007740720829415956533,766340952269380410300386600911676534176365888523870268,11419359170174493861122946348246575902503084093,11419359170177414528105872188787624306688270398,11419359170176440972444896908607274838626541631,11419359170176927750275384548697449572657406016,305895277099881549112680514,36749967916137334841412,309522350517430324744298565,309522645665370691153436742,37339525052583531094087,308310325320560923475386440,499298908349729660140625993,20771653705709708188312404438687818,20203617472906831012519182473240651,2931578636846685117654940917836,1257880076069948437562737533005,2169098254481609867387779129422,160191284693422927431077164956466946127,2535607094258377719380438392912,165507709779845124238005270609761542225,1238076662809137005213437435986,1257898205234768078945442570323,3109856503267827205044978917460,15416433952269241792575318232866901,10385802025136883935279261779664982,10142353746806848819267174078390359,10385831768339709429784969992773720,849396633568376725564307410851741938360409,10304702158946406058651975116922970,10142413171556249846133802480869467,9573941134288273868821874663759964,849401950967306062814632191730037104451677,1388476354541212878492315104092577715855454,849412585440368863325766440485143089291359,10385831735697826784416854743261280,84416120105873029470470410794578518113,85080895838114635157125884663571357794,85080896432375420562882314983457562723,8118320681469101571987377024493221618966732900,6958529483312086994286053343655523115944058982,85080896313541645765621162123046723687,83086648671663730686843616574586757224,83086648671663730686843616574586232937,345599705091400410961537168965104946951281785799757057060337180434563639058538,33797804233626825138284,2466261898843615266239899639918,6277859094679255019646362446326451353184404684843965620336,871576285513700948363704836210,4090226434055945436083524837492,1018241163151822080064018769269469918142582,10385623761771669292130675460710520,849412584791103975041684476948250951458938,10385623761771374396451268792033404,85075865770806650350441064556095119486,2248670961509706489121953486469736703074432,5709682307679340900689149383407087100422398082,7258365855067928365268638342530524085729875195979268038790,380175310703648249740319280444387830959365997758029960,5567716087453367323848993495609764029330827437087783993966790860546186,1393962083348219529120825296243484200411305,302264220266747311642550442,309522645611285702908027051,2466237717670549623838492696749,11107083392548415220748828912076822020356972720,487100686735710272689680031456982891259696873135573359212179431606,297428516934256595875504311,295005499630151183516180665,170161387157184809810473302498896388285,766338759437045149087634988710963197771365654798934208,139587233524107021248928040063355519183711330738374,26947437600780409290134791759129987108336239019340283760055355715661635821,691536855420246821218119108112420023607682,6277862087835411067491590391123987024045165383515305288121,51428123584989379471981820539451242464188681542704675507020274,19488553506449976066517949766145000717307799135165470413340605425549716559073590944255]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2031893925907912926919936512989900668238142788302740371236641531017347955202604093536183992061200306327244156502125290745394581808408562329923505917056228051431623796376495576830802444072476784005314892741430645824553923788358546101768536416995574129462408527648852795564705545044934133122692724165794877357062108210579276485553260375212156809952010161383886568929114045733652866718188923850857582164187110875994631725375628094091021199371519189338417513844148488844904495810658421490008098488593728066085749700221571785658127338446363406778129486106424199787395951530009016839630393944305709021555256105790740068270330744580533176217643790808100594324033790878270831484306922409662043502256921183332081058458006053696280662343754453540116878145875067168455228223564142922810262143425302572616743819400840563249039064780040286065497219828137693261296993293146101279887223656209098018382420169821584054750784749371790101948008368093764903779859299225369068580172144226970546239485098745641387021482964698281664756872003531964740317027087938848624182491285552322981037683831910355528569297830658565846985429757750459436984781340682332574886054097215121577290464576852888590524959475677920635816951113608138359367605424326896217384694035644204176521868507497709808371276266745165534769289085917520403323697318555930919188103010817505317379915760086341489342865017501905786990905380013980500136066984557095170500612096565371346292999719683538060631717764262703334349188045406989791453135991874907977471246723551342856839788801323183038148227725923105226215212874977584548910566631047428567727029709364902125878992301118964638668606383273829879629561603515830215505315633752062682531735594052721893419643451039024864498363029933511180464853771370731852961345251723044597189696952084079063098276688228074539252300777203755728874293635918668779447957760868431742641229156392195039792619560788268784427058387156610137132993622697850042527396778892152470597643242737244732538574104430565872273547401962311176731753521411320338419134477660842083819656082621224829719666947089491413945535122234995677465618410420720204364864720812544685959101711572106616963248130021114505926180880627067080321889548848618457015927134188083928176965713142158379609908509710912277495678033738422447020526190837840551964280884659944584946101711663238351388026341260982314290178426932507128604695417148382824722408936998276581649760267436904669903118903189013414514501574295402274614071968831605315935016827686210642848404883206895655405233229028185164182936968282390923803484521117021924735150246573405876001159821274936196580482055544595934276465177537703227033809022020744072134230603685394929060401189951235079350148017351266848875091389706059586712813208645641600611977109892657841164711948374461105772912219255504521192693008091167454940763309085002773036603441157134745004343431117684631841815579091472586228108960727092547408165222275192378698357747955514909980370356031743156115392008594522695629363589637646206080519938321982480242506350795210899970228499359472629278837097100110705217456714754097213239922602579717700004934016579008669101157903257207854756991501530183168470695817360385014525921)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [267786434279581358457011395016756678132735083040753947676457798127595194294807,3763488853160777663870545044087,1393962083591657961967397348162566739599994,93547211845313846942618433764088116757911760151167,20203072711582468278980293652521604,309519988901836724865344137,3138931044100571780500984018766552178211934074235711267473,3783299521305032704646066971284,57003604401506774526936707316375065249389517939349,85080896402679373814427116549086618263,1023686345798863789622151651039031749124764,290165219415158657712530077,298637885547795384210629279,93547211899800236261612730756377973328786404287136,82961315465910088550997001943995430036201525187610367925035684,3451291181574697955239151445176556405285702729320744170995493838398132,26861197702846362198749,220047521877527757765616350,766340586893677072944374165681379422923484694066373344,696981374102704119302106624425839918326521,170161873905299893425540110854199845662,766338759659818486139236440810767035207336340055008084,9318512830599280973760731847843042395595308761569658741594,290173484403285975538377571,14273783760237202578334563961477062492377359204,309522645611318701143827302,206047540632656924623975972156086723453,11419370059213399931798763795453313298476180352,28272990839433863248729122546550499462567253289475903866373778561894851501,51428123531096871926169055634461129800344230912962874659709949,2476177510334555939558418129918,290165220568247294529250303]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 138853040781345351404469609399206461371078420365063694557178280638588547461997747507050312077121753992885290773839797021726670653494023373453758876660926191442168993671168858541138625431937107471986598383875917328869181013316205937578350426686731779589008900952576124558856357775419554799692892801076918262495669182986527654032532394205750406884472681987967659348212730742969973053935986047138983286386440446786389610407518729816262381314896993253941897982787781525032382399864020063238917088051570741117904294465988097886231668497141290495403825567878881783352452615931028069191638396076810676579224333980228247471463220009502199449149266903335667448757132306665391747691785665055441281357162238241906096298361673436168689133790718012036709894868139842242794771734103374358931108784715523794686542883530564165383799510617609172205301294618705251380460629160936529712481110005994612935002923119102375710911309471617464151148140984612804640908804884194020378268696274301406361500790623312032448287791010898412645571790130788339852272903128302838655818496118308296812854966000097686570199946158424369423225284738948523748742618158885217925508821345098045082369114050905532821712822631267236747480836810038913112542094812859118689463936340073250651677857541956638259780169958487895474253623578211361118851613356635644790885593421220794691951155316551213343645461145188744437198000613620611442436620860912279224726347258501475352425537666592833347039913922760290234356856614552767808183156308170973892180021608904835773439168641409159684182114349764338348507476068853521586378852919275637482963238447686043599196069160426264920348656734202214838140082954973177735934193792433461016479365977472025482842914263890271301261301285001225118179582215320206351158793071972732467124193631615821304738423145507000138692207087173966654390441813648878763755630932648350081785138411538533456301185189969844303432176986864211288984777217266338523094050580719903925297015138928003770456443736633166420788863756135237168699212831954699811566953107589754472948585658174043972942374235916560954808206487441678018188594399947997116874425609063976133247483831062651440021671846198248724261765306196470645095132199962383964288120459169179628128648243250198318828381609531185566256446520304821549246772711047080878286182543948242505033757974783843435888392065432812067124857686030344751026641750746649901181837684480509381058919040651532147140414203439449076447160536078601860455051790449483871131451553755547709758457896069487717154515516173169909255819807315690417087714746176676740970815338364363134596421208103403532733941770154877615287334698219791921891622268687056381436174437070729537225712286405535545870786122333761258671833516666864748810568168953376966125121019430788921575137064099175657466469140121268600860480400125179529306725302320579220371652737149495044161178768412301070312770044453686722081112182538655566821043679717445720968791453386479927665)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [33060384707480843723787,309522645665335493895431199,2387034943335700335698604074020,188614860127617454395237420,11419364609377805867747980109156339573301585112,83313711746563531161849071841597778873006963959003,6958447802918307437370203529830940570388997346,155536227834967902260212982032114787557,2466248598592465264361053758696,4961117287443115551391232327433449520647569329234879036000882154218949,11419337347571925861786370683738922800949110232,309522350535431527503635929,309522350427358332196890075,3109852884902137712962876286428,25962128096456822802554303682225629,11419353725654757134510801193698558359032964574,696982702600533162113296851814684260574688,93547211888907876963365491535702597078990984193506,11419359170175548546422336235108621159569958372,231612230582628779941214756160391404375243411123501218330933654042671057872383]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2231510022066053326446055761464937024783363541235044259775891918133844280874382021220273233891664666253840308738092018080316887684948707567936925283251498396509632627300547342325955914078925634408397154938590317172084014760381089517416615396168814406857845978691239350335676827137613600233310910073306357205095138379545111898873918348575171024262737634288986559248537570568144230909182802037258600950774725701648749611381736914744418490423951613603629235562940361728341289323978449840178542364142007874025980871438838267524694586151183939948921045236280694592427068859276987278299419900603852570627268038627282823078937948061117608385843447744351794886070886036936615480716864089547858295386086360603058491743207900924470432856830160685109402377930149387214676303937737833619691828233659903665921168774545195894237159413893644321522461388458569289444037533572664098095954558403230955116176655914086568928004616441369383826775872727627708477405565821507530415070119296355626019321956710613667171690904680263481199721830223822441305513198045194113267860988315428049916607293905894236405032510543750543493549099275519584530278836620517617850658241597478101684451218647317645537060421420307593235798805467356352964703220747051266790677754041460877972201963389760392872871550127785152296199101178525760010637318152058567985760095430199219687819348256703274028407249969974869060023211294690158154745906259381813716971578406580948354405124474543185429245983331474879418559471594091700632457048150032279324431449769348695582939932863188303007603600226535712181470632818966860340275233193567508666430404359947698085563185963684515121270760705759020388122497273381562028749946986863834097749341092941253059215500396000130456962007501473675429895028536855026083315425242332797844716060518396948423144301532884141647530196081190868635999975813022828888187319624525592985392307111091008344761255196527232723328551357316895107598503890129908742825102541077022194138220165861778702953037107981588495276821149807436827716998881834104018919053818328945081361595868335442017023409426099647755190494275413826751180646254953969739937028880868350752147048789241502662330479224298923341359871649922926260249252889203539510883991067162497916644039413172716869383366673502333501786909326437182588902474438846085919799812102851895853142596026353397854266102320948298110845405095796332943769738950255838477104413135112492681547051422579065647023360830107322302026876116058475642343364478873032209280401440055465676101977827986781528887039072674149222514706871417394129586397615260120999981508802654364382695041509756083518259141807270113670949636892537884854523256768209884597328065422386850438883182304863045704883573936802331076545504297923654609873207890800560840181221468625734718770405300389239597312222292284273059824856124026163525797913034605603596790825368727455938435756477403824560926775963282485771470223810716716053597686)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [691528876239129585007576049655324997461533,85080895838114635157125884663303546414,1393962078561026106175094077472901136524971,1709766039860482061696417324677295856559789,286547594045645034651264686,307100955878227854523049648,276871759909884330202277553,304684285605361614123312818,24339961226686310358480019850045111,166173459780896683451999504693614683832,220047523444780428090549945,309521760131525973862295227,170161387157170296649601461016731723452,1361294975150035880075801749568467485206208,379621155166037741365798593,252573927672395255930773308916311664322,20203132142376645977870483814491844,275661947133089575702144709,220047521877527757765617350,15416473547005324375427447540623057,2535609513438434789498658203346,270826244305052601908143827,6958322560395978844039867062324898015043790549,20203617475326897377929993556731609,256321348637542010306766554,2416730996874286876269943760603,3666809466737859508787012155153579575126270691766700615502878862419680,305894243776030252389770978,2080014525801965721247528984259043729516259,20527650699663326245305792701802212,73922975527953846867534681365124017366483896752391221005199080,29856974723800339592255804840257257,256724425065185488922230802822940149465665027920857230022212265720,3783299521305122776650426033923,24339961177118580614634365438306052,33507798548936882687172607150040843,5709682303027043301730011855023843929941485326,302266581756288502347179791,1393962083347684655600296919449460439656211,20447154954256502023191889649477404,309522645377118313494062878,37783526007417282209568,2535573241531181121590555879201,168827047380021262749158692696104544035,46773717306586240691852218624334817233959721510694,18421635229617928817938947511187146009670985511,309522350535479910310225704,170161711675732421837286639006563313451,25475964284228668315058909844973356,37339579102378276300590,696981372966780231893823554651344085755706,849428538204836615002948292415653699004219,301058836564314606005331772,605577015524956008267683116223959137660689351607017848805701920574,2535609513290716609567498676031,25476925075622780022012931720259393,2535592586410618588272556222274,299513771151581187398658446670446005615991314737235255935753791319,14006555826428095419675884380261923514299492184,1638841090027471652714579095282313921341276,679629943913300622410417076907478877280578800422419187191490815843,290175846379178524079433572,17485787901974971481935781452392764741583841125,588075060921531483399199931770689956390760,2416739461273719764912671172457,11374741344233143026665970424520516869722548076,2377115707429276911174234810221,15254194488522481881948910810703728,1246919554759568528062489088230403571853170,84416119897888222538150001747999336309,170161387127454899560806067931123165051,51428197183686360626944971729118383532392137283454973453936575,170161874024127631858132787958612109252,2535607086731241386799484774345,28272963879485789659351996147452085278012284476589798532503265906499921919]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 4297661190098841063968629635894224229896526790935805492219873057332993313079888035743600524377657725772041455375532570674509620344469592395187238206713385700155876629887956986252941757793324823472087822832033613240566053686188965609809956142301044383016507789744798402415870272471067346056889078429288648375033347517600996442588405159229443013809655783350959250651819466826054083005495388272509484062252059287951012904796402308818744242882357244030125480244992582195240022846390699918949034203554336020467282981396308626453762586495223625486919349013844170960916800883885076102553583891811401604680544030726327126442755977029560061672225529101465846645753639421505007810921389674609988213854171391062626039982890070577215437385191663902490753791631571503574110206596233920343964313947211404091690849793661006372544997629206961111736684537496221487600972207945998126604890557629952782560601503332523192769833700835636404985819181855319409876805581333475882447468898932061889343258737012919717710855550704846739461633649426508057648028553846507909110676091874119416243845176903143113353318869406807872080113643224240256182669663137960644442464000341170220164055676858159022308266541143697337214421564765766794519006387718799101658569813678662103775178766850144231390887039426837503576989484875820666924801415455642146301107267492093796268658734667751994577549213865264193238206638403019775451619397199175944929861767342971346566646424978282121684947136574353185330486726425116055866803967088724428597884214318476264958735851254517733915051535477717523469805848958632347051056788506942253597569956259280372586981989494678590057230943767602765306874877430186734507677325676491875337765502650065616214548954129736109831706460681009955637846794137121905654012154453566756639681882007959645834448290266783215357033916546360170283112626325525554644086372165847495062920003376487471584363821841041210735803690455129488982918472076751522452702500035117411271553929198193980661461939054366833892389924787606218505445699554494266407714074725921962874946497924047306776880531855019625332248902890280135831293488106945297168811662193842023042572140861591134682158051802797404143133203045469861974569071666217677071966206312769655574611242201013138207044867928297573343659241204788367406397365223493941473327279687727140861984801896009390230928319652534697185593130395135377484335624493208882043237512194213748330064163933001941028826561128554381103019386662369704596203387203291887690858778425640525206023413161350652717503393927252831741681001787136763294334730739005347479833288307469532850110786506598615035218425330638875951534852736258452681866219645357441543096621811449835186713859934715652126696358503720087339913443294482756682380257901906047947804455078112366077731855402125407886987022951992075153162487177320440896218517633950092226759452221720527096538666996335266503939146790551125271149593129829294407930019450163695646669216078182987596362228008496178796616098615012464046274435653546229529556984218710180431378504895258691590460001418328518202507385946433463172791652444460446551918992499035315673332461082134222756144)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [421299992196014200456639419085612291968093359690708837205093001223,6277847113287226489119708410917871469393081709422474831902,24340010744287881575528233358895136,51428221703614649328770283861869605813169067700699278212999270,3763492480381246631096749009029,301049243176385011509766280,748378000440514493265217763875086035021233255854516370,301050128674143745096689863,544811278565709643013449948377175131402380881723009225,167502525319324692124102191981284436185,93547301119076696535864529174146835651357087508790,25475944480814817207829395441789240,1230602618687999198556002241396701179816249,170160981320802880477821166983538059581,114733454310287781233566183637665365503833002551615,191033303774046917936163138,309522645467177119419148611,379619974628471217819822404,213349856354515998466567698872810678603,85080734143383199721626390246577940813,2476164204180808097878546819406,19797969280834093634738913020619087,1017791214227927064858658581561290757905919002899261780,3525789855851890149130914539862,559502887625702139499152749078478518913181593628072634482520369500,29856974723799454148540266781780318,1742394607262410528612357950948604772886881,1361291648915733000280632564531540670687587,2387034944959824495105736059236,31140950614475461437797,34535710009978527066470,2476177509301538271429877999976,2069065681615862216261681366424210197326185,3179108607999863956860702337386,849427873590868437943871793492894130514285,19472975300166533287449279930706288,286549955481055059231254897,2416686261453242204630790318450,309522645665370679878855027,308303831273901293109586293,3109856503562993133414639053175,166173459780907564964967657078699665788,23204007592447390921342438517287296,31584104822205691111809,691536856232048340511687632346929394362754,766335836433808616182557345210467535183934344572709255,208698694095027766174269825507474254216,20771653687568293379381050819357066,20771713137705284642474047010908555,24015403004543193405104728184105356,11419370059878176198870362038602142996778330509,11151728410507038413372391818304173303078463886,309522645665315703492356495,849428539340819923534887911836824741226897,3070159005391055660314035693970,85080734143383199721572292067951683987,1372122193269980534583944738693438150683029,696982703574049205384822085774369082190236,11419359170176440972444894398210724370276297117,721437044320741678325454088474777401193558152829610400,85080734083956028926662957472991422881,212686865177167964631703080961911335330,212686865038518680231740483573186865571,1393962078561026089249688241653879810173348,2525623775984481977979913513381,25962722369331634563323470496049574,11419359170177008879913796644982594893312305575,93547390322054167506990350987349294183004259625385,309522350517454505678580138,304684285785520988619188651,290177175950145438522714540,276870726549887625942935981,228514579497248373164878254,218839925862963826614217135,19148456740462296726808675782371760,304677644146914148392282545,30107896884559181425074,15254115247062964247501100112816563,37192960029470448069044,290170534095339431124183477,19148456740461411283093137723894198,275659882268902548737272247,34535439787401395218872,34535655960183509002681,290170534095326230542199226,232139881090491989481662907,30107896891158667110844,19148337890964084968898972359731645,291377245927299041492609470,218839925989115193715468735,291386101679529702525381056,291377246269596802428578241,284125167019377330106542530,291386101247184138297813443,291386101787616093582272964,305886127100489819698899397,20689919883639188628719061265426886,11419359170174493861122943837850025434152839623,226094956790444053603690952,226094366350518506822183369,284123396131946253989587402,11419359170177414528105869678391073838338025931,247852817170000828301191628,188613828623330326076074445,247852817097925642077219278,11419359170176927750275382038300899104307161551,103688059746138781836238628970123373008,19797890003100454867122787192318417,19148446842987497111691134459849170,167502525477800362327216208232658151891,4040824895709433673383947413972,3882368570680904998196859513301,3931886172252320209192824482262,3852658009738055871599280531927,475130869257704381985466840,484802275814621415383116249,494473682371538448780765658,37192960029468032149979,2169098254481609845396737534428,166172485670591416561054809473175431645,2486073775323033812324343785950,166172810664572085596493025249338468831,35421856179289668889056,103688384304306522110393391281621576161,92816505388583994403276536028924425113750935054818,11151712112846314364934975364545932863573764579,103688384423163274468157538220827879908,19067327115347054652525311435876837,849427873428539817126841213757043612985830,35422018535405177448935,2268132247812780589637029472744,224883225155995071631206889,18580549281233080221685624165247466,160191284663678515975019053803954940395,170160738060650326441718982474143246828,103688383868510519934132201665868212717,605577015524994920383401642181430581218439218595470159800750189038,479966572986573441640573423,19797483953931865911878680916666864,34978161645170424457713,2387034943335394071105084729842,34977837320018503051763,849419233608866120591247669947076937918964,2495990595001978371716375030261,35418919665189675903478,849404609423337261235335334756457277172215,849419897817176200850854923075065987607032,73922975527948731477988661648432511921470868116091045996800505,304684285785520993182591482,2525695109101831875172808468987,2525695109101831875173613775356,25962128096456822802554303413791229,57003604396062255763656777524653875393126862498303]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 386900831337995017295696634157719880386401075108272613504375201158276869006060052810625249937266592669599805921808126218702755613460624628592240144933314714875604676491281743497393445508792347823070699327651180195403724598503804027482757668474073484520779676487149450180459206154567819985161895740348488046631082312186656540603229116591704939625119620618317872274703156455724897624680765727245431364353393228756990843869884013465820474581262159279623104595342885528975992254522846025482538257185329733124163155540771713345769457171186060807177552062960139972839472893153463474142155508550785211349225266974689238171215695760371451073047677786239903524433803175599330160179054356593439125146448792194295674046557997904497860621218899699161069855526800002375075451596158713312657766117319805307185851399718217152504452269161152387331142718579472931652286418371002182217405092294182874459391752555005438657856830379438521222520978729180272577508733529712333994429310292095236775766395310080426679694926359093783418370400308903007614348580581515638588997605439971994440380096515886108590651850759071896747401688189267158209413339101981222523982681803855890925053640366362218707461657264032806657979452376903837606072895156381251739101982115914830351152747907840923204806888084361357506119255939131347412717567073221499201295025581930626704352883463296670890383413814913942418243640624223403930514250219479495135193225223099079319301149076546189543190590801038955796585963791657651589367054613129838382811016745585858694279748831084036799081371598625034843250551503671183778776829259241945511583304335834428486204100159399388501687188840439691674241843734952937840765664101192528800540611093478306939530114411721405156749590804603424006591048578991105832872851304730874447419002805209986153216859929679190589313142842601986042636087314737182099448375104901059352416124955503027823439867157396948336579462774972365526787939593567604202572303421095789147589887354111995427628543969493650233376817979508395809599223326120700029059470886418823277981484164495518403186383269483526547010119645706918364076440655437224309457464160994621997205971466250896820904725298680529630249711364575053468890377257878418063592380355608360703542386312262449158306624614242466746471089266379021005259609602632300699246082848972839988260085162356553199516652716534343271382174878485359011650771646252208446559660475956930765680880847770504494933267658802689774261825358735306995444550417502946060232053722494043756391162388828819267418306906233128701734609746311298153432272884442432278004017005995499086538910234597021375177383571167705253917818625485911761850323713872705465291832451590579050045139909981188943108455444368592343357877656925136989665582866401892034408025423913167774812304270792210419660208752948545812289155376559669387790622978985672836623269538885884669100424999355055008444731150239395604740523850472110228402726536244524134941959912183401761055873233217411021775328790701586708796791155782337571922359917097444972236233263687704508847815239070812306817157455660923544956297270629321747380046187278985242900272327057287861843182106028762061431254062336236008396175067175354181238438470622918097056102610752804286384736250792172410205628422033917613579612302902450868829908670309417821672988465863950607105407270626379163888699572436900693861749970478457673271061846930853561426477568108530350233787064)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [528238301085660034823961825028714235021494631663686537581691709962,3451289536068816557885801206818890468331975169145321853887374211033672,12657233855728945638843095019825740,12657273474646496525424750948919885,12657273474646496237167986518141518,12657273474646496777626333840222799,103688059607461686534560660108513258064,103688384304304099831715761307719182929,9318039867473340079527088642111205419902713225840721504850,78749331248414939040843552436046031297726182423653873072450131,493264757777030476095957588,473921944663196409300658773,479966573761269555174189654,470295167204352521776540247,484802277039728071873014361,493264757849096867300649562,478757648013721317204175451,484802277111794463077706332,470295167276418912981232221,475130870554877429680056926,3921982652971325077480039918175,4040824899104121039880813685344,849412586657382798040088757530960495094369,12657273474646496345280767196277346,103686761533247053860815310798899522147,12657273489155673152846862868163172,478757648319935300976388709,103685625549932478767639177399416007270,103689925955632301895366345899813775975,103690169502959135913227271579154295401,103689925995254845632515177385802213994,73926408401774101725068246351558930415994308334861121489873515,103686761533237382454258393765501872748,73922975527953481492114458274100412746391210523892116483877485,103688059746094045972994596294829058670,103689925925910859881262021612893973103,103688059439084916230220288121188428400,42187464000415089228703267695935662469638727470201038030474288325014104689,103690088234701664036984491982849976947,103688871290144790111236274634217106036,54639718930987410378262581752552040174657732013134409816910456,103687086091419629838320589221134477945,103688952370260766705426626351935138426,9023800723626554135496662798880921865413383892024091880059,939907785061294118530882135448739313429051478240995964,8337242716933818750070821480132316896531652556224672705150,103686761364870283261182918444146010752,20771683422316460042462569393334914,212696925836676558186980704946484161156,304676167236186241732946565,304676167236186241733864070,7258665220297877958278703385145842873336016701853470173834,50624679106737802374300637231773483749048262094880973958032011,14273696602754760098027559993153110508974254736,30831778367368477597800620605975208,85080895838114635157125880259350735530,2080011867345974132076659447647800379878060,960896415606235983354424638163871506486914169799846631,51428246232531905278268771215122920063026586262799874421304068,89893234766345910418460086647940982112835218090759,1355839822887437019949258499388484027493131,29856974723800044138097054733085453,24015492190628864552934718363151118,4090275999424091673941211458319,12657273481902561029092044146879248,424355986058996613137705745,208713946784002256839533280177427557139,3109834742898240070094595468053,10385851581423638838244436716858138,2080042439589877204486615960854452852009756,290177175950145443086117665,3070233960267827496788071066403,849429202413087271722670598059998720174890,301050276248127121098681132,2535592584787124932802517707565,10142294260395147136065585011698481,20771693325832642687241608315349816,309522350373323924171303738,295012731564574978445978427,25962752021863400093065534578928444,309522350427393520863947581,103688384165634261921698070579078376255,20771653682732590100922531973049154,2535592586705766480248910162755,4576211425201859406,93547256474062061469221335453333719471188268165967,307104350925734969838971729,92815524101328807669884244979185087234146172808022,2535602258554919147658795330392,170161387127454899560824082329632648027,309522645665364093011077980,2535609513290716693142194072414,76740609653234259086427531348588406072218643867406396640078692,160191284198194924364600488228547341158,443698799244897071137696615,270822703088575216857525096,25962128096456822802563102191659881,270826244899466171747707755,30992789678531565426005931521190764,2535602258554126368988839422829,270826244899602522196093806,82962639637854079884084115833432480136789404276371249542474607,309522350517454505409948528,309522645521207120807570289,2535602258554126368988839422837,256724424697380573168774157449494460013424895104803626242259430264,3783299521305050683868794792825,2317687322395056865618732919674,19797939515866470812043629432548221,33426678756007510029065091068242815,304672329250560600919911300,6179692565038097813404020547568510749037213221172248718221,2535609513290716679936242854798,297431321127621364546644880,36749175161640532421522,19797493857452180176906481600179091,2436561008569273250905637694357,3070215825937757376390993587097,24339961177118580614623372737948570,309520579431856258723261340,93547479546857567524520502967971803453072220236704,85080734083975371739830841334800853921,8118320681469101334294427000962906438406908835,421299187084025142086054235521462007315143274760401931626020219821,278084522940441689919990702,278084522940441686161894319,278084522940457085498698672,34683500108955326229425,37487819466751489387443,36750202129710532733876,37339579102378276826037,2466261898843615248641539582902,309522645737445873887751095,31879811257309774588856,37783489987423336541113,309522645737445874961623994,6277847111095241674748131775940327327400492885066879216571,302267762221753456221334460,309522645665364082808564669,20771693310116754191802450431585214,766338758946194639785120655629622982103647668533078975,11419353725654757134493875787862776721101958080,287759176754973586400717761,276876482852898336198142914,301058836402119036642307011,284125610047548080298372036,12657461681432186083790612580936645,280504588657459513487666118,461828406966557793710746567,20771713132867661371201258063113160,3763488853160849721467804199881,4090307440055771812398194142154,3109856504005696967994166815691,3070233959382329738054484143052,2337507670063300966395765468109,6277859094679522623140903791732129615865364709556943203278,3486192698523052831414101715919,1257864355311836881521593854928,421299389594274542099063796296268193763155599003632740292180716497,421299188530871569923261249993155239765580238060436832948472130514,10385851542738602906428448911436755,10385237513598046985390305850469332,20203548137384151657264068176784341,33507134947786305012396238086384598,991005942562146169848868406333272872594391,421300193087861499039900860393249324647228232191005788182191942616,85080896313541645765783302704748047321,253908023169185268706937721962045549530,200053681728310121778990834621716147163,85079273245348761317871070309357366236,134465109158473889757299006264426506995063128468445,66505283022594880564736159544379467910683758046174,466979008824974678504496718307352464721252800311208929,46407717476387955861424800254378032711136975825890,35450820526652404428822791909861637966420113545931620149300369750307515363,2535609513881102610678624529381,696981374102753593381905757600422527675366,766338757028325093571864680835330599098272710891809771,133602586423330109819810441261499689965,696982702356718342301898281168583326477295,3070244840157428127490381032433,373645862402101643266271821535827879080430803901658254769460716710933329325055]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 3471582737776518250713524880161828460693437897845865901054874903749365199390244217486019628494260626021310766502289776344557722947725249806080398578482083628945103906304638048922627188418987278573399738588407459383472863981476334486263351152863975258291901562318132696312773928251809712357480581248770173124672149579883549158496640006981019078638111755469140149175197728560383783267731342554435467569829832599676409446965245185613400875385634247390768226979748207810521747992794568090203656087889046147597565659872172573606750157923244851330930468579869012047654630097870522513834777351421195188738290055463462986966605987271336213370038284139155733485425182707698656500295097057700838614962976059296361501600542734689457554140039179284035727380391527450088148285646259698836459877929854216080998211087231674503108083663731749591925779921288230185134494235464086372493625020063292973518362219402483306356807953146397278535917612081172702191565846975353212757854868306919357160479988566560513974197032983458143983622802193493635912411574034681340742139280634842312087202924936667984230139645254797760056801453361045475902225234750354646909331896050325773517831916602019307687150983293199114696483623180677236935406101293154881596423758203033543880331482957527804858245161506043064217042663270373031537070420557823333830350916380478369412763388447137939515880934190196617471083081335198645650811231233940990307015941665800615564243038200916169694037413851249762572326815101443096878979703830203805326544566103737057558761263146606702240541004135867376528045385245559475795234841491084967279133073298218270282419326975806720893082461511525282094066665788765013964072899600551214671395634877068418347132894288822609813644473284686584240645508217714729004580491860735630491308685114902758748909473430749181969367300757393416374748731941251183091900591424949647520086516329703248120534597525915673178127647188091071302805251519211987607568375979891228564802625212147342137329747613349230670901947743937549517287820954428935159161734322569286860579214520233768931092944097636702949533217709105817505006217588403857367204165930125642216277297581491784341345262821349410233539164104951838114057736447299898585613086970239780142570481395247418729242966977668825882702530045198159529220537842390146830270297403873669236497826023044858968737979830671506940872153542322744168225075942970195964286201507728080259530772372075413091589147911756491095892158904522329341716411973471946151033194039141010042122076793498013116130283513268859918276729651851670219280838070977298994094772715391891046236023608561275208154778412526749385516168327561697157175029778055363903865263758563509054854727287682540209192929313522949544957306195696382530306706027357322713845865810400982434632412051670551461576406054782827401417986946618900586747158370532231053389689112403266833125456466518286286429858169325519228109781682721225638920413215621136173052637678020763112932767462829153602952038175601514623548343910681100776088103390573772419477437555772300037529670572030873628341528917676011476584354940427663848963598365505465703679056401516713260164885040302088243047844863517262645984571284959326198570106875817899798143122428456135037580458709004346288551539069782439486377431521890676623773791322450211477828011838005921010198842839215434051667977974767779413163040031052027304640525953910359133778359893135464634704751425074993688999191732302308893239801571784000732547704707780749383866253940914294209972136231982125141878776546396579474471593593075690999093416842055841777425267140971335345)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [57004228925825483682079160803478141655143475457030,9024180864587597854027905862816258186565806066616371129355,25962128096456822802569694965967884,104450300688909875331320576805275737108358971659769204385466295329188964727969597376113496833720364053,5709682288401640689646366534165284651285752854,10304583255039596334212659381971996,10142323978210235342823097411906589,1361294976529536858080047013021757680987166,10142323978210678118726260724509728,2773053392567967126222205529121,11419370059878176198870362481324000765807569954,11419359170842272489374579214503609229007825957,5174360963117194438887455758878790776087784489,6958524020185835614669589439034304839029763138,1361294971985722462569872048099847496936515,1285061754857093722194208719383878372830276,23204037341696174039784774274165830,10385237513598046967382504410754120,466979008825023655235902995092895318474935109488880728,696981372966463275720961035451447728974940,691536851607124102752367858209905695304800,849415245194622873922673306490200583351393,3070244839714706269717056498786,886030987676768187711638161690583504950367989344578659,40641526692552807558771732460136974097396745094338812108180753392574180458,2080014540567569833150925644613477519567979,4169581540422097160881078217836,25962603507745050016952017342147693,3070159005391055660314035793006,6958148321200903528658711374334025514934119556,499301269460948690666630277,7601644858048764488987929870396793384838307090023247031431,3783299521305122719464814521481,309522645683327904588475530,170161792696418813031447279873494494352,212686865157380271538707378892490714257,1524632498217169290331974388503337180474517,34535655960184314309782,18499657307960841639601579058703512,33945864616753132088475,36454819997761696738462,16308909475504163796363575494061215,11419359168845833832228054755657261268648504486,28272977366043552410548344967653539877700129878447459403746436358666595553,11330150738882840634184333464632599794106543335,37192960009647294950633,421299188677997116099793810000667312229695262736727709399380798755,421299188678000122044936699925114301121102749243941554572994948402,51428123423342912852301543087397582799544318453799387023682885,421299188677964191390908019419726019617783830312860900551052635489,309520579377813059704040809,309520579377813059704204651,421299188677880379752593608858454965975470664256753079176164945304,28272909956302249957765157608839109450367580285818219905089562749594119607,206050785818193509776291195886045441465,28272909956301043920455611354454408839360443030759114944081154832535006684,3451291181574379321890503216171472739802157981298419792386089072602594,1393956766192847482679684316559761602948581,21156353387666347581055164748345869313168708465609011700106459487377556531182539890419660635592885529186984786964287887126015]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 57859528574882481785525428301553207639057294309393244342761864093288240393082388083483587509507157656343755277767608254656203726174065650968301214465503976695477977345074560307077787633709744219388993732362477543501890159686130195199009796089512098263018866672283780068182652261762333463506272074521483283149589692375785244059723974793282537892114094621904120817087595251465159397453307845842639061773942819016414732431831520881522804875771619308128526966323840095258993962117888914571618956951103105863342593744366667049869650212967907895142817821808712794285118458181945910865873100839723385851069432509453746794380577634957630775351002075768622966266564639805974545498757417032427857414234531058400908636819680338009742816620777264957716906362413924591708213690174534809606076905900195150839442508980610099534664180702728803371662050722976077016370808410356718913578009147803339997400520205732933794554187040828452310300327492862782215069105596491387342498596890588555108886010448161739428846529586410637832681610785442264824020227720012471810227892255873992727340423814455552665842670624713094262232437537867697636208002279328531118918364118406095235812452968293839107366238583107423480002163076399743313489430735600951186870540211967664009501527798703352288965218709749977127336462884819308387658808335326053271883081112085443111887409610080228169066909935266321909846294684531227313487247734976837138744832233326478527394597492907409658765913602695621323209841319094953837549764213840349234704008613656006262390609499302164372628648259859431639836686677983211144384727065081192547930318302211294150227610213903478083103732735231654589159931119479916854548524889837536211091044555020108117442261268546930483090928073369848028410630254903640884956161505481325603202606053758118382220354686269434338739665123444216598515768700488193518354646653472073786736662541978883076743195467142249539100925033383678936994113598393759944689094173549278602370067345742006393598060690035834323344377996720638952133065999021483317899859491696747876454431721654849746490463005730701131436990203486426675546408349058352605917825039206942062804367187274107993059602136620120983232590844904301222454630506093533408693527588321727061051376831771970937155820051056212363269637771336959239700295373689670240706830156068806561928414478527947844040141902444680048787738388033552070192799297961032892362552411504605782024268691507076176117157992664971151466259195969997230317478778166740036863937854008886568970061068612403241879060588386803712555025397180442647932974219719239359929530562445640118007610521424866077565738816751002640878954646918046079773747992821679517383328567249569116191583248892731320012167443492064890346455725453641105369119615592503564292198356933545157668301783575917210354248901373168335076123114540042694458590526904039885245777413108239368411355896983229621095017646658545761634247867341950107045029291198774939532647861654259821)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2535573241236033231804097736306,2466275196732194972976966971092,6277847121326332982665526747790531161116222622156832255771,6277847121326332982664197276395900884296597980261945061148,276870726549887653323353886,5149975167430228963159700169519462774716622916769064741070494403276578,28272909849332399832833690354010601990658042269383414088638601009289801521,40641526968997975242019450566611833244634760509085898681624590849942499124,1306842482686674560739539740471879649374007,31885492900517167142336965057326904,2535599838342042629388156317499,51428123423342912852301542422215726958203558248460980398731110,51428123423342912852301542422783683967681246742924143952277355,51428123617914089695926016379122454505310476264894501139394532,11419353725654757134493875787862776721101959141,3451291182177495893238490777514674664530070329699182994803962250407916,20771693325837808027838806268489718,573444107619493243820853585027914245074724444639698054180193243867228943542175577667917488877144671924223]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 25415969827796592828116252742903141880856093519168199709132170279075816191409087763561780769300559672323519859562338918154232099923660436336520674403279694930854167426805667405378911148556396856989306290951264005819438903547345153934394280431436794755780393851058636059185608669211215064816517476328881650964906675239104091860743251345376184086405956751843972512619876471596489617103568535740766691557427134485297851484227626050525377331519901729188630374646842671915620211087349951345613408402379699493000652749348629583044064749849156926493270926431817402150232019601194163670405731674612317325190039470956788229945242078958238480773686154669721767286604869999412937566200520159991940078753946856370089892268889938202138920229117754389440286506659247288034086554572023996183291644425335107138405867810685767444973490230723960719401220646137913106545589020433638568379462337910797879979554171999003729292101340639645767066189321352044267850773171304801746891964794224748599586205550380817951881614450451768633215997877154530694836207385542313475368622778210507928718349108007384661655181256485233746738923242333077807866309956695439639072185549276358677907736617545211260913506503265528352218161374836190731142291906116982641576829574086681336816209346283326409007823067371004372031580684038523816660535695681741093202623968883186663417180954293894584567380559943608774740670011580113538881421442685874137803190942106245673101562986814032913054476193208091678233051878652454276641233289482655566135667627645965526678667233880404869019855628230872086161797877275628428882074224033732874295684112248900632932542676690316626626943796283217332597542201695101414783989691971136349545879906693149801338333107446629264055126557924716208566646834386861206259131831726159616692857294966059341274823494478115249848141915489317186396348209766656656124070158183660836469830694243645801658545310008527143532433027434049012530366300752077956502458365934486697083382562920403492499026047832036402086068353834898322346570485424600493888266970170351529953135020028472384137400338457187081194678621030448911728923737375478867250883903302867862411338207901708501924416460500447538061904550471159565938431183315110518923907727719958403058834893071045241775652975753700284668102253582969509132278529724149231854203574415513173924609845723671485128788592422830327392610900106739397589030686368880648402820665267107245159996049629614826310187291881504651529629609759716788509153083875266416762381874144873916609246447100956241515969833547103615819333810060769215839710182209307041746535527660018363129942979787022977297693474976533938787235583307521935546188928504329191413359390061952840593453031047118460701034381433185355423060110836634054936871129949435606354254551877752817484016872126729364227976944388828302517406061414146678459584095617328813)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [36750364191107796840522,3451282940592333963968956342053200181608847207484547044988683851542625,3763488851832612072969928618082,1143442349216447476315107234098454586197524804849774692,20040902584573217888609676104183930,93547211905210189741891394490127296561804802404530,45610191142532637841332835694268637389978536618393121773894849313664544949,6277862089297492551420909722239428637442904402638022783160,12657114950614833408278631129690298,282920816586768159093960892,305893801954967168909979839,24339961197672090489566136931365056,28272909849332399832833690354099815887072466147677495731515218903037685974,2931576218994883743416842465497,24015472386006087626070777938882778,7847143507990379279888308643096145475915065636344155386085,28272909849332399832833689988322960463696751001729283092795927080096018711,6669887552392938702381916969117227872742993258653168382306,253907698650631608804507435111357591909,526612886466334989293635835050240066920527666351473892218251391347,2387028900330870629520073470325,309521760077504773130826102,93547211905210189741891394490127494720188406706593,93547211905232122815128159865222837377135453024695,573442740420684028244844535802011228069823923779013681391311434922607656736269188457354897999527416836573,1897362869141733579355883671644994400318205703493910798647023827613789237441081855]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 3001705402460844221033278618765305142370674546601174587514269897725748656557154418874407145065124142922039755882782631622628394959022896620686438872923991880345312107474594447663249061870961825107222257543259255823790473245553449910616525845451466870086544703439774461047503646106480605445210905242635593019401945698755404223965307382640047958338976437201965364771171254669850302245492396539493157410703560368132754926439524682011709458793729657052615203010023287093342355461293543642419761221932548063844930166524823469121947004195253212876739642986652603659233746357646857790633436732649030630663352623459902652230847386129012088229711947845213162739561890587013858937900040459932104044743543541886646458080648218668625145137800971245215157727781068690986799924181162470580768606032006544379977747865372386799074356118761669271225846116765717740025418259059418560379119214738005517585910648198545541120764931020844702252896122291876572974645630361753602496807608052297061445509853014669670445377419482196695833121062509215090776572138443163215139854207008825453728248082702517263208126860518209210580307389145401518699996985037350331787885756383494120602509551803762436953909878677423702745035938155473028355762790848050937283710712225803220021824451976269803700714909255705431550065452176112676025929201856931723961450823250780431300490184483325682505576269057493349821476621353899168040327608654826388918730990569438693825438198679024720943781434258859539578782728928758317403114959318871038944015024124984306155541226577035705925929794484594632897244805857164739052230682597775060287647732490527442907412156332465611547643160456581813797563446765411314899332912061105531405362376235716843062380063240354627484738836477915257160035156033129287031720973255699409470880315938495021680344229888720433987302800043857456541612866047085314171851963961991310917602309396980628245510386174642512975670101082171947754203027407115667628577619073752410597155810702214959596360031275479873428925649346514750066813335531957979437896281321467252636475697426863213992942925626147572476588926547601990540728249775890180546485972621409895896725337190564380783060469290151544994677284180325989261192109168219421769803379214537314442511595167460622346092266954087549243334809085348360132136372063413031538799741567099196813762212487686137491192239774129214821944226088737701977070936881005429520724841596847425495260566067260155366548250753228503566449509670054950377834205110744124677936069455446786227746762658302706579485638569092070698062652597483120826561150309707295664111117268165089265127805055438947607395646633130285203431111855836092115038477282324979971304380196897000299377441208532485426598732771188674822487492048494208696516294048558462276668923735714078947807247017566204735196710771317937430264512622786724295320669971659146354200799297032691851774315411324849)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [11419337390772728239976976866470511696520557083,301056327482821820817912348,34536232493501968691741,304682366927719370751423007,849415245194662488003487698786840822559264,2466254643222392008638748045857,218839925862992413916541475,20771693319792293485995134670484007,1897362861963108511175258860591396386835186979246235392454493964245151434530501160,11419370061872261482375783859447088388724634168,11419359170837647545330982730990107906921902652,20771693319792145966167121294963261,166173459780896683451999504693614785087,421299187084025142086054240973290631987361647251450264672606761536,170161711725256068037781963751780397635,3451282940592333963968956297370028055698050677198526306485486301786692,5567650285953691142740824669710527024737740768624750003513127070478917,766340221518616221264979597333740789449187066985198164,51428221703602957315671636638280300153106057200234592329413258,309522350283216752083874443,291386101481371318921081485,120972405097918233624129419942149632654,93547256517586299393241011213780830207175023145624,1393956765138023519500501265801823294075547,2387026481888719408311653249692,29856974723799011426673701659521694,1143442349216447476315512951626051184981498934533698207,301058098604442262080205473,305893211515041622128472738,766340952269407632889740275971828199750339468901364391,84416120086082913803342902408424960681,309522645683363088961090218,170161387157184810844229622544076780204,309522645683385090199990958,20284846164660239679069400882590383,1393964742453139221607524150352340069528255,51428221706615114286644031027101342555106375182041733093831361,766339125392388233060814461576395689101772027098575557,2505873561363520493799443673798,2317700629729882789373604147911,2971186667128732985179490136776,3109849254287756101743765598922,282921554762881437937840843,11419359170175548546422333724712070691219714765,3356918203197478154872934906616280093588218307211891365318928284660459,2103086490134220240530683953102835638056303816635119018701379093803761,2466254644403037800095841923826,170161387157173930216705258269919032051,3109815400085126236027799712500,93547390322095377144821347364165726915741036196598,20771693325834561184654063607624448,103687086022094987638339293826783818499,470416768083388182285911805653409808763308938095952139225029613628819161747903272815988003630452554177365477354451760,301056475002731200464696114,1393966072005861599396469128630448390353716,361491843511102287257678645,12657273474646496723633716114633527,165507466272091264752242154837440869181,295013469470373315278418755,10750244246118282175332814375644595147787613004,162185370066125327062785774926550676304,1260175406208927800784594387137193172873069654845240149,11151728446399520941594979980771227220875031389,2466271571725911845522662110047,12657402239755461930701183324664673,20203726411631174452468216467698541,6277847101229837981139759335480052614683110196661237724052,220047521877540956736992149,406213244093423620266144662,167502200899823163720375942702526018455,766338757028325093571864680835336797312394256637113245,1361294976367129029654307263697709274379167,2466258271770738380360217670560,301056917940763950630974369,2466258271770792452143048438690,25476925075623961496402958776447907,152214456147497585850486015960107856804,33131833747535298513650797094379631212511177016234031588122653508539855797,93181836397894754452035106801787301986892579222467,51428123564032907494293994290083290999529735896252743282471918,33131833747535298513650797094379631212511177016234031588122653508540019695,231611677890131869361543774813733472177288555920717275550062298034197335258111]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 87240490364222007732770627257337569063735738241419607580067595549902717722228821289334998386795247641354421620939666755217091524122432330026842882795582643593007269584983844004278673362305348066064617223019661785549094167876208963541509583078778918121138353373130402044708841781021343536552791361376300503966815859112852336198745697730040653671887056894631041551976203542039960331858685135018591692143648556377039597628179455879531889373139591117659555864586180264655141249162253960228084831520786173969888813447265370799607516093013418959534295130886536831494374919068355722742146898433046324836838701658481594952278326925477855405031124176220729450229630291227159662465024790695495768580246417547850964556204512890062002827637990216982944678768232413793742089144955849280767209981790617414436737153388088201281823726768993130179255745549753744010397250985218615834971253657033281909612901765981601845386823140409736017304230152918372834863437118408661639610678940461031169350042491584229752220097411983380316199174639074302592060470876688958630896678758062967328866566741266838926344913828172780411010075070125089002061891511006980331616380666803199968049418309260008854001104448696999762747126383817720333019679995934650822304632743139248474959182981686902923257914604381845779473375074050073037499863972459302303599247129003676414199310012449168056479206321677658056963426089370275144504085952344944375371392134590230994985510584750594192352636283325480450622709331302609967555909000963399697848433101103050162930019592555186029061262382086175067714956389005509665402636682748932690541012620813920247754677403510281018219359972201337221406758625331274358505011484209097617212444801279821040316472207144727327972606124394570910649270451967721099931583549525705156870979896344451377905136009884577025043259385973692477122429775352185146539028831381630485606043943549766754778335948686413298250654033315366697652144122966457884950821178438937534098469313412953294481516041494389717749894775152647302167513631342409433854687070404000523351352927721050941447190602593664625752469202577727507598535827784639177755813230980223513993698721467408056873853460915604758693713225043528050599964626444949271711568578000635932036730722136298767620475428981742675834066870911030957440967917566988966189794650726242043229178804704325846244728724069175728139156411928458497543780864385109538564744882384854630665642960289913208222105132977195197236686333239335121213968314344457936082778484581436846356669046104940987910079346452876547180044282729685652939173240535926446641802166695088854705122946828293518403907032357444245728678296800533634360289119034477066430824997154564780635274680153509323344146237745557667778841922163952103804091463502630573226027915461729630409668255363451289885345127112161320272792554520959923777297101581600885285277331984159032928009739005431461299992058900448566268105669624868325436893159616714164417858877187963160494089629792781412030795502932301218616003442006854620528630582432001417582420627961533383056145918495891603180794204843501025475224945484)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [51428123513137939806570692005956651410800384834160443425436676,1792736673555257954053372392459,224887064042325242608333860,6277847101229837981149729519321050591671357310869644915952,6277847101229837981145741105137235918968379853591049811189,6277847097576039166540715627662305097469369523739185526011,6277847101230016392560487933026445498386695541380965348651,6277862087833448601914119290639339807951121628565315925327,301056475002605855333823824,6277847101229837981145741105137235920592558032002038510934,15543241089980931599737387471389782649785154791639937044580992847826740870255236494686,277154422952948692408208216586257216865,6277847104518662685497401866462434800617604115944885335431,315254382355306988540308238152017251660387032476179376408939898219877689910314997498420514149052437886176097112831444,4697656369363630953422220547811360471394675537759712901792471579206319334281733585458553934492840404070577663]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 21639263321372612240069529502414129818853542575093920857406730074713624261025630116256075424796753895450197676399584600185149866408749431542384680422731620737610450485898976988382462911797022070269458489348974144832077929683731368716142820889008752746687697542568689142341633996735211660032709327388651193596128241957663763536676285757021871858042245960331494201787776641556956708739927847049685953604675889482209507107818704339962469067957261032344736563637316699124621551402162322726170355408086955289606636177752186168303649526983935497605499771808200536455839515554538354578925337690374893566293772967756932711973437157831939477578372963305667715098045096443162020590045902701986010046361039792688555512794251950492942560865201199079157215848167703400169824992936795919346266938730414811071497418855117088409754587692103392445014993315702204646553406047817648448652625642935037633024047069384495889485412343326072104694670585746070532822799598683928661812795787864860410333776034049610972489771809921702482546439286904456658841108931489876436680660328523032229993206626971548083550580148249437721245098480889446683401778932801427640004627080271371597544748384636752238038011336805808927442187998251546844883032640001899665875128756385124683065489476560832247254432080188030393529041095959020803036511547633528038352646571215090697538435339487026483574817863465629797301342842615934717265762046132487551009404662069848934297262996219617531778250519428764236534800176499793796084916344856971645213459178477721111378937248724957581943921247750202056021393502046876430564551663333137016509410186096515241586985507490532761027353105605786308946368132455039932890637078937336261048461567801360093403226002049119215914563132007741876834179743882088649666247827817344301503619513775215120241196515366138109211967623701512754863283169025490287751686535046368431400867274624273840357668829022826231499663428671835654349027883940791589751569584760971301904103931492671719904815133401641768298532312672009237312044718328324467447856372829920998480738395515978140441877185398416872825594691430462657509832783800811117241886138904657140224453386345289570554196664504805967996807360981820266915256967715142054352101104247118736464726536409543295241162415110807137016439148747179499758313857036762740670327038870149164890340014058761505086815254071811652906336711619257625349177285411736970980660668958785266713152821986605167513407835813990210847535474461568432755286147614547440136956191214666134588899469497032969831899082443510966399781899841065306061765176297505405472116975072303474117777648607331192697705081419992147219089568455044731473772705803705083671229389673040895886842721684335570737969413241826498110430678014244411860800387421977670615890104519855073884533788713306482692221046952545963151830814783177236)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [766338757474345456682829724748197744014694800977442374,103690007105082594604852082070420076150,2466258271918582579713861891703,27452034184856035374897,30831520825069258791831487177471795,766338757474345456682829724748193611944022290037880648,3783299521304600310704133355337,2535607094258197599580035004234,7601938236237256647034584705779971205989653854613854795597,267797479338658099964787645023208634445387730022746333771913366365453259945820,43204778195978277726919076989583013728,170161387176995478250344712982487775073,6130727549039527322817972907164635997238329768817099487074,1393966071681323238697856935857052420290408,93547479525076172565863550316538529125039621420909,20771574470294229428220192342456174,170161873994446093547750743328280328051,3451289536271204225610246386822101356215602432716880164839725995014007,170161711725256067742634058572427573114,301055737150991461452953471,93547479525074177425676806393991832807379582203790,2387037363106611702111205734287,307104349664727064778848145,307104349952957440931084179,3909590726132742042,162183016831184294040464430752825358235,766339855786280625837692011125054718516069872054056863,1312283680246174495162464528680349145642915,3825483052423963085570297335186308373609658900937335257010,138849614059579556612403994325138832383089673385912,1393965406418169383378602194432713680631737,165508440015973535340555447327009945536,418008781282260193025427202238247306329643654452637553639434270663,170161387127437975485171495420159735758,6277862087834296084680830981689042318558610761276348839889,93547211872559700382744543761903328456282148321243,766340952269407666124497019008574965094352915725694943,307090182042852102975141867,127330231016539010934528469498851083500190849970656964436445196038202523010576719731898353,573444381025833856618923414133188214657438959782286172670818940574321691435788184442429158802401136523263]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 129459004638207344937571263333838597017965826436614287362000719161052014570835240529596596199969544251808978333601761605410338076196717115776677868418651376272741475104913093314138103219257871470535596790457864367188353091262026877499591784714990325327917380011520634296676124146389884680931660817764166763674863621355206039491534272137274278496838167528940531913226340393070715595073857533001605616352375813333946402232445893657181877666597657833730887766200959137396264125305663426604731190207386970700902458016564380214398779242508540716518403920968243877413747294010140880687288478492733498492757681668743216625460865578637415802923387159935836754945749005006721891721143443840410350830888726040793881196884214688772128810807253618604933669572590188121000497749468983745711153200513501085199600964764626637420231791521005635090637312661343583462050944290790341065462085087618607936606950828617813304997054693429471976995651671128176359494549705976401908107629647923319769607868310829840500920130501119359522908502690382160917786424147889933812060183097362550054519512791026297871688444453228719582975365095574192318815068700606196015330497123996521213776095817227477353007435011992088421665786717978207565388335518397655742761948923437459762413232514812448168042935498239488274772951025923452849035303202050460535267835360811210830822880297689180373385622230510244506844619332979452204061509454782970528787376555160108154947737472429003130749598890281417132615994108672899641542159348692130900223575847134852940409666176778767832225412538251646232559103403368858310761355115978453283679839705822674550717400220358283159960196596241619714577662260940030573592644346841176336665050142255096805488920769129293292818465277833158830420514855711205749771028192592642200469538307463746649109986510167312520945511395454569530729741544533391495830115184995707002621493756236657441989883363417741498669899138346051244649883448910396170656012629771385471259597651138578193663940537516172041160328872241275593144574247087028667406883813941841612667653672674556519667171335146933094036752465828780215602357507933155370545673460168379748927993156481497448049738392725104254397201650612240974051455554032549538925006255857532456499435108725811765592769811009501216451222419190950295145176339486929487873091178675334039325637199782005544067980680150048389254834213365585455499988864286769662245801694117384955243899305533229897900464435252532952270862127421740131219391175939701127220329577377123193905960751036663267537607254160723007032862123149089273854412773123326798142902408944650737511304988486606183409250881849783205064475494970770419356151182363087077227577704909317667164181308387079943363668121826619197672900111759663677482938055298808325082753138811180474597010847049540101322601429103526765858782446096096633203838037229497476386417953309417404826338276193324391107462542959943614016721553908822481808)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [7871364076529628760567210907769416682451666967804848584743,13203282623255930242783188037231662111939377261,86238008633250172044244356641757069078700598638781,24502240263407307255064125641111807,19797483953931865767741502608259328,25962603469058981067419515236661505,1274166737589523797653301920972597273442563,304672330403596456346663172,5274020775876254605336801121712398,1393962083753946955408824675698269420927247,270832296386490006026205456,93547211709207546801088961724939533954468526569777,20771713137708826525470968813336892,149556162187410314658474769379624892733,220050179884031031414602046,169496124042949619099013803049168550207,31141382964436661778752,71786506509666696506645644770544826690,291386101679666072032000324,1393956766030548583309242237212169130096969,25680461931753281730891,309522645683349901532936524,11419337386788614214197956812252551509120072016,17526121473371511968435389931469138,20771653708128592628968838688291157,24015492190628864679039905976957270,20771653709336484908436209896667479,20771653708127116889442941924161882,849383339990344669025721585291262589188443,301056475146855184633575772,11419337386123513636598616898694608199483275618,19148892559436278196838612664727909,103689926094286423769494835084672252262,15416493386689754228425211498805607,2367227903445868810932587477352,22068024277871707647563658317740394,24016680569545248957819978269342059,6277859094679567393431958772352390512657530427694176418164,2337511298758914933786897201525,71786506460147886157128891323620047222,766340952447857189173187933344796138224126067976583547,2466202654098441444616005630332,20771683422316459934362984196913534,20203548128916948229155846506822016,1260175406208927802778517559970583160379736823639390594,24015403015424706445376279420254596,5675578911185870516507050079334926528408646878052585584964105556015496,20203617472906683744859754294589837,93547211807222825773913248820037427248134202735010,93547301119104611135072402598173622676228297079214,32026826679974988855762,15543241090885778422429276778112485477087550802534123237671365003619615053422539979226,93547479530522019664485402253699752199500912867804,27451565702758217431517,766338758678640145906396746826448980021088614284671456,10142294260395147136065585011800545,2248726793548432073200232875190673277762019,1393962083591657975272223380757917717117412,11329998273769535584764367175291858516746713575,10141789177232341224050741014641130,1043088755103505706913951309192893052620008457639260989529957968814538085606580151019815975423]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 7966017100141469892866339983524166060682796948171466113349973189040740210022874064583606640366061366500997261163235681740883865513673575623873390100288644126667005212210707837053220763618605573916451482283020836904079730591256821636721002962693694534329347978739661528103449608636239496474062428576635871810072309885925947122732881220106426182544691930427103964965069264374939138877777229678314876371601874812642878643284833002203075343225300946637879339597961539230921821057654858335249528529534263737066607782541018874048891838597544465440112012035612551957344821265564251762259177364307135905729243657151791231011242723337883150212595424154754806626758232110176467090612003507823060357955849870135455441053738967468147045116537533130715675808154832082662751944021911443228260783841512452716569101514545008449038209282420641055039081777375956980889637208694440882540228589108800600347737006824393092447711774024582148204316395345425005957150904367601407330597307361641194561178332779186638919176889293901513496783047078807559431709919069951434653741165498126342252966019063980291998152322939223108632240045551344594099153799661203737311109579139292313493420040173712690748654286396298346686034648651322871707431403350950808766872368722538507076925153540593572181110944942315601933000721471318535950582894786866930001701488755389867587506391336546936265398306815350787814218084746317653983605073187853203518808217471348618041460443890002943672813297131690332359037599110680380026265647870427497166230272300854464577364279838203819415206774167654881691337880371779541739935969672532752915286262290629185996751477939065813150004986449727646355184318567195406349738417842261282955885761703487358547620899762004060515660862096289542342390618253722784407013685790163730437344259195380346983577841739883461048897584248636284270604727066002877979061859669375540789192211399663986433599762972703182878596803426050835358891069784209504949219229537819789939600899437008493793120520261336314261395064341513988331223432467735434691543853497845119507768219981072356636965239207889211735973194176392570992079945474555090792360126207295133427794845457503890333052729054435491112750413781089964483398053802252201918511817850382227688928143615051728944541152650683639277631841795935400780225392516951403228501397006529974165860049409089980632778088917974763153349856138364487187951022220030085654102383192146215009775551701147959262362097526382254429082855119991834007724817273289973981743271220309249414301582733361933447597628459825873896552153283496728475284310378651449869070097908187302231220083056963918657605306792793148771003971007091110192836838788274825395166349113043649192305437457576441285555855017562324069040104755467997215933856733502035277562292277096333170615019005094513244316779674865149716970349228773035277078470771448178743585981747670945988616792680670483706432811041691087524944929203388554308219080245590149649395997029623043870626721080689514922009589529312484861810195670280035972422781)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [6277847114749174146813721969339953525797544125210792180506,1355847134777397157610118451066835865320223,10013482317147449703931052576645390356692212250349560152852163105456879034397956245799149742308136,93546854973526232046416438246674167623661090749229,170161387127459740430145699582395169585,5621609652715315536254845917761242342155190394307163823574432772176719,31338357201374969836036145887944525112295844774287436120111973,20771653702081896919065699692723048,421300193063317640856013492820590913487990680056433108154514815858,11419337388782862133430053935475106717461527411,2109668666425429129693687069556,2535592584787016844212437564277,2387031317591907678270123817847,2268133457181772439619415980923,6958513141782052069806173609686569031343946677,20203548145847665718470576551377847,3070162632316232565382242417592,170161874014254343838817085650420939707,231612009672812624670179891018161627906537540050736511322274820586416429218757,1742350739330183676772484214919250819464136,26861594224124881779658,2387031317592069924422390004683,93547479525074177425686701448283585631011325492182,11419364609377968146825806797727268300588465111,188610875775025916421225432,6277847119135552555517376711495845827937805973926699744223,3451282952444801689397174493677493970462831062466793667928146272205794,421299188530832643557767933809452576079085610314601615038832589823]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1145763940436522624679490549457362548473714410330644684575123103763665529042519079622443376082263153445869398897493384811608418870457004649411074261376487226281042839344002617690885627874038045079091212971422018078323152633472555358698593007214811703018040480321749767781366788104651628929944277755807884862354053172274177418811958681894661464137991201856212421479503278437253774273296237865641176670280874747825307214617897005269870355037977522609968540128998862575139098502379542289683421727315302215562696028605493257479830768736584505745544529491304937928716963167365540428316832644660978671539418581287934669939441291126700495398187192318889138564115976005059150042920981996986371756976470265251103399643597321720078964750443989178439032820298695213711533324893583345735383614129467604943231145754089584366945338732340994524335401852565981457482405598560003328992206627959223658325860225190155448119238969109007904277668211969077603811442453885507567361808013587943510690480849727379598850326648452925887853663150291786722150789105218092132455314318297878554085272374936509913577045609537626141299549177246817568523229116398930823975700092493520425361477314183718285094578621960111678046434858347590995909360202382400033929389584109828832407833053193932512901767750405906394229890078123193179695340643853756280682680986515700815871432103642314758938823660267046006383015714998332395249814605261073805617422803250275772392896316700615404547459980608712622019823984826780719659904001180200843937808258617320879749478451937792506304764594400660099439277776554338741349236993294177266628285917307307465240364937535221716548297989843178113289565912217102653393422615148971868121306436556430736445275038384267092739753074276647339133930773050313082761033332849704975715914859611690889824527281458196610462556933841099793281465492413542625472514406891618859729597275698348010227157960132255401630918916167365263768943137604420120307580015524322718076851003511386173360079067396605032093649885375586786330716190454262626915497905525251712500337847244895291498462743990855101981625403392795929340684122668720021782960845477176794831351532317932210202580978309186555693328199515282246074454005063619407557101778804221431511776644767045563941843124503493507137544870366730029901860823154237818400573113399962123644075112304676788423192337196748032196143498980485272993580554219162308782851058016363699024962823952458005064348341468724306576922035719464228187673505280792722759087269765862247829537752341515825815058366360274822201296198983953167869898354594320710040283774090281964358906635895997998239795134015921129932977391666758904000813920482332188681510530771071415237740039754954409643153189608042774489683717089337356910952759490687905028733860543621210276427361215525904578130130707550741893354797704723788720592919884293686591452663241823778623162105510120017893608798045368)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1393966071762472684154715839554244815141973,1393962083348219533963760094695635140099160,3451292827079329012847053596312535188882646488043849342744657392450658,11419370059878419647227282434956138003943013480,11419370059213156503269438718330208082356747370,20771693325836922584068280544017515,93547211872565015590718067372294513886856219606127,766340586894031006487031101176444870676326811318500465,1393966071681323238699628039599450726743157,25962742190879372964783418978614390,170161873984532899021816558618147699838,167497494786494425800171499262053760143,25475914766627096899858909533486224,35450820520069784995329456636011754838458376486068655052042093899658345625,159656302084164616919485696404340022151716273805941144507476823985611920899164264828026014,231611678281121854941296707757060747418509502373090594364592955210285269433512,1393966071681293516047654917806642240044210,2535602258555027240652827573428,170161387127464577460616898908135505079,28272977359459926703708990214409966935722127401587063822906065008659840234,1393966072005891309957411977757045969337682,766338759660052607719162407913848464812293211145780580,20771653705711036353817541805489513,206050947819839774313884876063313280394,231612120100754170908523662453247236429770388360010318317848585767166271176128,421299992196062108116853804102066759761698023644626347639631134157,421299188604440336083641812471608257024500575053864936541459987925,92815390514662262369031848287014025675357364829654,1043086765810574891869676101508117423195949520412416393630689592697616728884226974230057467360,70000468031373034144314409152769056711603606569901641918201434709926553729915818870523087086274100735]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1230033905315090996191395976164363987972986364483532879538388246230676497647824543833483137939741967660412368971218855803017281446576835294544570175563886780955366005553182148672470607891673165460391523082487413030520847580597207519977850383970661587910568692053780530185494758216656562340885690982225692082587804666722860943754319224000740505919390552119272046553552443104158300746191926218764464294064956900348374681043412381191818675652967066572573424619029118440589444974191832225233714427580008068936398514920848684266798933152407302415374882706104716589050787224431432049414487285875352275300700463896943652449311792874250958421314385839268663154012018064032697599603278798730501413581225077330332541246846779099697762701833183326844974801611952664365392709876682020768030019649474851277374992278994451032117355928534595487530449828761031007305591426992838701501325999969788404280769711116245267805338506442141267971629373348917025609413836024267903841229627308843936458218504590979492714151651351657236213113761187607199399458395629913774655685478443108994553159473618632944614506744769674594083633679547061617621473694392888506048179362394981846317600835457990851182972272802797173140003931994360238534466334032391257326123310388436639348916518862089039544241281204633260747777702860651356439072907749025624422444119871413368586340703981762123341965897343500807474753915097209943017577356600669522611273442632900406311307613052353557701927620951436322050098040823147811334323808339058497364560799854756521193722809376062294339429097508696237736690487618754450007750769375649755488056243815303976155221103256199994003703296890268326157712126129530560808082421966326953702781590291427052426689207847629979990390270648765670000709245997429639163405265510292445386939301781220640951979667984316008624349606176794349430799498166740265817255901447743039736686092026378373819940956202841925499848662877780902555470322323767253307108316504384335444608461379483381962486001052522269753972028900772830903955769882835375992164629253634446910803166701423076651246430445449813434143558121265931726656371959934897410367511460009278550447767317768149080583952623690448450905969409234931727647983222785037243158264512532533486438744078780032800195471203097944727337983209536197367829313601209221587085961045264649268449165464794968256328594887306077840762509012062727265867502354639534436202954826895594596907288146840646727729830339235106713108731774580294458982257924830102408661369415329243235568816477537281325322209430000263250379428505569647076636201540412764969245012836252970753762151636675252456903179770278838185329409357376116076475092120543401010397534014627160087217736398114746195770970604126002361015049069659661240342668587454611011218801361488182316836628102269860994726648744493537034712031448878285049286179414359060157024505826321995484539709443256157557523856403364664101430)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [93547211872565015590718067372295576745164372065945,20771653702081896919037111585095323,83313711648554234039494570496488653056131381870236,682505925914224600260111260120618356783959524544134836,628659074279295050436014336807635248710653167892016537444488724149,375211600784357575592428944107719068973643366331535626521965018833,4327328160484882783506413168345464810499093118028332409764862568710000,766338759660068963205847849729100564091670691853516762,25151356629110853625134670737817563,31338357201374969836036145887944525112295844774278639221522396,231611678281126798083833306225773622273058904303009705860949637247321630359532,70000434656574105121101768109748491265362255196880731247717048773391865651807029714361287932730195967]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 33032988201036578174731523060738005908906899151656209398986122666350540079727995165307814006553738076003069687820870408498864145324162322363720644113245746898689147186076716471834996385254864116747473411936508809274215249775128631077786661362271997983297012397098153327261307182308964615858294192811722407456474973262256779900892941697476934429105153590608373332440789096947629295267447848444716221018846864448748167488018449899578331594693942935511319509683124457955733475000655792244671188739488690381610820862937954631916232086792992791154645488288310359997815710851596172605847702487102992504448925171800138513848088152611474374360875670432050131533702695151446930606841576271893972854999202065447128795134470015524970185581247694973097355643026270433856715575094531343636351866610005828090965955299189600192056892562186036242008504758621362961539410464291116092539150375078005326631714819134979620192892395996137325264857974645038722221142865097081500373339069079059898827173066606837052176941272282303595650592106614984273300545104952819909269949331977410175160379760704687676503066773478531494846833702050060606149040754556234170150624861760006677355816761215467968385054153231296947119547979233489867844598610194658047802002788029986338730923810624429095753067502183309869705547386964834451435487037200993376608119759800639582000933301496225150773008893245098418482427875426813537478494523766053200585107221362849513747406636806790949264753439846533502510154800394236424382289634169771089434732860362527856890651689220577372362931713352094224518347379945507111355124846804811934616369582039007143943776619553244111941790472247174603965176181615169160920168004101606351715872711875366064719030404714237604578122029849687529500285108751490043703611635678993779919374185628456165365280332000630830241007617021171979868877401866058323999710204607844955810757672822155081605324568797264352663961693435050904604108872714555079514347339715461926765915240999818565565426333865477420254406899160650832360495885483627798861749116499671931233696132197480217157828025184248031029675221435296159970207601866575525748781299975760125270968547551531192031798195737562579482208589250111062871733770069055831211309656514209363202910238997299597184261690742049837986815392476285260140773353077425791232032059911375766979557943535472809129968729109004689189188154071025352431528183935846881678054667348355588156085395053892768550665518085653894548182603759902548726125410318034731303031007667299464531963403849970652330989397474380441285697137534632687718492696325744207086639071883327983502752549245387572736891199052757541248267978608490640205804851817050404857931595166152909820432954840609501929038614086836065702570026750579326963479752905658991758611762790605882689926512145112684930582394272734648524251181590850640827531580)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [206047540672280685552418947533039256023,11419337386787721629726326583532045146835010019,206044457448762978854064214886568477156,3763492480381408793662777606630,20771693316161383289875596305121768,20771693319792293269822352556704236,1393962083835076601077429068931225843810799,257527913382010391804920304,1101594442083884060963548082325947682532185007399027187,368630386612573168976912804960066610398295913791752856445794435578,167500902310498520961525473463497441788,139580364894585873573671014601460907407212316344829,17663899879534831543998402302323936017194566143]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 815322198860794257136178748854064476318406741070370510606691050533583818718195167703031315046104039981923919939400721277915763675587328767887872883550684926362757168610522915739172133363290502881433816052023100873297723348969079803353320998188920581924436076703116467741566615260780078968926640727512001205967663972086014660960022872983281506465621599469945063979602447186728252816204381700504231228096017506292355123658072169066329426470504439821056924449550416425119839440343350470180249260546111309829387592617230100848884293560949284858951298807315554362712708624004709606011356879171534691565909670408007390160118829450511797252537845073281491607660941538079969520666607647262505720601905912105601087829098022834647063778897154303772263154637790146989621691351896827737539506313016365195044552123954610061344565958394826996123258011204795630472911408236992414968518388547303186769431911913972836609886154020868418658955220122953776913492733706428357868937205056217600495671238162819454880518880452304700261120639012755624670128490633597129258262047830270460610727126620408964605770123602342791869253308619945591713166981178634145519016942761615179412736456749766338704760938455096994157811033891040510507092531018198293167452367954791291809764984366478100283213323513676177353397632651896841871243562513167063850851135605308959730356812993740893140931619037223503077689377970283935277039707113117466192818840336036058920376488206966759950151364801209383370399597251006153410879566729188743852358831995376880397049548971646528301203371656507565664535115577314746806226107269807479018319801770256969260060175708310346876427121855173650093992096026095454756422727012454665938320758477438853967572139324333342908731446394106974388611210607824355576886100872753315037387959059690130333436537959955706846590215836471914737485885241061998530859519441980897711280526106015984634106480960054792075284361022851947496570809236963406016136449096028247685268072384821860382402315402727759633750591693042002131840507902330496964037825954270947611985206350931867272788138432010284469853962667735914015938219877162353223643147544548481617348270348721378311503800739777617646266968654317058970958198935376818593016612803904735152599421817444503975491720628045379542959030685042274593209079390041225471502168117335329324906564917314040157733638210334856575979428299706394996963812498483968937416533388835223645833360258250780746977845655668619507434328191046476506009924052791285022457344755449007811048632651068721466979881660805823657515442516357954524947572240235994668061752655693866268437266185006172493104032811139084601482290830285195122988500514257053079980207535552668076724219044909232300346064161355801555253919702037598382123888786870799337150087999380450897953759548915581650891165009180355271004391993883325078369652183817560002060)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [3070196483124643542324197966342,332936935109978795468624487847085529836040672050803221411510375541210845430283,849419897817176200851592864895595791139340,3356918203198459035838401522333917042090253565975981991352130159395342,6179566832781650846424696853629121901750004525690774143510,696973397761173752458366480077894745866775,1393966071437934307737558459946718817501720,236619784278138670359580749563334672923,301056327482821818400784926,93547345720592349740337039910360460705121071677986,526612886613538394047295354007340422617085131875865153080446992984,1897368297448164111270908144104810116393464328964943066863436818637648739393389296,7258665220297877958278703385026966779641670985843578028804,18580866228942576397764406241280773,170161387176978552846058154223209431816,5149859979299074904277401105233644323462985295031126381525400346510091,1238076657496366618994812568332,1101538174270819592625854909522506370946814844176843533,1792733045892301342635363025678,286549955661304589926712079,2515783127043924559011962045200,2367224277700580852878193607441,281713662087026933195391762,20771544757314844211556651073684243,214005698323985027191161620,301056917940636395470996245,305893211622991661932364566,11419359170172627869505657931143700412711715607,305893211514905270875472664,288967363623807404859081497,281713514026588811704550170,11419337376151220286342901821014142729990325019,11419337390111684411658354710279563465502638876,20528096412485771494564612201661213,167502525418376822147102688461461046046,11419277493768641779502618823449935149691454239,19229992473986444324418563188081440,1393966071762353822565031231209334134162209,37487819466748268167970,34979134528229899420451,25679903520584933622564,170161873994446083363670658009019597605,20203696699860567391509100359107366,20771653708127116943424552990294823,20771653708127116366963800686871336,2495990593821332564853233468201,16677027686300771468074,1393962078560778458922934225201520410772267,20771693327044076849648708195599148,709461496648391012333756093841078500122197560247862061,37488323869906533663534,20771693301650436405631939551052591,20771713132869581255922530374271792,170161873984506295274799176934585418546,20771693319791407375676471205839667,20771653653718813152029197051249460,766340952269086405670265975879419767683372903673250613,170161711725222214277801845424852452150,286547593180824133759288119,305893211316746887271170872,154209028436700308670416637798101435193,20771693319790375024679627055874874,11419337379477211319160579045877659445714895675,3451289536271204204650120565712749126496870036511167600357374417584956,170161711725219796426162616166503039805,2367224278143302710647222846270,766340952447857187843148601554392007575726667319886655,162184964348595311135956495292905177920,10527215014066758554404194124471516428631950145,286549217611292103064568642,170161387008601780179795829504082854723,20771713134085000599667082953376580,301056917670420417828766533,20771683422307752566704254169957190,165507709819502735237403722964473365319,93547479546857565576953563466167533662944346653512,20771693282307770415293728176358217,20771693319788160748719498324755274,11419359170842272370527497968508797301361656651,766340952269434883394423385102481269383397016012211020,28272990844371380864516834549257379608909033518919123398690138309853496262,766340952447857157267172309211553114185786762032202719,1393962078966684183634110960283310193787872,886030987766058300730761457712697221539180645504861153,766339856142912853336885448992892585785148472495588322,421300393930426489250629213900553470629218767751753811668061012985,6277865082452845832332675557061043109048781950519725671421,421300393930426489250629164897896601470647863839534274464195691519]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 10293256549474841447736339911908218860605357224074714691689221384380812957020133179007370463135191609884079257896047908735425615675254468399357880138738915277148283593753672501742848231901257703264892033676550807616943939530460640287617507445726902496102016825790152246883284418848610872671857582446739438094351155025981566441087250433852000744816195540074160069184025772901253219659503939606142768544897700904239395515328573848967904598332580478016191114163218315587388513947311065540520471787284565632495533939019450814371050015984399610934428309824812061329556020150011023200785312158776480329234236482767749440619886039206728915864347015039401483578614097288969197617067062176360388777535359880167951409218844788554143639800908574946499606909846248154921442599607864435621569989729253897343575977423358544132534090552875639162179993040328467917094681710312029945057673563188631964407155750148468883800286562028510764093094358112067690018680645716277546110142971953120547270268553327252404682613763961281296533252539858382978203933639177039169906168078147566102831326781286082867395236882391473383842255635646757231703275354875095918441939977071774807955692954191518674379393165429255620108597252865777309189108044736821322739592146112215469468960632666369110752886397942181224103167732597474338912088162743571735185317518299502449670294422001412385847753953819032613034221366176494289454693744217885357331753173017234177506577072888817610254891040451744681727718704724189822075391609262821183802933165346848379924246912546488367795446142487787830506610092445223391627175785375466061576515858083868154917569901421003111776010987194749579614436951027171852390058016717982676772169006174734652561531214832303930272885955921914167497438001991975831046266288783582613480900981600481031109303417304577906827347410706688757200646390448842213203650510829176170190205166366693488115759913842852024102454915376939137862838973747734543375088810640671844905412555009380520278223281115347761214127363294515045168368865574172398987833691204464316825427361733168670240014213815179186097731844801121752753026808644813858242880713844398561772163516350190597063021592518364924262140827131751831148432802061125392160053148059952023055941613413826528425978334746729660475961706125981087472832732854649926110760229316924585681183481243890522867745368979618801675133351310347769971088943821693131592920597065974547463078539098902439341981141774179559954331785948407954004398855613823164347779378366483541941741926565661389506762542061006325948273886788020732605373027772375281903339627120365205550729509079105444881453309792933553595586085224036433374393607482950351204173696990639942603775148232648833448591098627672635025987219760188698765847634228355663592143929834743468002711214000555215170286760333915724177735897212455340632402373995273695158621756150363194606316327898863296590485712305207329391104395743473356974734581624108167288060476092561878826262559111848557923260457269391271138715225440632541426829984994938709571019116428304137808724626915228615647737461795197989963079290124355760568938661456273)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [20771653708120032312829740883788847,421299187084025142086054240971960105600443402542545840128310264913,379621155274132930663105727,18824344281913263342061810845893830,11151712112845908795969853706026904840993391962,24340129601038615233457583826257244,305894244352561382026790237,766340952269140851514074101756515794831839907357279606,93547479525041607850839123749574681880749023315320,3451289536070042584252240059846531963241764740533924191790681667028353,1017766367496581863223379556414232966764450048103040396,170161387157178765771671039705822938510,345608983114605519200241015892410736355752052933024324878979602592430426047893,20771653687574787137704757017068952,213351479175073726508293563716667065755,127329866662356620948602892622293883637760326439109593098931514119587065462931388648801791]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 54083835848134825250411778489577976921711401493392755860428541389247931445764927380152088802578446951595210166832398669541304714058379253365571750148248807271578232257636263723178621094501942431340553968267574400601483930086926283266961319463596023927138168892951576109518945281234863589725054258254877524197258859084287405655064471978328746565862525279260643228376904844184925453363411802520170916674542752302451891722767254318043728172351260941024278106562773432444141567038452077853587705566853060897783225785528683498530648629662753697873732593397099421031034374285138359343877799531085702252090737594773521838021737976634106485746393674376640313669639200864203603357505254262439138908901169966429942111856995149193749149658760460487818164111184440842800002599462704518858510853377136261925838422838700509348500752650007794196180316379274934845782379149537926206682805731442036588754813732457184498061245629116666298360840292983500186315371452110998106042702902622920284092399940620973710613247679778134787808829559541815250533872228549747453771990143911879452448447572564422221398634925951400918196848487104835556462760530692185033021618921708465415089892324883916342286854894732859905140101307241815644898881142496362877126344994125517906265067840294620999003315815520843406488930388769006807993542233818287276895571725038342513320304897951763054144047635897167418333509495229387251059290130927456822112945852578899403312401955072656953773085862280035188926077535547353974110550449591874539955314403806596953017711042724224400076107643931322223673056259100875932730224507459834632966825188952702882785044976832337151900638359962066663875607087156609085448720253980138306634271643910328808902735876848579965940440379341978766439789748629684989704616559440093425955069061462910832688296101714290967719804048871953157695395414127112183467067013927000544443887136428022663756289022392546565367062952626366455241240816730816144752717422406769204292599341306961019746034059408682936989341551856619936984899962131232290335893700593819325363732818163652367013234234020600753351913544008101978996741588059620637613972939446282799453108261419872134999697024410341451435690988180133644885215079804482617915712021767201780391281416166145186242022091713569731890813817133538353955587310373285058791705919460519290682206919481808216762558821226393926637861014411970051105083687796210995706459279500354500514792143647148210696797087430462436409555936240319473149711724429501886277274156287364080780645336647838607738351929483290667022329065269686197604123959423146066739732476101996987591637786782628470245069831378837298282219001132604732758243722896718837664452989742267964493831463933481075004050080421366023904877071024364373704396117668079909776532605827015912271503219070012319437179387061436870755859268972330039025098688318)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [6277847101229837981137762978328910918066609215946867230345,680645826161777091258467349897190781011595,766338757474345456681855782797933409143709498738624143,6277847101229837981137762978398245231673147395386314213010,421299187329227429818208706429404286198324579649262765557930673864,2773092081736095763897082103518,231611677620532402689963727285344811773955614667075944140134804544715582392319]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1610973913695337182558844195639536791700902050837634763856616569068089019441149073892753072042320082648714425676500221541551583807064824528674064832948486015378527041214575514504496714362415240032355057658458660280475697234391377088962311792333135367649788134185183626434550477336361170163725774849369689778550665543116716861781971569700364274970988520424943089711959710213042057886422599404745654424935487639970222676976443281415047843871161184338719053495270875373524002329621490012342920759980040309345051694383935760370585022124067758449903291919286498701254274928131353680701437997029673261469693600132476351167637266712725721564680873920972139414935340783245260543855841316079191221973584677767325372252836184053527638740057564133196242497310579034892302257239376880654407006124102603295595488375727042457760523955632237106508095765605688341598967229175543621897867478465936864004159680438402370050605976344051981434318000668994241088977292820676397293089781358918565967376275580969925837852698631571251877335556552366300388387935791855767181961714987273856046394552656643551916684641561928480283805751663415492863823386366518513805445658598977870766727093293041041549307495142134161593706805743657030418296240688489771517144836534372257475874297228259508179931021555097854406566288003269131907197111232428322587420176196864079429751115398519013100423183505320615285025631856457309441004791891198010710940140054822323225955014555301753923644598491646068866917255090369420542723421147255462755795232774301791997443586646713048696059360533171460674877005283553632167903786947519396888010230780677765642376092415982276595624102706711941792251608275576496960183063273405929361220205654854175664796605157296553836682268231887209491524985209998213713726282816671607910848319619457174231455572312378624363559150001477432335757916014747210335350402229091193473229168895908416705481139420037186951412754608071734782115556867017432693649486347626377512644356493533228098649047929961100275831727094830572875688869249197223033336081776643208808563050111158267388788398229845659048546882866932110511993708434161053766557060199978997024995115244910474202458793049079886786420684634300016968610160401574114624076580965463476517395055684593069801801026018030009304346012735718994102894696046122977204891953557654290543396219084050264068380276774280755777577258746614243449042882481729114476102092035777929973198961057439584282369291817245596455101257230857221990466235940403828766432741773194115046936421050455995336992658509739634143616225169596483832115071091484777382003930912112578926859640197695056863613779686128635729171049698795151458969025021571877196301724269735205887642074768881782185950757549462709371290975851915089760448818051798293618834132818367683740977049864622338428691426454913918067998740235944932)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [421300393930426489250629148543739225055192932750555467020923357439,2931567749578026538715784071430,26043881732821378235887833511905652,1897362863067401442836182829386647709491814576129286949024448380134637686674573823]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 25914314786802453862261270603728669784643096712444959673899921135413097412079267133208398977788261367334546074300002161997811102570040802904975866222241347551020137152169634089748744270314932682038723011781287318164238113462521123540041068521614634818648373229332338768624614776970080937500583492059640375218632134676199469650086771810375448719150740590753765962692618244053899292082261351367018770202614908036546899073674375202496025954226313655698131244459604350345129337370380317774752926771622490413578560513915013432438205516212059662142272744412308545837887912020984435237773915150176114012697944452348197180303509951995141886506838725623092065504261771031134823016358765070110603142774597671710291443143446562564253705415766895447560965306745596786298391471100314944647859519540077070577545698041270675967455522404804939597987288869629000113265428225800138291576162368114357272248065578824078388268563693477803019953949133214432176513942061273737675522668072655626671110931513550315500733291566081410270503497572467239316128456553606762122609785959724421799421493129090733288743004188585793453939276631459628321189790276512633280751590578314315425873468216647271198235184449222943277507124625946324003167270901607881785310603577203789946829263949739027482035150170167078411272778521773993783307980283637670738296544740886124639259817950993651615259127138946296337510982294203449477792980214939625593761555288949145097351215183276445976429978578960390612560835531182717440504275122606657224339232913463153446008218871091112532773304429523845233345190066519808454687207149152226469910254146352678147771079207085829047637231814922013870681892509660058461796475145850268336472113919110686044732699941392324961225567102569480790117516349403742150468878910633239440694242305944485321404854147651851148369204410414731433601372553269886721216024423257924886436824650748965403315258139525176435769106921513831508805424018313232348887481693507113986719370564637950603225143528483622419396996890708393796791578517406674841687763404569632699336859913691670125196422051632139861083302467804177733211452457772113616182424190189019093833916975002709452499095298749069966672267443257914174153386763609276487870131419748226920103279304399309464677118184157118127717289279412843861179650314334503694142815493431511335397047756450492818216590738453296312889545762722183109202303338426726156933112839383396015783231946003880602324195156668178124624856984180580981018069041925717232481659745390530071422460470924254374138028362869653469165454750557786011232896392266448596716729767651433473742311581797150910309379016002269579977102396937352336931327332299024765037642104220055113814721994549464911509295736549815845160422651859482487874)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [28272909865787646812739712437788362942514040710468395784717439717023304194,380882097059969607399760446978391983938673920848781965202507924184121645779485,93547211605755060630139102570267663041587873467030,7602063913683600640936269863112960728420336930087053871782,11240566587333577232212345939971613939767069376,275658109219477544166640333,3109858921414632362676747094894,1176419673409920244403935705712930753091718576467430256,5665004574754389143240332062211900967750519665,93547211785430796585721051718928448873597596748659,93547211785430796585721051719519735519854789020532,7871651430040320009740622852403195642548552970421985397634,3451282942601031105070765678440962269929486280482767373707463606717319,93547211785430796910249539126128602193809015458736,4327492739264761712185044600621519954866878792574488303806277831412674,150907002442317648297725393465158981394982406638533,1897368297116812955878122763489276391783953602146162297234258564241601035468950477,93547434923573143862829606052790180922451725011960,1236290456570256695177487906305774197067490082736196607]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 1581437451033938219457567350552943383374322336015639764762054638383659596069806405313272787057321316167648422059610973192315101286665649307763140027437968810512491065117863812680600447487756628156226070089709536307542728355887849299177408068782988318206190099761118434109835203465977322774760287196599425530787656252359152298975894521573353271732019746354744572738654055174402227863473902036937587418912107260283600529138135130546309243773534379142454961977924874978709868312760300264310136395239946192869003447902359786348446496571515884346007228253443754214392396414549208761513748917385011777058743951964339382709768669437730601765588100234347737720413288215147622924806756285741658251243195206534013538803558100481357567139203086924334459266931332049113513181679628029468265779726468203905278266995891832822365297649979427236608273594130857220601619609485864107782124821816112344931182041216693029184596941500736665309837881887071797082144084574068390552366843288313244260100428891875767624285908145727239850161725014593850822977908737600004513673683659801554184199200536615419792425741938122057300192919581632925783693002447747839759845461090623722321611514246561512562902588224408557542796152401795307260402383382627739412270902514168946033147116123388402638007003843142338504272656157983040672599858619852457778913489891109045300574293681679022797672838168381858821649159002542044627422577300376543950419483497635124111670731577452481316442969170109482120316426438232146278844756458959235228955562831111906086439549136295400552814711940868443162139438737056305437899783239911178314911586035941014210360165599421620370911955027617656892895487863332191696715731359345908072897593523529872494028743890209577611113316840908946329393988528244306534890007783685435546929238330188311240208058373404744550484741009927800602313009387938739677795132431564042871261477910217380686062878868482668282847407585336868308617771680852925379844218391969986924023709962820060532963001511529901943091555828820794241253086650809641907411901965414313269478721634731354198041987823682958074443720580497692921895252055454717211372096823299091927019210932233571928222125428255214166144173802608883365556528426444896385986547840244795706739756800461096387467095274867802773212235486930044099294073235493323907226578939546725492102049683687377023658374074545945470359931817059483474607658398002164844504545308798513064893919496224389399766987862724998012353883505152208615906560162936159143728490314415148164090880254162361209754721584086161556794642767221100205796143262391390978898137715971890832715754692515237002959118507810271567474489294516171582442941173995624368118639564533560885322835598388607891303094150334566033054579194918452272690027904639270445515559209927844506113170051051486494128078294264791049360232656214601)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [11419337376151220286342901821158257918066183265,8118320698084695017158836456261390490089081957,9991746650238081225783931664462431559112084585,20771653633166631496722732052008043,170161874024156652276576144341739654260,20771653705709264727734553343315098,2535602249699238847037441985691,2535602256783238937912722476434,766338759124655047218471840813747599353698404992437655,766338757474345456681855782797933408819410740196560370,20771653708120032312739558381604342,1897362862404833793544892067701246896164519965899423880287079057030853597791571449,57423059462502344155982798029643851542205543517033213938386998706753217453720313612822772992373398446086288100860,170161386592611608968015029945171332607]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 354598968423975651219504225274298403638766926070878617663715601967596479584956917317332735599973222728402486726076699206660406921645316361119655338727847803389013662715478100107294303919833578496326075752912875234593036272621242936714523512396040307287979419779398744708666266339254678285530957371436891599821549706479085500370356377039820387985434172081740004897767583365877401513147235149762938408066297931240507342602051292364344015529886559330679851563057223779756622594033531887120891146574662293869388739982484729734265830248941364215428642870783814093905786694506431660391818120711463950687860961363386133720087949252561064155995408811098909851605713196217690362178694940133764271775948426204157033086581485269894575284626327370447711989593995981895967758944266171517816985505148455416666516732905117337723218051707914713454402927469101407399504308283092848613514413612372929242830731107303492665756128732535311254425923435310915226644418335029890640608991809325164356831261099473090146762542594047876220517176721561759659946464456094415873315297332390756375768855532865099462688148725669894974188335488471623170880351503669893255105197163043174943813763023463727429311964728046612630569860939605144072625552725691776071714404713536587077795519340332097809214410352809099537282406584308386138053861449498185794281682271376451946258426239170854921609237114499564205001968854157755695256809060358855024950203269723217703692670426044393097837252643598182938929062426243905749295657598860699007760612507144136353241173792351237433095487673709412730596613798547625437186790060362923539168352268324868772993290106075131459594769328462586506337791966555848813579614210673731244228874343521579473046541285513328294378039688220921992754924363810172285367612288568400041457037124159061722702901681190070721139172700787667522578980826725275954018159971711981190068845852897535314802069387446125399111761454232506443674464428162357133602978713900994711869427908727760139051399848973421699242855577796137310975549921807184458054747928702434412021705563429418626285550686157229402820263091922588910302253672240163888108766893729452455316988474609011764192734080020130752533460225600241886005661727546987088481686175700536570155711853418872818629656076712842917012984247067260392473199187341163179819331887252977650665158179118591821598118940934002580389361989687468702320767995422047853696747060107077122730091051121035029355738246489150187017691844950688883084971127776040994898137582459213640046672376950108625106528727698234852063294248280029282289996494489416971712972178211027103558444019288201380774941058644506809203575079518763558436494552054868056553834711678323921914432295389914365341929410993589042568446217500937313162335611522574143390537949857275356945623674312320417591062642464283069120058784648516491660428957242739414399250991213)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [11419337354218147049573895078001937678945111589,670544265674134398031569930539072073547965592272522800,3179183568780278523239118917169,3451291182177495971064184073141084215474119632311550251742883786673724,170161873994446093842952680705628065563,6277856101522742094535765354404314737720677833804302044960,218839483141150066235821857,6277847120960556132694644027955458866092942626175000137646,421299188211974795103994828393271143599857572799360815920998928327,315254232066936401091640695913581231315016442700978363639672780931524797255016048974662664120048062297707320003416063]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 9853418552387563264268853827393164881615654004818224673158579148362288333305610075788719960768533718106931894363923480178158381989455836962761198891010190635672509499873863751260072679820538577561534145204089715071860201916281466339608634434614498260504311553645276065275948602855200936718167083821001771024468554256006182401219916801979366080056822857083207473975490187945068952950978999527255780173298923073314056356741989174156102547213927871033697994986953723450377446355989718226518221030806290455107349177073819661838923578193142468825478118918088101236068483240461845873526299767563403489806651088569197259809573872092845746499045720277790139555553800383812901780520431679586268035388371043691879838380704276322581342012901733724408437661436032461509157400104348146924746552937897400375697045773443704840382908467349123488146752396597477570026149981024465818303400373280752185494772469495573784902599137908946163164226532573701105220611083738059056577375029652562570747944878762080371816557436997071055007262149139246133311719098687399379298408763241608480897437859000288993967434313847301747231667014394288139599563352525969350878347103816977782226753092944674023475512541287171458438371705161128696640221054197801851643168582381476727667687268034571942463136893678319776300025182418511789006322096578256875276791732294438689117349393857107961637566789234294811099236556917135639043644707341105025696294965569910762000843257071044422065382208710610751265950382621374667433598912457042404994587167612365605605312312731851082262392748996218706130298509447394308605739669635744799949275297280799461999842390105420474449318635616555975911791608355662443243347770569582394318241217793420162746640030301561674138379859097546450399928046051119483363054591564593750473590179797845057219954101839830042967910527495367494944681927956681439008371697371717998324540292352523691708203146359990263713220963581029472636680984445254153258960528876001551188608216975673451895860514847544875845524446834089671941540081869323878365621692408051492204028168258272579488904154184432304623264736887628370641660065410048166686550644333017088662656690206127620701636958200458619449238204502608335067035520775039657970058268411452445299241084057082971752774341897059267540583613906192740984136991533901739225071331726103324682584851972257669996073489943118666470088913167752527223095532404870129946908528884520128871148320975002918702726633804077696599978755817515331064755788067450074153215935224405206728405641285973857540002581188485164901881393097424867977415346668771931866957183990128617462570483893577419623283368677625122236451245620183219029750935065037591684937341289412846385972169283752228919921590024741986826341678301718941607123413358994544205911732708658337191721587690500521616379415894954973071937472833861617)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [92084594876699109753303612442379658570369451446415,206045106664254554094147956291230552337,93547211605758383781476080720585261367082200486236,170161874024150609123307669085177663840,766338757474345456683316472835478574185712490390638983,6277847101230150213365898397802085606605931734590655713684,421300193136901376078059824678529811681332398037013010617960649140,51428148143836726248155966904062827592753109765359389050294763,7578292871338715635069498918714538623252396075807808702730939905462880302445014272506414673478603395505738239]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 6269689288119996542682131442873096799193133954746436186844356828087240067652820569346136983578789911815201001481088976783631427983674311561281141272352777316766985634398687043176228912332829538174751075774917370829083181155032641380664070931191621047233578749319682624413531000078523700888834388402757134392206236897663387259830705312769996129479568398448992079636675837318955751773506667714009650246416605025569553119910753661169975454150998031676877114038412533618559778463656894192982266670007900203268972014888763418217477670672473533076991164611144107402226579796071558564259285087810000097369611118010167896694620359519705429314771504107871016866803915004963899203984341886668103226980212705590087706252460757122801018216673148541841661363642322079247170799535749155695163990184453925450050905722169866763137927373943051254813144088240500908112655598857801229511884573516785643682169612429908978809427196894358492532158761518689600506106876683155146039479263327224210653810726912739517316147965255269276730107691020577739685009837124304692356967631419023131261249352676796632056534079199413794781985874435198210003246006108746067361634215406828668193938589530498924161402976549895830101224364103333417535202097842519341706540322939817434880803482307967734916777960068938947726459326595805144571079844655349255378437821763576755006833764378198175031680235636529894840497702555286068896080682847543863316127506277619933773737828881184494682600683351459541067051694584641645831595428878504477707489965222926404879564126160863142894617156147988987266345287272992868742624227935857784887501948475927750164202911391847124367742945078261367057248999441106370704612797990587416808138208733565683682651717304659505291448510677827708894803531847834502634963201332944715454842418791234297542070037576281836385391048923424382976552787407655359759235962449944921592887031031803791623085646564916950983288544831824998695407671692404180132823625507791395436717820286379732376654363979082343492856822113777261514749465849034820528276973713923563933588121644236361131202059822890167905231538011844779354676955970373607014068650920316390241347185221180704156906316718837119304129915447527645641817097625038219522113579837171647091387002084459485597117965085954431370871018973280484116304575309635753985946578559632542706339759720061371792965003152595933480667352708201090692125117528282275158659094798378371729265592660426748822766258495310883286367791750792157018475292753107227432982773962479941987492087749005905865734536132080873946298229675628124031941262393945244122750526444219322292006222874694760028945959736134903028338538532208427060220130731406551734155079035345155423326435074354433869410092214454300955910742877229664227427464373423605735656408675417638555014464)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [165504139639969764125759123822920749750,93547211605755060630287655374096338858248143524574,332930529548130078728286586460343607485460772622769955753311274526898022929319,766338757474378124455722788278449875112898079436461008,9367552709830941252069153823904527642287757446695049122770,62082567955673671961844356517499019039242132763016401601292555917283752102959547300750279415447918794048122278911]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 540651654806455020945886238512002967261607965313644664914579540202013443643326332341118710245831350892326978270516522336669276911082451570047744068730492877838429150942936645059471136574271113215232854089000179327098048647104033282242891145688453522655302119875006546762031411856521753499808381499310835886239459322887872017579382456320612609065725912166189700415442807002190651363217006316585022750472301788898089690793833740169572982451263071548049860256643246396064040260515645629475564208110278533461230918426463502339880585351438004332288324995488143988120161749990986677094685135837314466826305397748333765584248503883047914215459660019342685465315926470041288995886382872079951550559510870445020459820035607117620481080914024890701597548965222702634004293600325844038064893816554010345418548821565049850240452584330854336851589846573197528320654764250155999836633605717620985257946412686341145343102656803879063001855032146416753195181919879318428891903484138970300231554902749546913610342493119809381633619305032327078960958084270490482842003970347806927903562945020600508122262623414015064160486881035279296152363876727211801115461346175823818297560429302166405079587436220639658530036668797916533523065212091251924799072991862257326672535203683528957193845088258185811626258824185569365508859884354035858270828286595590777857201847415080202517862901052724562236606347318733996372234116530461846905512886812731491876625269304367216840145638165294594202589759750526887495186812401589851562992964056254781910953503930345351039391049500387644680000923402425850560118589568769614259534616824001459590125187180353560339581230609243697078490413098293585604915281572846957619616688684369916360622285498797273165615746063860851321227773917175939799169817000286335152981763709188463154912259980539527100523212392086937135028492271684605913782065388720925347048976862532988720285744517737554865354379497578270300169259295097553236695175522730175915965912700453777646029409881422109610647912623550348352195278374840173128822002821378493795855240177500951434070991429363061789456072094418210565721649244763724129559601796709567771844573475842653127084036267233583252615169111232569268397384019883816826309465012343237517126908308515031472902320657576441523908527679842471486399045914088751415849017658218595848763451225847538216182586165385866667356933039879107323160745069831906920289460350716723300154656893647211219326517008404587093119600553083129446411123477631890073491053476036613211628860862989559702586193908592234750698612331819137438583735331339415737247220417087185328127071077744232546788600961227285448060879837085385766620114137149839948031569179049741598974032550267976568646872681679578076855806619037217871403084174312643104944121357916286445075731171788018288749)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [1393962079372332403512438364013908408030635]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 428 s34 21504 (Replay.Compact.unpack 428 21504 93849614470550407045837681276876497477911938261606808493249631266681832230491445394090444664327279691595244586731353183887656592364584902780286809751041237492339454035767665183356882849354792595915897196252658006607120771474842694734340702564255180630962339392211441961647217965668893824949169041294473452567977662976976122482498485157362785549374036606088327813196852935601789417802831500911471950722707584710654749152190318719289562431227017599330610897029366555154517391437425757564291664448545173741379064099090858386552519039875028041093252762145697754007464458318985255365608746495084424532200427210905910481456404800185866045438404694625606184680938844955785017310647637231566628429525858605291436945993506921223155615400802119732105929133052577115674948437608629082307158318624835290999540252106545299542821406233765433033501313381779872886014213331546121902108145954386856249239465320979048773706743757635595791397773220282745437298893028509493570777473845716743333457678041485364890850460952615452864077121579169973840838834293554945757284984742306808423126492839178363828553214682245936583483479118307021000774720376291349207382866804085018529149351244299808696663954053071574208426171834681072315549879299982441875763613156727199758582906042509920826185660944156029721481413753360519872257985409477456088806692437703030216768106647299280516564090797626179950058367570587709989215738430347050455892049728785596874053659432406005780096955910582392253944073069937340668940622343163075546243906898962869894440054787480868901698359802239930167254160359215876871538916197813525249286052892278894864172244903684366849045805673226993661599764875799381318433376830673729789447159034608503932018638861163167487752280741325062896973553356981356864787907641998726780800676447349088295820240105900034932280412939060612560028519024874597680190067177969037968871555599186040817444022866371046625818294211146152114856768990463445460645578493196611450289939530737194956138936160086157192576356365309351689579209599886317666316309563379641548692285130410946895444849555634779465957624089453724603620977926991952448231668875834459457966873150701341024068396026028818078348036868607301777009970538519349813392055679614729333879611988906196226297295058183194081244009922639452111715543077356222375675192)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116696714934482728206603930037791502082694106586594964435174479248307574013952 := by
  have h := step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))) 21931
  rw [show get s35 21931 = 116696714934482728206603930037791502082694106586594964435174479248307574013952 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have bit6 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 60 = false := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 124 = true := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (116696714934482728206603930037791502082694106586594964435174479248307574013952 : Nat).testBit i → i=28 ∨ i=41 ∨ i=65 ∨ i=120 ∨ i=156 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=249 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116696714934482728206603930037791502082694106586594964435174479248307574013952 : Nat) < 2^k := lt_of_lt_of_le (show (116696714934482728206603930037791502082694106586594964435174479248307574013952 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116696714934482728206603930037791502082694106586594964435174479248307574013952 : Nat).testBit i.val → i.val=28 ∨ i.val=41 ∨ i.val=65 ∨ i.val=120 ∨ i.val=156 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=249 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
