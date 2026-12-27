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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))))) (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 20341837570051)))))) (.fork (.fork (.fork (.fork (leaf 37935634227203) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (leaf 39033266823171))) (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 109410601984131) (leaf 109411004637315)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 22541129293829))) (.fork (.fork (leaf 22541666164741) (leaf 22541666230281)) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 79791760533807327459983364))))) (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (.fork (leaf 110512261243017) (leaf 7379454317793297612932)) (.fork (leaf 41232558546947) (.fork (leaf 41232692764675) (leaf 41233498071043)))))) (.fork (.fork (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 24740152582149)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 81000833945388945089052676))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 7526974222789667537028)))) (.fork (.fork (leaf 7527046286980775231620) (leaf 1171471)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 1187857) (leaf 18143082831885))) (.fork (.fork (leaf 18143082831881) (leaf 18143082815497)) (.fork (leaf 44532435656717) (.fork (leaf 44532435656713) (leaf 82208726765350394861289480))))) (.fork (.fork (.fork (leaf 114908697043081) (leaf 114910844559497)) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080))) (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (.fork (leaf 7674638256168252833928) (leaf 1204243)))))) (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 83023128322179)) (.fork (leaf 85222151577731) (leaf 116008477155459))) (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 7748434236364146507923))))) (.fork (.fork (.fork (leaf 1220629) (leaf 46730922074131)) (.fork (leaf 46730922074117) (.fork (leaf 99516071190675) (leaf 117108257235091)))) (.fork (.fork (leaf 117110136283283) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136283269)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7822122132367603810436) (leaf 1237015)) (.fork (leaf 17044108140563) (leaf 30238247673875))) (.fork (.fork (leaf 30238650343447) (leaf 47832447000599)) (.fork (leaf 30238650327059) (.fork (leaf 47832447049751) (leaf 84023517438318590189256710))))) (.fork (.fork (.fork (leaf 87421443301523) (leaf 118207768879251)) (.fork (leaf 118208171548823) (leaf 6715326495144419672198))) (.fork (.fork (leaf 7896026202252887867526) (leaf 7896026205551422750854)) (.fork (leaf 1253401) (.fork (leaf 18143619768329) (leaf 48930482233367)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (leaf 84122774184073))) (.fork (.fork (leaf 101715094462613) (leaf 119307280507029)) (.fork (leaf 101715631349911) (.fork (leaf 101715094462601) (leaf 119307280507017))))) (.fork (.fork (.fork (leaf 119309428007063) (leaf 101715631349909)) (.fork (leaf 101715094446217) (.fork (leaf 119309428007061) (leaf 7969714099905612644488)))) (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (.fork (leaf 1269787) (leaf 32437673615379)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 50031738740763) (leaf 50031738707987)) (.fork (leaf 85232590831888008332066826) (leaf 102815008776339))) (.fork (.fork (leaf 120407194820755) (leaf 120409073901723)) (.fork (leaf 120409073868947) (.fork (leaf 8043492070650799079562) (leaf 8043618171440365453450))))) (.fork (.fork (.fork (leaf 1302559) (leaf 18144022454295)) (.fork (leaf 18144022454287) (leaf 34636831121435))) (.fork (.fork (leaf 52229017165847) (leaf 17044242358287)) (.fork (leaf 52228882915351) (.fork (leaf 88521357615247) (leaf 105014166282395)))))) (.fork (.fork (.fork (.fork (leaf 122606352326811) (leaf 105014166282391)) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 122608365592727) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054))))) (.fork (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934))) (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 53328528793625) (.fork (leaf 35736342749201) (leaf 53328528793617)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53330676293663) (leaf 35736342700049)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 87046200935750735069642768) (leaf 88521357598865)) (.fork (leaf 123705863954585) (.fork (leaf 123705863954577) (leaf 123705863905425))))) (.fork (.fork (.fork (leaf 7084274890716363292816) (leaf 1335331)) (.fork (leaf 21442960056323) (leaf 23641983311875))) (.fork (.fork (leaf 23642117529603) (leaf 87650737709102135901454371)) (.fork (leaf 91820295217283) (.fork (leaf 94019318472835) (leaf 94019452690563)))))) (.fork (.fork (.fork (.fork (leaf 98417767637123) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (leaf 1351717))) (.fork (.fork (leaf 55528088969251) (leaf 55528357404707)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 55528357404677) (leaf 88255274414894044026257412)) (.fork (leaf 99517145063587) (.fork (leaf 99517413499043) (leaf 125905692565667)))) (.fork (.fork (leaf 125906229436579) (leaf 99517413531813)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (leaf 125906229436549))) (.fork (.fork (leaf 8412490009117514285188) (leaf 1368103)) (.fork (leaf 30239321546787) (.fork (leaf 30239724216359) (leaf 56628540153895))))) (.fork (.fork (.fork (leaf 30239724199971) (leaf 56628540137507)) (.fork (leaf 56628540203047) (leaf 88859811120685952352403462))) (.fork (.fork (leaf 96218610196643) (leaf 127005338443943)) (.fork (leaf 127005338427555) (.fork (leaf 6715398561535624495238) (leaf 8486322021408760414342)))))) (.fork (.fork (.fork (.fork (leaf 8486322024707362447494) (leaf 8486322024707295297670)) (.fork (leaf 1384489) (leaf 26940786663461))) (.fork (.fork (leaf 57727112241189) (leaf 57727649128487)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))))) (.fork (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 8560081976655523119240) (leaf 8560118009301034123400)))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 32438747504683) (.fork (leaf 32438613270563) (leaf 58827831877675)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 32438747488291) (leaf 90068884478223274941366282)) (.fork (leaf 96218878664867) (leaf 102816082665643))) (.fork (.fork (leaf 129204361732267) (leaf 102815948431523)) (.fork (leaf 129205167038635) (.fork (leaf 102816082649251) (leaf 129204361715875))))) (.fork (.fork (.fork (leaf 129205167055019) (leaf 129205167022243)) (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314))) (.fork (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)) (.fork (leaf 1417261) (.fork (leaf 59926403964965) (leaf 90671650296583557193433100)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (leaf 97318390292645))) (.fork (.fork (leaf 130304007577771) (leaf 130303739125925)) (.fork (leaf 130304812884139) (.fork (leaf 130303739125901) (leaf 103915728511141))))) (.fork (.fork (.fork (leaf 130304812916909) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)))) (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (.fork (leaf 26941189349415) (leaf 61026184060971)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 61026184060967) (leaf 61026049810471)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 97318524510375)) (.fork (leaf 105015240155307) (.fork (leaf 131403519221931) (leaf 105015240155303))))) (.fork (.fork (.fork (leaf 131403519221927) (leaf 131404458762415)) (.fork (leaf 105015105904807) (leaf 105015105904783))) (.fork (.fork (leaf 131404458746023) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)))))) (.fork (.fork (.fork (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)) (.fork (leaf 1450033) (leaf 26941189365801))) (.fork (.fork (leaf 35737416622125) (leaf 62125695688749)) (.fork (leaf 35737416622121) (.fork (leaf 26941189333009) (leaf 62125695688745))))) (.fork (.fork (.fork (leaf 35737416622097) (leaf 62126769446959)) (.fork (leaf 35737416605737) (leaf 26941055115281))) (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (.fork (leaf 35737416572945) (leaf 62126769446953)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62126769446929) (leaf 97318524526761)) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 97318524493969) (leaf 132503030849705)) (.fork (leaf 132503030849681) (.fork (leaf 97318390276241) (leaf 132503030833321))))) (.fork (.fork (.fork (leaf 132503030833297) (leaf 132503030800529)) (.fork (leaf 7084346957107568115856) (leaf 8855301943827497320616))) (.fork (.fork (leaf 8855301943827497320592) (leaf 8855301943827497287824)) (.fork (leaf 8855301943827363070096) (.fork (leaf 1466419) (leaf 63225878470707)))))) (.fork (.fork (.fork (.fork (leaf 63225610002467) (leaf 63225610002451)) (.fork (leaf 63225878437923) (leaf 63225878437907))) (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (.fork (leaf 133603213598883) (leaf 133603213598867))))) (.fork (.fork (.fork (leaf 1482805) (leaf 103916265447589)) (.fork (leaf 103916265447573) (.fork (leaf 101716973625493) (leaf 134702591025301)))) (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9002857885867424645268) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 1515577) (.fork (leaf 35737953558569) (leaf 35737953558553))))) (.fork (.fork (.fork (leaf 66524816023607) (leaf 66524279136297)) (.fork (leaf 66524279136281) (leaf 35737953443865))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 66524279021593) (.fork (leaf 101716973658265) (leaf 9150449853405433495704)))))) (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 32439015923739)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178124557991190806554) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098))))) (.fork (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (.fork (leaf 9224227823600260169882) (leaf 1548349)))) (.fork (.fork (leaf 35738222026797) (leaf 68723839311931)) (.fork (leaf 68723570860077) (.fork (leaf 68723839311917) (leaf 95509714816837451367415836)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103916399665325) (leaf 139100906021045)) (.fork (leaf 139100906021037) (leaf 139100905971885))) (.fork (.fork (leaf 9298023808194401632412) (leaf 1564735)) (.fork (leaf 35738356244535) (.fork (leaf 35738356244527) (leaf 35738356244511))))) (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 34638576148527) (leaf 69823216705591)))))) (.fork (.fork (.fork (.fork (leaf 34638576082975) (leaf 69823216705583)) (.fork (leaf 34638307647519) (leaf 69823216672815))) (.fork (.fork (leaf 69823216672799) (leaf 105015911243935)) (.fork (leaf 140200551866543) (.fork (leaf 140200551866527) (leaf 140200551768223))))) (.fork (.fork (.fork (leaf 7084410014100092207262) (leaf 9371810785588751548590)) (.fork (leaf 9371810785588483047582) (.fork (leaf 35738221944865) (leaf 96716463925156082222497824)))) (.fork (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)) (.fork (leaf 96718788228421268019740704) (.fork (leaf 96718788228420168508112928) (leaf 1613893)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 55530505183301) (leaf 55531042054213)) (.fork (leaf 55531042086981) (leaf 55531042021381))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 125908377215173) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 125907840311429) (leaf 125908377182341))) (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 70) (.fork (leaf 198) (leaf 5839069255)))))) (.fork (.fork (.fork (.fork (leaf 6912811079) (leaf 6912925767)) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551))) (.fork (.fork (leaf 15503794375) (leaf 15503909063)) (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 1646665))))) (.fork (.fork (.fork (leaf 44535120453701) (leaf 48933166964805)) (.fork (leaf 48933703852103) (leaf 44535120453641))) (.fork (.fork (leaf 57730333745223) (leaf 48933166964745)) (.fork (leaf 114912455614661) (.fork (leaf 119310502125765) (leaf 128106595147973)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107132035271) (leaf 128107668906183))) (.fork (.fork (leaf 128106595147913) (leaf 74)) (.fork (leaf 202) (.fork (leaf 6107537483) (leaf 7181393995))))) (.fork (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 1679437)))))) (.fork (.fork (.fork (.fork (leaf 51132727140427) (leaf 59929625469003)) (.fork (leaf 59928551710733) (leaf 114912724082885))) (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 114912724082829) (.fork (leaf 121509793849541) (leaf 130305886871749))))) (.fork (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (.fork (leaf 130305886871693) (leaf 44535523139655)))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (.fork (leaf 1712209) (leaf 62127843418185)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 53331750363153) (leaf 62128917192721))) (.fork (.fork (leaf 101553310987325458780586000) (leaf 132506252353741)) (.fork (leaf 123709085556881) (.fork (leaf 132505178579089) (leaf 132506252353737))))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (leaf 8855446076609906966728))) (.fork (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072)) (.fork (leaf 63227623530515) (.fork (leaf 133605092925651) (leaf 133605361361107)))))) (.fork (.fork (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605092909203) (leaf 133605361344659))) (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 51133264076883) (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 121510330671253)) (.fork (leaf 9003002018649834406084) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)))) (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (.fork (leaf 1761367) (leaf 52232775721031)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 48934106488855) (leaf 52232641372183)) (.fork (leaf 118211661586583) (leaf 135804116066455))) (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 66526426882133) (.fork (leaf 66526963769431) (leaf 66526426882073))))) (.fork (.fork (.fork (leaf 66526963769429) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 103971162662587912732344344) (.fork (leaf 123709622509781) (leaf 119311441764505)))))) (.fork (.fork (.fork (.fork (leaf 123709622509721) (leaf 123709622493385)) (.fork (leaf 123709622493337) (leaf 119311307448473))) (.fork (.fork (leaf 123709622395033) (leaf 1794139)) (.fork (leaf 52233044189259) (.fork (leaf 67626206978123) (leaf 51133398212635))))) (.fork (.fork (.fork (leaf 52232909840411) (leaf 122610379350219)) (.fork (leaf 121510733439179) (.fork (leaf 138003542139083) (leaf 121510733373595)))) (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 138003407790235) (.fork (leaf 9224371956933029675162) (leaf 1810525)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725987057755) (leaf 68725718605909)) (.fork (leaf 68725987057749) (leaf 68725987057741))) (.fork (.fork (leaf 68725718556749) (leaf 105180088500219139439820828)) (.fork (leaf 123709890978005) (.fork (leaf 139103322218715) (leaf 139103053766869))))) (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (leaf 139103053717709))) (.fork (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028)) (.fork (leaf 9298167940976811278492) (.fork (leaf 9298154428528259072156) (leaf 9298167940976408625308)))))) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 69825498701911) (leaf 69825498701855))) (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (.fork (leaf 123710025195735) (leaf 140202833862875))))) (.fork (.fork (.fork (leaf 123710025195679) (leaf 140202833862871)) (.fork (leaf 123710025162911) (leaf 140202833862815))) (.fork (.fork (leaf 122610245099679) (leaf 140202699612319)) (.fork (leaf 140202699579551) (.fork (leaf 9371950412022486253726) (leaf 1843297)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332690051161) (leaf 53332690051105)) (.fork (leaf 53332690018337) (leaf 53332555800609))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 123710025212113) (leaf 123710025179345))))) (.fork (.fork (.fork (leaf 123709890961617) (leaf 9445746397716005191888)) (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840))) (.fork (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)) (.fork (leaf 9445746396616225063072) (.fork (leaf 63228831637603) (leaf 63229100073059)))))) (.fork (.fork (.fork (.fork (leaf 63228697403427) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (.fork (leaf 133606435250403) (leaf 133606166782115)) (.fork (leaf 8634112179769926238370) (.fork (leaf 1876069) (leaf 59930430971941))))) (.fork (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (.fork (leaf 107598678058756990325784612) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307497681061) (leaf 134706081079461)) (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 1892455))) (.fork (.fork (leaf 61029942616135) (leaf 57731273252903)) (.fork (leaf 65428391780423) (.fork (leaf 61029808136231) (leaf 131407277777095))))) (.fork (.fork (.fork (leaf 135805324288199) (leaf 128108608413863)) (.fork (leaf 131407143526599) (leaf 127008828350631))) (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 135805189808295) (.fork (leaf 9076870068535266394278) (leaf 1908841)))))) (.fork (.fork (.fork (.fork (leaf 66527500755045) (leaf 66528037642343)) (.fork (leaf 66527500754985) (leaf 66528037642341))) (.fork (.fork (leaf 62129454227497) (leaf 66527500738601)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121))))) (.fork (.fork (.fork (leaf 66527500509225) (leaf 132506789404901)) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 128108474212521)))) (.fork (.fork (leaf 132506789159081) (leaf 9150666052579048063176)) (.fork (leaf 9150666052579048063144) (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 61030211084363) (leaf 59930564976683)) (.fork (leaf 61030076604459) (leaf 131407546245323))) (.fork (.fork (leaf 138004616011979) (leaf 130307900137643)) (.fork (leaf 131407411962059) (.fork (leaf 138004750229707) (leaf 131407411765419))))) (.fork (.fork (.fork (leaf 129207851638955) (leaf 138004481532075)) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (.fork (leaf 62129722712109) (leaf 68726792478821)) (.fork (leaf 68726792478765) (.fork (leaf 68727060930661) (leaf 62129722662989)))))) (.fork (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (.fork (leaf 68726792429645) (leaf 68726792429613)) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630988) (leaf 110016382146554406048989228))))) (.fork (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 132507057873069) (.fork (leaf 139104127639781) (leaf 130307900350637)))) (.fork (.fork (leaf 139104127639725) (leaf 139104396091621)) (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590605) (leaf 139104127590573))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 9298240007368016167116) (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476))))) (.fork (.fork (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (leaf 69826572574827))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897071)) (.fork (leaf 69826572574767) (.fork (leaf 69826438324271) (leaf 69826438291503)))))) (.fork (.fork (.fork (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422)) (.fork (leaf 110621361574202983892762670) (leaf 140203907735787))) (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 131407411994799))))) (.fork (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462))) (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946225) (.fork (leaf 62129856913457) (leaf 62129722695729)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (.fork (leaf 132507192107217) (leaf 9445818464107210014928)) (.fork (leaf 9445818464107210014896) (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288))))) (.fork (.fork (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (.fork (leaf 7852679219) (leaf 8255365235)))))) (.fork (.fork (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451))) (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330419) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691))))) (.fork (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531)))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 16309182643))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 66528306159701))))) (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 64329148571733) (leaf 139104664576229))) (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732693) (.fork (leaf 134706483732661) (leaf 134706483601589)))))) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (leaf 66528440377431))) (.fork (.fork (leaf 66528440377399) (leaf 69826975260775)) (.fork (leaf 69826975260759) (.fork (leaf 69826975260727) (leaf 65428660215863))))) (.fork (.fork (.fork (leaf 65428660084791) (leaf 140204310421735)) (.fork (leaf 140204310421719) (.fork (leaf 9372063017957162926262) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (leaf 68727732068443))) (.fork (.fork (leaf 68727732068411) (leaf 69827243696235)) (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 67627683504187))))) (.fork (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 138005018665147)))))) (.fork (.fork (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 70926889492573) (leaf 114852675792889672658419804))) (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131228))))) (.fork (.fork (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)) (.fork (leaf 9445872513899808129212) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884)))) (.fork (.fork (leaf 2089087) (leaf 69827243663455)) (.fork (leaf 115457138711704186634747998) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 115457101795695841518534718) (leaf 140204310257855))) (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766))))) (.fork (.fork (.fork (leaf 9408965512754617893054) (leaf 70927023841401)) (.fork (leaf 70927023841393) (leaf 70927023841345))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (.fork (leaf 70927023743073) (leaf 70927023743041)))))) (.fork (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926621089889) (.fork (leaf 70926621089857) (leaf 70926620958785))))) (.fork (.fork (.fork (leaf 70926084087873) (leaf 3162371)) (.fork (leaf 3187075) (leaf 3195139))) (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (.fork (leaf 3285391) (leaf 3326211)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023))) (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3383707) (.fork (leaf 3211529) (leaf 3227913))))) (.fork (.fork (.fork (leaf 3326217) (leaf 3178765)) (.fork (leaf 3195149) (leaf 3211535))) (.fork (.fork (leaf 3244303) (leaf 3260687)) (.fork (leaf 3326223) (.fork (leaf 3457297) (leaf 3211543)))))) (.fork (.fork (.fork (.fork (leaf 3277079) (leaf 3326231)) (.fork (leaf 3490073) (leaf 3522841))) (.fork (.fork (leaf 3195163) (leaf 3244315)) (.fork (leaf 3277083) (.fork (leaf 3293467) (leaf 3326235))))) (.fork (.fork (.fork (leaf 3277089) (leaf 3359011)) (.fork (leaf 3178789) (.fork (leaf 3227943) (leaf 3326247)))) (.fork (.fork (leaf 3375401) (leaf 3408169)) (.fork (leaf 3424553) (.fork (leaf 3457321) (leaf 3195179)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3309867) (leaf 3326251)) (.fork (leaf 3375405) (leaf 3391789))) (.fork (.fork (leaf 3440941) (leaf 3359023)) (.fork (leaf 3408175) (.fork (leaf 3440943) (leaf 3457327))))) (.fork (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3424567) (leaf 3473719))) (.fork (.fork (leaf 3522871) (leaf 3359035)) (.fork (leaf 3391803) (.fork (leaf 3440955) (leaf 3473723)))))) (.fork (.fork (.fork (.fork (leaf 3522875) (leaf 3244349)) (.fork (leaf 3350935) (leaf 3375425))) (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (.fork (leaf 3506497) (leaf 3522881))))) (.fork (.fork (.fork (leaf 3547567) (leaf 3178821)) (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975)))) (.fork (.fork (leaf 3260743) (leaf 3293511)) (.fork (leaf 3342663) (.fork (leaf 3162443) (leaf 3195211)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3293515) (leaf 3342667))) (.fork (.fork (leaf 3178833) (leaf 3391829)) (.fork (leaf 3424597) (.fork (leaf 3539285) (leaf 3178841))))) (.fork (.fork (.fork (leaf 3178845) (leaf 3342685)) (.fork (leaf 3211615) (leaf 3244383))) (.fork (.fork (leaf 3277151) (leaf 3318163)) (.fork (leaf 3342687) (.fork (leaf 3490145) (leaf 3514795)))))) (.fork (.fork (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (leaf 3195245))) (.fork (.fork (leaf 3244397) (leaf 3309933)) (.fork (leaf 3211631) (.fork (leaf 3244399) (leaf 3260783))))) (.fork (.fork (.fork (leaf 3285391) (leaf 3309935)) (.fork (leaf 3342703) (.fork (leaf 3375473) (leaf 3408241)))) (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (.fork (leaf 3539315) (leaf 3252619)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251))) (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (.fork (leaf 3187075) (leaf 3219847))))) (.fork (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021))) (.fork (.fork (leaf 3473789) (leaf 3539325)) (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255)))))) (.fork (.fork (.fork (.fork (leaf 3441023) (leaf 3473791)) (.fork (leaf 3539327) (leaf 67))) (.fork (.fork (leaf 195) (leaf 90119)) (.fork (leaf 1138823) (.fork (leaf 10200743943) (leaf 10469212167))))) (.fork (.fork (.fork (leaf 10470088732) (leaf 11543830572)) (.fork (leaf 11678048302) (.fork (leaf 12214255623) (leaf 12214919222)))) (.fork (.fork (leaf 12482723847) (leaf 12483354682)) (.fork (leaf 14228185172) (.fork (leaf 15033491552) (leaf 15301927012)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16107044871) (leaf 16107233392)) (.fork (leaf 16912539772) (leaf 17046683655))) (.fork (.fork (leaf 17046757502) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 10469212171) (leaf 10470121500))))) (.fork (.fork (.fork (leaf 11543863340) (leaf 11678081070)) (.fork (leaf 12214951990) (leaf 12483387450))) (.fork (.fork (leaf 14228217940) (leaf 15033524320)) (.fork (leaf 15301959780) (.fork (leaf 16107266160) (leaf 16912572540)))))) (.fork (.fork (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (leaf 85771570872336))) (.fork (.fork (leaf 95667175669776) (leaf 100065222246416)) (.fork (leaf 102264245534736) (.fork (leaf 125353990062096) (leaf 131951059927056))))) (.fork (.fork (.fork (leaf 138548129792016) (leaf 85772107743256)) (.fork (leaf 86871619387416) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 100065759117336) (leaf 102264782405656)) (.fork (leaf 10201194520) (.fork (leaf 116558433779736) (leaf 123155503644696)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125354526933016) (leaf 131951596797976)) (.fork (leaf 138548666662936) (leaf 139648178307096))) (.fork (.fork (leaf 86871887822876) (leaf 94568469331996)) (.fork (leaf 95667980976156) (.fork (leaf 100066027552796) (leaf 102265050841116))))) (.fork (.fork (.fork (leaf 10469629980) (leaf 13892812828)) (.fork (leaf 116558702215196) (leaf 123155772080156))) (.fork (.fork (leaf 125354795368476) (leaf 131951865233436)) (.fork (leaf 138548935098396) (.fork (leaf 139648446742556) (leaf 95668115193886)))))) (.fork (.fork (.fork (.fork (leaf 100066161770526) (leaf 102265185058846)) (.fork (leaf 123155906297886) (leaf 131951999451166))) (.fork (.fork (leaf 138549069316126) (leaf 139648580960286)) (.fork (leaf 100067101294636) (.fork (leaf 102266124582956) (leaf 123156845821996))))) (.fork (.fork (.fork (leaf 125355869110316) (leaf 131952938975276)) (.fork (leaf 138550008840236) (.fork (leaf 139649520484396) (leaf 100067235512366)))) (.fork (.fork (leaf 102266258800686) (leaf 11677589550)) (.fork (leaf 116559910174766) (.fork (leaf 123156980039726) (leaf 125356003328046)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131953073193006) (leaf 138550143057966)) (.fork (leaf 139649654702126) (leaf 102266795671606))) (.fork (.fork (leaf 12214460470) (leaf 13893025846)) (.fork (leaf 116560447045686) (.fork (leaf 123157516910646) (leaf 125356540198966))))) (.fork (.fork (.fork (leaf 131953610063926) (leaf 138550679928886)) (.fork (leaf 139650191573046) (leaf 12482895930))) (.fork (.fork (leaf 116560715481146) (leaf 123157785346106)) (.fork (leaf 125356808634426) (.fork (leaf 131953878499386) (leaf 138550948364346)))))) (.fork (.fork (.fork (.fork (leaf 139650460008506) (leaf 16107044943)) (.fork (leaf 16107823216) (leaf 17046683727))) (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 131955623329876) (.fork (leaf 138552693194836) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 131956697071716)))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138554572243056) (.fork (leaf 139654083887216) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 17] (by decide)),⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [7, 19, 35] (by decide)),⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 0 [7, 21, 37] (by decide)),⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩,⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.sepC 7 (by decide)),(m.upC 7 0 [6, 5, 15] (by decide))⟩⟩,⟨⟨(m.upC 7 0 [6, 3, 15] (by decide)),(m.upC 7 0 [5, 3, 15] (by decide))⟩,⟨(m.upC 7 0 [5, 15, 39] (by decide)),⟨(m.upC 7 0 [3, 15, 39] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [5, 3, 39] (by decide)),(m.upC 7 1 [3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 0 [8, 14, 26] (by decide)),⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),⟨(m.upC 11 0 [10, 15, 3] (by decide)),(m.upC 11 0 [10, 15, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 27] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 15, 27] (by decide)),⟨(m.upC 11 1 [10, 3, 27] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 27, 43] (by decide)),(m.upC 11 1 [9, 15, 27] (by decide))⟩,⟨(m.upC 11 1 [9, 3, 27] (by decide)),⟨(m.upC 11 1 [9, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 0 [8, 28, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [8, 28, 44] (by decide)),⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 10] (by decide))⟩,⟨(m.upC 14 0 [15, 12, 6] (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [15, 10, 46] (by decide)),(m.upC 14 0 [12, 10, 6] (by decide))⟩,⟨(m.upC 14 0 [12, 10, 46] (by decide)),⟨(m.upC 14 1 [15, 12, 6] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [15, 10, 30] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 30] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.upC 14 1 [12, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩,⟨⟨(m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 1] (by decide)),⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 49] (by decide)),⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [19, 16, 26] (by decide)),⟨(m.upC 18 0 [19, 22, 26] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 50] (by decide)),⟨(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide)),(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.sepC 19 (by decide)),(m.upC 19 0 [18, 17, 23] (by decide))⟩⟩,⟨⟨(m.upC 19 0 [18, 17, 51] (by decide)),(m.upC 19 0 [18, 23, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 17] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 29, 53] (by decide)),⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [23, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),⟨(m.upC 22 0 [23, 20, 18] (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 22 0 [23, 18, 54] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 30] (by decide)),⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 18, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [23, 30, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 30] (by decide)),(m.upC 22 1 [20, 30, 6] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 31] (by decide)),⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 31] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),⟨(m.upC 23 0 [19, 31, 7] (by decide)),(m.upC 23 0 [19, 31, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))⟩⟩,⟨⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)),⟨(m.sepC 24 (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 25 (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 9] (by decide)),⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.upC 25 1 [27, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [26, 31, 19] (by decide)),(m.upC 27 0 [26, 31, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [26, 31, 59] (by decide)),(m.upC 27 0 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [31, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [31, 19, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [19, 11, 59] (by decide)),⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 28 (by decide)),(m.upC 28 0 [24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 61] (by decide)),⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩⟩,⟨⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 28, 26] (by decide)),⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 26, 22] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 14] (by decide)),(m.upC 30 0 [31, 26, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 14, 62] (by decide)),⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),⟨(m.upC 31 0 [29, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 33 0 [35, 37, 49] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 0 [35, 50] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),⟨(m.upC 36 0 [37, 44] (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 5] (by decide)),⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 35, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩,⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.upC 41 0 [40, 43, 45] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),⟨(m.upC 44 0 [45, 36, 60] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 40, 36] (by decide)),⟨(m.upC 44 1 [45, 36, 60] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [36, 60, 12] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩,⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [45, 43, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [45, 43, 39] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.upC 49 0 [51, 53, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.upC 49 1 [53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [54, 58, 34] (by decide)),⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [58, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),⟨(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 23] (by decide)),⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 53, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.upC 61 0 [63, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.upC 62 0 [60, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 31] (by decide)),⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),⟨(m.bitC 3 1 (by decide)),(m.bitC 3 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 3 5 (by decide)),(m.bitC 5 0 (by decide))⟩,⟨(m.bitC 5 1 (by decide)),(m.bitC 6 1 (by decide))⟩⟩,⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 6 3 (by decide))⟩,⟨(m.bitC 6 5 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 10 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 10 3 (by decide)),(m.bitC 10 5 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩,⟨⟨(m.bitC 12 1 (by decide)),(m.bitC 12 2 (by decide))⟩,⟨(m.bitC 12 3 (by decide)),⟨(m.bitC 12 4 (by decide)),(m.bitC 12 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 15 3 (by decide)),(m.bitC 16 0 (by decide))⟩,⟨(m.bitC 17 0 (by decide)),⟨(m.bitC 18 2 (by decide)),(m.bitC 18 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 19 0 (by decide)),(m.bitC 19 1 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),⟨(m.bitC 19 3 (by decide)),(m.bitC 20 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 20 4 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 22 1 (by decide)),⟨(m.bitC 22 2 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),(m.bitC 26 3 (by decide))⟩⟩,⟨⟨(m.bitC 26 5 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 28 5 (by decide)),(m.bitC 29 2 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩,⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨⟨(m.bitC 39 0 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 41 5 (by decide)),(m.bitC 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 45 0 (by decide)),(m.bitC 45 5 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩,⟨⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 46 5 (by decide)),⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),(m.bitC 53 1 (by decide))⟩⟩,⟨⟨(m.bitC 53 2 (by decide)),(m.bitC 53 4 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),⟨(m.bitC 54 2 (by decide)),(m.bitC 54 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 54 4 (by decide))⟩,⟨(m.bitC 54 5 (by decide)),⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.bitC 56 5 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩,⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩,⟨(m.pairC 2 1 4 1 (by decide)),⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 0 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),⟨(m.pairC 4 0 13 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩,⟨(m.pairC 7 0 28 0 (by decide)),⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 11 0 13 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 14 0 (by decide)),(m.pairC 13 0 21 0 (by decide))⟩,⟨(m.pairC 13 0 22 0 (by decide)),⟨(m.pairC 13 0 26 0 (by decide)),(m.pairC 13 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 38 0 (by decide)),(m.pairC 13 0 38 1 (by decide))⟩,⟨(m.pairC 13 0 41 0 (by decide)),(m.pairC 13 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 55 0 (by decide))⟩,⟨(m.pairC 13 0 61 0 (by decide)),⟨(m.pairC 13 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 21 0 26 0 (by decide)),⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩,⟨(m.pairC 21 0 61 0 (by decide)),⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩,⟨(m.pairC 26 0 41 0 (by decide)),⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 55 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩,⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩,⟨(m.pairC 28 0 49 0 (by decide)),⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 55 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 61 0 (by decide)),⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,28589718409226,81366276542475,151735020720140,81367350284301,151742536912910,310099059052559,327691245096976,362875617185809,327692318838803,362876690927636,433245435105301,362878838411286,433247582588951,433251877556248,59379802542107,332092513292316,340888606314525,464033908625438,340889143185439,464034445496352,393666775060513,464035519238178,85771840229411,94567933251620,94568470122533,367281180872742,376077273894951,376077810765864,393671070552105,499224186818602,23356280875,27651248172,27651706925,57720213551,62015180848,62015639601,62013018162,178140481753140,195732667797557,195734815412278,178140479787063,230921334984760,195732665831481,459649822396474,477242008440891,512426380529724,442056560644157,477244156055614,512428528144447,512430675628096,512426378563649,24430153794,28725579843,398961164933269543421546565,58794086470,63089053767,55033827400,63089512521,63086891082,34536232497912903700556,204530908565581,239718501879886,239714204815439,459650896138320,486040249208913,521224621297746,459650894303315,486039175204948,521223547293781,450852653797462,521227842523223,486039173369944,521223545458777,21745864795,25503961181,29798928479,21206896737,32174977212080062009442,208931102888035,195736424386660,208930563919973,472846644777062,543216462696551,208932176760936,270504827916393,204533591281770,208931637792875,490441517404268,486042933760109,552014168559726,486042931925103,490440978436208,481642737930353,552013629591666,34536448719079703908467,244119770468468,230925091967093,261713567125622,244119231500407,525629111111800,543221297156217,512434432610426,525628574109819,508035312357500,543222907768957,525628572143742,543220758188159,244120844341376,239722258862209,244120305373314,525630184984707,552018464051332,521231599505541,525629647851654,552019000922247,525629646016648,516831405510793,552017925083274,31947657355,33021399180,31410196621,31408623758,33021464719,31947067536,31946543249,31945494674,33020809363,33020285076,33019236501,26576785558,3664450022650534889795930886295,66311590040,67385331865,65774129306,65773605019,65772556444,67385397405,66311000222,66310475935,66309427360,67384742049,67384217762,67383169187,60941766820,60940718245,56645750950,302267762492004626020765863,274910391472296,266113224183977,266113223659690,274909317206187,274909316681900,257312835670189,556418657849518,556418657325231,556418656276656,538822176313521,538822175264946,538817880297651,279308438048948,266113761120437,266113760596150,266113759547575,279307900653752,279307900129465,279307899080890,261711418069179,261707123101884,560817241297085,560817240772798,279309511921855,274910928015552,274910927491265,274910926442690,279308974526659,279308974002372,279308972953797,270508584964294,270504289996999,560818852565192,556420268658889,556420268134602,556420267086027,560818315169996,560818314645709,560818313597134,552017925607631,552013630640336,4107749085576597714,30507002302834934255472677865918675,379611858025047785011482837,25962752060549764190518612958613719,3723878398533908715133967536345,35421856170492501987547,33945864616760112255198,35421892403824187412705,374793864665728548109258981,2416744297419774144179768430822,295012731564574974149791976,2525699939344351588941450088682,25962752021863400147132925538177259,25962752079892577304352679485509870,27451673835331179581681,295005647204103767823323380,251482546378130106297258230,30506011840789485172599468301488375,25962752021863695240977312612389112,311907879299243541086212346,23909610725211147211003,2416152829,4026765567,6174249216,10469216513,36780085507,38390698245,40538181895,44833149193,3490025739,4026896653,7248122127,11543089425,37853958419,38390829333,41612054807,45907022105,129757137703194,120959970414875,120959969890588,129756063437085,129756062912798,411265941475615,398071264547104,398071264022817,411265404080418,411265403556131,391706724319651455163306276,31289353326164871090469,33650536567599693697318,394124871286943072905269543,33945864629959086248232,186939257491753,472847183614250,481643276636459,468448598135084,481643813507373,472846644646190,481642737668399,226526510551344,235322603573553,222127925072178,508035851194675,516831944216884,503637265715509,508035312226615,2525699939344351588937154498872,229719520423821942130184506,110874169659,220047817025446136090661181,37635807919851809476927,379619974628471217820340545,257527913381994995692802371,2079954478262363281442927644996,2079965361398734984301899256133,276870726549865660946780487,111947911497,110876397898,29856974723800339790458176694391115,461828554846805744978694477,473913975381508598435877198,2476177510334555939557612818767,494455678061052546466845009,2535607095586705494856107430226,2297839181240535331792960917844,2367220645020199975997378335061,2060145022143449308805405741398,2476152119350389026210031047000,2476177510334592010144664064345,102822875482,116243075419,3733781910583041524623104545117,291385511383846930658562399,461828554846805749273661793,278084965896596592349352291,31288614639056880046437,3268312835528038054057002471783,291386101679666085457367401,102823137643,84567363949,116242747758,102286266735,113023684976,110874038641,101210362226,308311653576219430940381556,1709784646780773366659653855012440492937590,102284431735,3773395991840173693419877044600,696981374102783336584288512231770890441081,113021522298,83493359995,110337495420,696979375635865440794415236090395668844926,1862087914042038434918423728512,3080069778227238724361444069761,478750269027835068952154498,484784271504135513069195652,3723878398533872666537954611589,3819501137640591751,3070237586602510439716137669000,696981373615926277934134157719443315626378,37783490022612003590541,2535609512110016986025940717969,2198811231504886504404969623954,162185370026511246986551563982979010963,113022505364,27747218134252147839382,2535609513438380717716632736151,3783299521305122794240196153753,470287788290532664729211296,105505984929,8600633083084023788327799076557219,470277161668759962972721572,67797605706495997883648211980384342440,3070244840157428127491185906089,1992894264339822927009259099388007521128877,2416744297419774144189433156018,24015571433298488652639064568369587,81753850605307540441347916236635574709,24015492190628864552925920927945142,302266581756288517379789239,3723877189608053071708579172793,461828407236833154376339898,3763492480381354750471275680187,111948763580,309522645611327497235796414,10304702166201142054406405964435908,37783526058004213338566,37192671763905632932296,83493163466,111950074315,3793203041324257920268678074829,25151356591633120091278263918105039,3783299521305122734857978089936,241929556506479473904538696812158292433,3525801946881099906468214346194,25151445801896717317554086385226195,3525797111177821447951515521492,114095002069,2674044785940832235261180187095,102820975065,290165220424088119545827802,284125610047548079492993500,3723878399419406515654096589277,2357267556681259363553881133534,1881880445346907620353327534559,3179184781248341435960600039905,46773449806549502104435078530350984275945695023588,281711300074929634634568168,297430878405763610013012459,2535592586705838537843216519660,2535592586705838537842948084206,2535609513438380695726400180720,3169281252668854067275066937841,10304078169458791172989369094705650,309522645611292299977789940,1733320387077744297390018793973,114094805494,101209903607,20771713137710892578834817741558268,696981374102783336584288512231770889916926,302266581756288516842918399]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 63607067521037978084996570575292534714049006694167546531205966561494286202987017449736675949474280840846566474315164012751263980604015019989656766508611189709454742251315526504896984379458697849013014144918818642170324188601104465388489516249726878488540681997134738108441032213482983209608315675786676449401086447596830880953615198550607683643293791938305292091977919389855103564376555181544814018976070742704533013577832177787332080644369284548728765379991921363626123208105110295071509535885386861141194207657965195584702251249313288453620333733949020248601708046546022680642153958752799510669175515237270873065269087725959054436946189468368791569731606848066685010548010199520746326715412593255082789426659277614089118700706587135427506065923869324288620077807297749952619356704633773436831335269577403319847353039006392342656097973142563305951143203073501240581084256912757818147038732581636950137845440902702763018452854994342347718079065582609811643315808118068686798339874376878828387095098901201251911744268664944947951758189356840858673325014780489997547135909333791547176528945045315636087440592573863297369108945002011803804350285153656375507573468293562964134263605762820439313065031096637004846099568882030078519054775996839922208667775583334039366156340638581566928736454017837537965263989641982580216587299247444955447760236276459036859267171057404659549181664422436629362107934004087453234279212003658804231212317505126749648278081738043525251349160166593277938135800692610699582183383959823818388023991698946354838509572688341892881736117366252474345392708251972954431508799082493223652023704288387367199646408015814845591877834684050004482197421330901813438884873191045370029884082441732026742739895878998422920415702266251373921520894484460612541610934921087624832482523180002027444074532212854479907794774307248171689301776576484863695091175862099284228972767991176221193400087688844013606736593040273284241090338015516041571849047044074456096006277536899704782490112118933172412395446749860273405370686284750294387046576192193367035100222970640811389582733315066671480334231103050898288350414030309483524403246463371886027747052100291461731775003618065354524870199973007207561205672738117369213739492093799031993160403643865842596715214519633009230041055751649738281772505624719422807290854408312065900411274701595011905975169573399031311520424974106929395133909216401367363984757764129186992810005055843082452518462286239073438909548101923054883101657596680790892501359133977716837311256139419984735689595158473239038352410289712393027093292441585240193477117213016953284727957846100489315773801416410965563925611520390196012113335093223135946936004670242757720729465641574104432240135193478188275342167723729148565549302718614145433614809733347203985312726271451778012436616722540132128762697077989924145616272130197689212805001412679448103211438645137526810422446958208073387029089946131969660898004660003315576428300877068022450433251400501782145036416619759126357774477855785547505181702613866338172884668529089915373846964926925664322156539637280830969537295758563400481504674798774134221569576615540526931002454375253473228237309314459772685742648484185186674696838003353076202164922809229479789477601936864936079800597624768639739680781264029274339720494783036885720334863696377619868765586221566149683659547117459055080395552865515158511929935520507185440313539047127294332901314293235933231270207262412085298575680325553342206629527224546291070953625455221095113740384645095491623114499662750455212752358811358690265868579910518245422263827693778331342528446266874940599060829179743034656962211039070589226072714511835784192432833788110449316317465723913610084946477806587902609926535662235795921907001962984483909515758864051555236017742331704528868427828060468329552160515892802351500517743060497094571168786269874207680397387092747614190195195411653493610029005451357267685519610539561682806917390113983529220629108683164562507673990848208302673725896768338972871387518800187162244847806402430980723333984635499475699076351053049349142184228630089385897561902605138734233112465337002086263376851135485512935763507101656615705140022936942588567869858999656768942828713318556317911168566700516196876396600536375112703943163184630787173918835462444964629790224179826189142709086947589268784738771791453578916772904814676814296673398498202224642)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [37192671561571062813185,16815420743458435572145318164672261282710884875,75729922594317519256485578309858745209281148339661022053995031,36602664210315653419545,101212262938,29856974740725743986936139547644446,696982703330798953933988280747377105998373,25151356598886822673028006196384295,308312391481982579375968808,86177976873,3080073407070967122474071757354,70456386216624323759461067773664432686,30506011840789780536712606355067439,115170382384,461828554846790351815905842,3367340786149004507199608328755,24177890131257704209623073411109429,30992789678531565930422283925426742,3783298311641415349487571767863,30992789678531565930457468298039865,479948568225676996370371131,4288379048182891887777912721980,3733781910583041524623105069629,101210690110,479958604479581744309408320,70457359891139638563532955323616924228,110873776709,268405146651463656569279047,14006076773995675188055228005373995211708666440,24015403004544226530929624579445324,30506011840789780536677421982454349,25475914766627096899847914417197646,696982703574227489305465605738508566008399,3733752895034952956850417570384,30506011848043778176258150432543313,3733752895034952956850416652882,25151445798269497118827035401425492,2416735828444972180940004954709,114097164886,4209150892753042071183292895831,37635771961429442105945,696978715322273227601225813210044405650017,227305210955793596409877093,3723877189608053071699988222566,101209379431,3723878398533908723922275439209,3723878398533908688737902826091,268405146651490075718423150,116242879087,3763492480676610742045980365425,3783299521305122776637540635254,3783299521305122741453168022135,24015403004544226548948421135438456,253892933046530587658666959617190630014,102821302911,696982703330828645146361929322973008728707,696979375635865440794415236090395400508037,2080014525801965732134944946546010033033863,31289353326164871647880,30507002302834934255441881071325834,2292419178002394448254877134422637060821648,213351479155282403686396023352931914386,3109780340941191465814249509523,22717170333585490824875045145940628,3763492480381300654491941311127,30506011840789780536712618435154584,111947453081,3179160593728676871368181158555,162184964378319173067663356096038965916,113021063837,86177518238,3763492480381408776077034001055,374776154674522877107835553,3070166259093691429063660081826,67798417171261757632956485501488140967,27747218134218052375209,257527470516024240295744170,696982703574227483259065458010140110721708,2476177510334501825987165655725,3723878398533818651929728488112,114094019249,4080405121582948001594859852466,25962752060549764298607203038302899,3179184781248251330974113829558,302259497341767517918794423,25962752021863695240977312612127416,109799772857,461828554846790343225610938,2416716485041508486718147039931,37339633152170875228861,3070233959825105641224507953854,20122260008790461174800590100402879,24015571418791378817272311907095233,24015403004543193405155310282773186,3723878399419406482655862362819,25151356598887265412911167240442564,3733781910583041515824864039621,116241765062,30506011840787714231125196656087751,295005647150034184015811272,3080149569840360739476367479497,25962752021863695313052503131984586,388084079850297972158829259,3070273863969513885511768937164,305895129976429694563029710,163514598081719703039442565708676731601,305893801864919384413311699,34831632655246777520853,111949288151,3070233959382329738058779628248,454574557099129818909020891,3624823851101936661010415194844,285340734711801393967174366,696981374102783355927101626065837685215968,83086648750900355681845256572353123042,374784271350003903954096868,489630011036498777707057902,3466348180898822679940456747760,3723878399124258614864468775667,3783299521305122770042350179060,70456386216624325530816945786311742200,9317956058027188911068416241286539404453251273538647954172,32470161148251430589182,99063206655,25962752021863695096846731642180352,224883225155995071631201025,2047375332365407684828060050179816663683846,454574999821002989960434442,379620269776376397172642572,37192743713720954688273,1257893374844260006642536715026,10304662526724178028491843487175444,3793203040733890052314860622613,85080896402689045516077917554661626650,304674690433802035743036187,3654553757219443239057912435484,32470107067659619963677,85080734054267234404707669726008054569,302267467254038449236808501,188614860271684261275112246,4576057476125528888,29856974733472189105270564448539449,35420667275173707649851,26861378024972473799485,3179176310059605878508534666046,166172485690399667443894345174160053057,37487062721259958670147,383168100815253521239532163320635263188547134939370308,220050178208687569570337605,33059484033738884518727,272041074722333990310548301,16772098722737419833344466591986353492928369486,4540129834176254800,23909772878986988360529,32321614270791040504659,25962752021863695240970715810796373,37191986873674107360087,3763492480381300700669818606424,270822406301289403860783961,25962752079892577412450068075025242,304672329250560597161808731,37486702611429177889629,470287197922664710911759199,459410703171527897864082273,212686865117708156677037263273415971684,295012731564574974148907878,276870726549887653323346792,25962752089563983969364899496498025,85080896402675740690495679971961869163,680637185043761743939122031412482794525548,30506011840789780536690616122512237,33060384698677232178031,30507259758095331026126583596061552,3773396000105323967916474635121,85080734133505069652937873131429991284,2416724952245188739340851319670,85080734133502650030519274997690798967,85080896402675740690495677771059336056,25962752094399687247816819125556090,374785156793719442012574588,468280382616925646485327670351186534470526,282920816586768156946469759,2515763782460643874219018294144,2515784337298990773598057010049,2377097571032919136386000229250,2377133843235266624492458087299,308312538371242875119604612,278084522940441686430323589,2377115705658155273126285284230,2218641246004390461198912328583,2278072040624018564600384328584,3763492480381408751883483222922,3644650234838908650420291539852,85080409446555291025279223808734008205,10385831803405642649075439992345495,30108185147923100734360,32173968282603196322713,32174472685761461818266,34535655966782998516635,33945288098829181195164,33945288098829449794461,26861594246142497985438,34535439789602838221727,27451890065298370401184,34535655962384952005537,29517817271173190390690,31584104809011551474595,30107896891158669956004,31584104822205691007909,26861305980577678693286,33945288085635041661863,31436639013189729227688,285340291935891636538872746,360275537912893099765470123,340930363327552033328272300,442485446296811935570006957,442483380261475680100225966,336094069753274360757031855,319167042135229309839872944,324003335781555780356019121,442485446314837330271343538,355439244482743809409618867,423138205676134613663028148,308303831273901293110203317,272040779628476411782599606,253902021312832249476518839,406213243949297436000261048,19554540751508868847430991642235844,3070244848864345375677988148165,1257898213499503969488221246406,1257819624170995367112986006471,2773092083064675681564833223624,3723878398533872686328894493641,3783298311641415378067088446410,3723878398533908730530352501707,3109856503562975099229216084940,9979718091468205620281728056234957,30911660032861337989466484223644622,35049271596843900279592537636475855,67796956609947007405797159546214552528,493256788495342665231176657,493257378863210619048629202,4278468282136083506145896502227,4090272371908672979719595070421,113023030230,105503953879,105504412632,105504936921,105507099610,475112864947218479671546844,475123491568991181428036574,106577564639,106578547680,107651503073,107654648802,484794307758040261008233444,484794898125908214825685990,108725638119,489630601404366731524510697,109799379946,109799248875,109798790124,109798986733,109799904238,282920816586768161509872623,282920816586768159362388976,282920816586768155604292593,282920816586783554941096946,282920816586768157751776243,282920816586768158288647156,282920816586801147127141365,282920816586768156141163510,2317687329479273155656084755447,2317687329479129040465861415928,2317699420803900954982858232825,2317687330660261093148757726202,2515777080644479486748745667579,2317687329479345213251196425212,2377127796244516895956285658109,2495970040015913402349822809086,2317687329479093011668305581055]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 51220271299493355225075296098433899345331281040161396093924784284472659029816385018091589864240809552820919617520603638108526370887151964954056943059388909966425454624732645137226394113923276519393973425156074155799147768703701920707618097940482834926433237994056217676687319413609590481976304204091593177717235707971306432060422410683814334981575121361669548825570241252033207317862255227114357851100525410574662528703545357912646285207726098177633287132252891008057214718728235077763283116890418462394413435288594736591702530437023633133720521151091682363092103200367860982872699258209926714150976519890912023307366110620862690913184433668504307653514476523256673895665498131792374256768668969525515013720664815644111233616726626153507167686727822674586710650118739412318558249921558425762889194174002202542038057546565308707633556142127387646041521241662497941967133318747121577111457161754228312421319902908168756252383898818050140543406266173610079618773691072678906290644883602352581603780587723578761406709473987640497925873011125247896989242411811688368661885129481611240441576972811378907326429721491543283844899160625113075106053217623969602089037324090772329128111282299473847992189614668839843741700283294533786635116712462979382950720249559635306081188787909728857918296667586741310059102352094075014174820642147984131011457793364399840499486593967403061271329894285773637278897017332936053308164457124843879237726975700158868578382032672588629907715562878198436159046811386130719158673697052910914930166716448087915750883294252055682782344561497022387823757751617669488595623536131738026900871997422595735385790165593573093675201783667930514820650399805018615463781037526756138123496604248314420448110136035444859107691989289080495023740711420064053337118844392706893437439323798981268174850974876504204520222690225789121571049058541836004364972034712396899123620286607939689680616019164735825048573769713460245688816291988987332398276969154384191150096681081127179909365656833130166750421985358850765148104948889658164987301689521785224709217337761893073068436553691944468750444152253369719466281037155234584476111291452032488664964466439832901733126505493228426088703445431679283183966221218075611518345745263597622791921663786905583589349413125992604264875614870108901172770816165324489770828025717452060829288291373313680916330757713857668871133199483237579250072541167367490005467115321593287719670610665717187875776593675637629226106385454903581992106194027059121911612123299757533433671956838725789856463420588193891247107873055490343560566376790254392075286037875045072487994690864589763728416034051213333593396113865343091261325604421081444810051089702871684759270671831647318020835957456942784382607696632820815671186862483744400711600515649946603362158036848297464713666080701155016196837931219741672939664753358426710397423752280384198988699412844063060894690226617821884229725272406224214536582556148738298803098363015664709658768999852253638482381908062593163144889857851340356487103955554655446167219762095902898676909971319829163252100581459264265880973953295016640805482162781510371546061653859197930512372396100496771592353533035574038156952202055416385876130911887441085627258830940996761084939809349541434232954357106172542375735661349185077753417863521102425509734209043212965490876291174514697796806565653998134548089699348577188381724185488855032766198471070809325436774856406288852514754992120852791266770596582696570747305006454362784248040629017507124449061489409894950564155444969903943756920557037342791837506958359248425498729741649724888326724860928219151490636989415673464107253253521570336738410679811384213697962235343683813594763387478352521907850230544864103099312362010568218844619354611023122196972836546578149473898811147214957248763666018785030311650241408446609476856001723455895165521351080447292939892775462335090977287046932085269982073650392824777318069421135031760015780131634451464206811397880162195077465598)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2317687329478804772491765748736,34536232493501968684033,30255578934535570723842,34682797512225863111683,4863988760683451398,4863953572553266185,25680714368654209061900,25680678313468911031311,309522645737428285192541201,39845561740338169025555,32470161148247404024853,20284796639806441709928708836299801,1198451700629332496592531133469,4169536812676645655879899419678,3179184781248341367782288167968,295012731564541987458782241,295012731618629172310709282,279819694398664145425769331780353823780,37487134778853997384742,37487135036140255417385,1723408403692193909041206793261,278084522940465881591714865,295012731618624756815860786,3723878398533530386369204687923,3070237586602510439716138193972,26861197825993812513846,35569448322215824233528,3070237586602564485112032072761,2099742175634949512620741104699,388084079742198385351595068,302264663006639271734514751,2060145022143449308805405611072,2476148492572930182314990343235,3819512132756706373,2525695107773648276458404779078,2416739461273719756116578145351,4576066273292424268,280495733139332452742370381,2476144861072528324441068770383,37488252071820866032721,2317670402008627025684533744722,26043881732822558899625518589285459,30831778316589461103425851427263574,388083340809480362934342744,256319725251937743998358618,270825064199759061132022876,2228560484715800079741590738013,85080734133505068915752721102109676640,249913038346299138246847887147439756387,167502525477800362327216208234809529446,155537688445777277235920120474265064552,460619628919076135833965673,2347406355559875410397355840618,302267467019816075650634860,32174472685761461916781,1377629194593401295419422526826369738511473,2416739461273719753907621893236,696978715322273227600782983254887592301686,37044413121220783445111,208703562655783283247874723706804442235,30507259808878185001849201125790846,94230647935,156867889997223168094090569998993855617,63810651965122397204138449283530167429,2476164203885642158507327034502,2525624985795799388758018593929,85080409258360599022162506002838885517,1703601363063627824642283934862,224883226236867782588109967,188613679680063543058404496,308313128739110827594749074,2476109802223759500195002422419,308312391481982578569745556,383169562539996314090547665756871221550233069853807790,10385831803404903968651367227888826,32764300128355721909436,3723878398533314149815147074749,3070273862641348312204681221310,2337456890013122228009368130753,3733781919438559667073521161410,264782796933714012697236676,308303831273901288814613701,2238410805652363463629657445574,295012731564508993519981767,696981374102783355927101626065837685740744,273243506459275586067207369,308312391481967185406956746,10081102089497421340724027127547248812059661516,2228558066273847025726294824141,3723869935315049452601081599183,93546855044315599650320922202090124173254996137170,25151386309447765522154606459917523,2159214076980314538672990852308,28883389355890008650011861386040534,443691420259010822885676247,383169562540050774555539197003826170395459538651518185,229723652998950395410486506,24015403004543045831202720606360811,3723878398533656513547049145580,2387020430027524740010880537837,3842681951956134581177951196398,3763492480381300674281539540209,2535592584787124932813792482546,286549955535098258517791988,37783490024808610927862,309522350535433726526887159,307104498662050249546667256,11419359166853939276727489570301692967058806012,2535609513880958484494896010496,307100218566825491315856642,3109858921414632362678089487619,304674986644565520563868932,19148892559436573398894741836928261,3724005349912121789189585638663,83086567542033778560863185592665511180,309522645611320897482626319,3733781917667456045622029194512,287759176754973586400646417,696981374021624002115848816784934402692371,4107742508908418324,18662045389796670932001409809126677,275661947511497510402856215,20447055915425843611800941093590298,309522645611320900167079195,37045314008291889779997,2238421686427551918456736683294,499305107644886658792232223,295012731672674566862411040,5397357526730481009848130093306693315467613475,2387020430027524740010343666980,1328615238961551985236105982890215088198949,309522645467177112707241255,20365995605281247586097345128961324,2159163297520647770226830480713,144902403591351316127886677234905126218,15172846946064592977805315045987661,2387033729982698209565729756494,36455018197933184128336,34831632655242214118738,11419293828651806578139780986464524382600303958,25962752096817538851017280992875866,3179184781248089192591434487131,2159214076980386613859214824796,32764840562511371801957,297428959638095568348845416,696982703574217583366856150860193460917609,25962752021863400093072131648689536,309522645611320887280113025,691536856150918650112532729344155108447619,11240887867063642683024572968393409881541842317,295010370201167567220512142,19554590255807385621880844437034384,628608254103506612568437919512816461300472569293975172124856489365,309522645467170511610942870,309522645467163914541176215,158197361104602996403881832455363663261,25962752060549764262578405214033311,696981374102832883207163850541287111136674,696978715322273238481558189741706977777060,25151356650877569018342764038395301,5397134272916944778554550091983957481145275814,309522645683378491520423335,3109856503562993133419739551144,193451598171349688572155306,3783299521305176813237878625707,28042438110221288936881,3549179592655148467,11419370057883928557015418172918104929554273719,696978715159984189434856885181354175927738,227305653569584767202825660,2476166622032429292946103637438,272040040677724198036313535,25680714168521618855361,1361289658887129437629985866436475190384069,2347411190672011249859039204806,290167581445112009000785351,25714074064434744971474952225306577451899612429104711260411341,2535609509748473419229479867854,3733781917667420008022474757584,33208084954392925541842,67797605706495997293460516603259196884,11419293828651806578145828566555236372990268890,309518217960358055976408539,19230042004891512724025267222091228,19554590269110882462064580295005662,2416720116099134423836301366751,309518217906306064357266913,461828554846816746537981411,29856974740725743986936139279144420,2357324384901914691888170341861,304684728399169200084915688,19311171596153290128352630305920491,309518217960349259883517420,297428516916237797708994029,20690514167402745472228194331530734,30506001937269466199600823354562031,62276107467147748232643990811998510291053158996045869745509878,28883300220580402643788181124978167,2535573241236033231802486789624,309522350427382521721099769,34536448719079704204794,25962752021863400093087530717976059,305895130084535885419648509,188614860848215382859585022,3793203040733890052310565656063]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 7117984946160489353852413653150365362654121199354598341203002175520086789833616958566699402414993189700428648602885699486169202448109553828240069098294911283191349887646858275560106958034831468362665344751732994262422480199402499466755101400338640943470210645946656365811815884023699602817313665415232000157057231066418264350086401299420686081878142842999136835154253157818529349234517384141529068953650330401759204456062001491846235679446744303162969521073294965626969401653241099275447938901548722468346946495299306455841320666804237799062040796491506686730482146767447449637024676858992004475885961069544540295702754161059990155850604006343289368692035372765636458270177994041352004654780379545163302335990190408276412213850030274510226605987975116063849924393928037227122949577014802521421240784130341756109896818865139447603744581697099827315394278464174810925083327130527904979655117538309278115506914797908379135193895717366343502719235184152221089927461090359950249730784090600287479663066371711982392056415046432517059402019533463088337168336218385905154529374632485057732988327254654204546045809580411926485119403189766809152262034984978256873399655198990764286921174214376930998748258566628594694665282307479689538237663234380571863738732145039006574629933255052011405326452536763830944609166059037120733755454098429951148562785583812924207167752339206207307876926137642063385175706119223631366356928029222356436895113826206930310943072088509185696373963124055653515090389598299607189539268784260399759375641142890754828985141315228127851033530108812968795543306162058657389040521672722612897414136705223708566531686328774656779878177185995464442011518642078519423131134036275462928334603168636937570982905492374435572420752253980584941570058978219151778629192858055347568701744366983486824332614642827308436120080459087976999682034689889419886252753091548452369188643121847010895887140777606357765205774816092557118194861695626090054291279665063892225307434347932188880093284311447299627503955508699078886586551539793727549736752232197150004466738903584270981543603585568769904218459112135248731962336130305821172778935726772019771908197769196428615210019288286154337307834768850775213410262392523754529280177292859274275930483204964855854535315698305856963015433311693845251699601512146802943253431802355648720431862054489981658544396935933779901696214568532876148797582115053450468682669762453175847141141187551049465405477117053267764461229321343482699186654406285649180337990468021865579484728800301119319278259225100933915655303371306877332090062945366381699619382111528740500228771145703038195892759026919090179923269932540979771033113411526142057204226863922990984939154330228447617817658722526413952416748342321438031362955066015451921815521786526165054422022144308463232887184748586712952913866511205266241669849928481135248764463020731421605119739400832295897122147924273544160413726339538882477276276463771220353567797915261740928434488946152891967667291074308757204355492661009064488505558674485806604852080982003774497309809617395000768327581870443755849805435545742641530699594372809276195928685693463352926915395087029941962409731753563734201555710132849344295883970849884770874630327139432928279462952116965219979652038928933759433877684940237264164580319302602832399933442430777774377921407380917585147685657190631137371252767472110344376274332094121400724253567120052650407410850373523572386244458802111948011339054323207275177447014953659377114912226392203979490172407056694194926249310228217976281045863904895274798792684883150618288991545525225476041804893535865037795204732150440930291569835636249249651496866155370040413694)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [10304702164990592849198520632841732,454574999820996384031806984,4143813095423579657,25962752060549764298589608973473290,273244834714925284021343755,168167626213903181131345639724951934478,2080011867345974132072969990744461946951184,37634727000958949561874,1792746344074731647347022763544,3763488853161210035830299432475,2416735832577565334785567102492,1344948793871870880749050936797056786634272,25962742176372263129399068762052130,85080571794990405781694210867874371111,2278081712620871291992487630376,1393949454384046702454935504988622505776681,20365421138231644363140675460994603,2515784337298990635059591910956,74445774203715787254945616538280203821,3783433726238289540885537297967,23909772878988867474992,5709671416650001251754816520731342320740636210,5709671416650001301324402345093825744422082101,85080896432399606900892277393736373814,374785156793719442013099576,2535592586410672580881959851577,83086648750881012868731422505289913916,3070240004454149668973682398781,303470489178635823590807103,135596509794256877749549948823650833984,3723877189608053051911195858500,309520579431856254428026438,10142413177601617588666006243120714,309520579431796873013663308,270822407868612443466765901,2337456890013122232409830594127,3466348180898894686956422927953,270830820106540948193810003,3109856504005751019983640270424,454574557099165003281634909,2387036148129485328603557598814,229723357652873638582654566,32617194543530491057767,170161711735163211439886749744585643626,3070233959825051595825124316779,1604558906218305766707298178669,305885979526585640750290542,23909790886787887797871,5709671412660369727223117164495756429138105974,295005647150023188899534456,309522350373323924439930490,2535609513438380704522493204091,305892768721132856131065469,2416735833167915194939288622718,305895130138592277502957183,305892768648932309475399296,2505873560773170629250093291137,24015403015424706445376282373133954,2505882025615091153297929541251,307104498445846681106388613,2476167837747515523384649160326,19554233678300153756698561294374535,3070244839271966386558696986248,3819512132757788297,2535592584787124941598610724491,2535592584787088910602568504972,155537363828188413600327572470822213262,2476149696628070683185024571024,302264220284781517201020561,1361286335654841096516582153908175760135827,20609434034498828371698909956675223,25962742176372263129407868882032281,2535573241236087292592080787098,272040631477986096472168095,11419364598742845947864640156965083154977003170,1742394604828461926028754881976698865063589,37488107906035924113064,2248773312146818621128288048869790425093810,91545704115,302267762492004611255801524,2387033729982914386746694342328,35049241881443712377145271124760249,5040545601560716992998840440027482803316922042,615300976753017211059428764651775691265723,3783451845220452324605416937151,275657520292902210743572160,285334093019179959473772225,87699421062161743602735848140947942563259446335173,85080490189924980418096507144166086342,13827159004460654736820486876101890863656539848,213351479155266679680882796648219743950,25962752094399687139728229582411471,3070166259093691409269766526672,1252388661319736990660199938213512211207891,295005647204103770776639188,295010370201167567222085333,74445774203715786664649797383481399001,960849642111876933478133627627552865785847847724455670,2505882017350193135371082405624,10304702164990297935546492332054268,284125314881608709078587133,24014927624686742370886763183380223,257528356446190115056555776,2238410805652417500228116125441,85080896432399606901774991719746803461,3723878398533872664338930374408,37783490022612004640523,2505882025615091047742397355789,3070196483124643542324197758735,25962128094038823589387852846208784,3723878398533818623342425708305,10142403270453787094221273487939346,2515783121436420671368144131859,696981374021653723560518189300762537137941,34978125583382422361878,1238086335248711590374569449239,3179184781248305345582339823385,478752777568851908727478044,307102578200817654910195485,34388009943404070901534,3723878398533602450560311924511,206050948117094091949500404585345521442,33507511276721658901699567054591780,270822407382285270320551717,270830672082147016885278502,252571494337873805696005995373471340327,2535609513438380711118757664553,228514579497248373164873514,228514579497248394639709995,27894846130026611873581,80427462424200768616644316187373901619,2268149173217337386396398393140,308312391481989175639512885,196735561181581219042491285537764317020,276871759855834540557342557,3723878398533818590357076350879,253907698650631610280138872415893886884,4549776740750834836536948293493531763521230758,11240882405261345318020351229743313388028434345,8386082106241005575766353622873513864410601396,33797822254624552359862,276871759909884328860096439,34387757706632512018360,2069142769780992557964132143445694497593277,10142403264407387631154403240318913,25962752021863400093087526690985922,25962752021863400093087526422353859,15416473566350498960768513977292742,10323243193606833109676427832760061685030465207014581934024,3882326258719940343936451811274,37192960029470452225996,78432889818080562102233055728447395791,30698553024673011177425,37488323869908681136082,307104349556640688754137044,3927605124642084821,37635645810052944598998,35421856282648058959831,1792733045892301342618720016346,37340443892473248225243,31436639006588096059358,37783489989615380240351,37340461887071689807840,1604558904890050121407663052769,19960278086147424687326398017050594,442483380261466868974720995,459410703171512495842432996,308303831273890294772242405,454574999820961199659194342,302264220284781502705276903,264782501767774642820323304,20771693307695065503735883561310189,309522350535479910310221806,272040041236183747312162799,309522645521233511772428272,291384329711228145885452275,264782796915679820830971892,454574999820965605759784949,2951402603913293970901254084598,1267801733813949090692437678071,1238086335987392014447333906424,3525793483957514632296224036857,3723877189607999037300553324538,2971128636475674098945734383611,162181069680248262223097648416061003772,3783298311641415384663353432061,3723874771756359772857562863614,3763488853161210071018967537663]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 94973887170632725699898930328431847446832530586498345278302413061448590667047617065940211443974840174948331139302033531577535080637057335114460806683283806359158278667866832963943448135074225937772245170744465067643032873419677924926268603040691748032418953739811772402524770538377552243990196985050447755377786748593079102221210444871390605872184843232919507370733470712217275784073730767841701801277910746773180728647124090546876615271419609598694264966464899024006684748532663398922590087704861720096958086294681379866638510976220387248221937614792197459346473644746115092699968325718507320039604020529543404394376562646101984269440921924191962362665504193001236249295881074909752613808129433035962682085819305026335854092591133552490810517681537852492179681425531684087872770382327035352811551784557263955016720365748790082859918817791032393601860326252315269931709213321725627147510391325132503928353728525340456649777528255154429546069830184655919863987156399911652369663306490193881841272851989688292825427999083318682654141028572251787348488531353528065295152199903128732373117519333586193047342477350955833730728143771806301951849112159000694317618437029882057483197866140367011108939130476105331277064021424903571743024053744961242105759581317019759556023473012434633962006213864249208541716717648057313144441426492600607609799281574632421324488069427018780800838016309488401363016256569594261312660132787373320417716676410327252771079113067563877118066328985340427016659804036500125948806125152968046270718639412265186813564295484914652472183746161807903432372315302782860777748232816196070755387750228180471861013248730066721705018093576773832595113067842133525533679525989751646462591924197480555085343189003650945538777006791575020263440938983952357386646723460181633374302309239050047804003555451030555188992353012427069161102244372288663065861013715209366087255902552354725485587132289834301766723589475194072268793465884827885675423268409779404159918958847514017928691282258808867321651723355468060405283091233373983578010084518613506147297747862578773804154281333413171192075781890124130926441647026448261225394149256670178113762739431066816552233009346160604187089472136022341199158918776844844490261630398900763201885094747032612991228925337617163328903210021240365175153201425974117283277779348643106769983469713603003064136276469516999097136403356007395491417741898772669993618134782647030545652347193231246740148786319729546905942619525545464249939362557847606099887227122713198917192122826280872722887928081917250148671182609213374861336995604883894503756107099547368379185174082221086690429880087850213005350418502268392507695435924620214209528159131635706953183466271034172053810069859919215253597380536818863830352443070641067986100274641473777024197353978564872981200012448945646777929316242932759345138335148995581575881672264505269188891240823257410167636590345579535116538478580735637393164564963752690119749327067180107834666673690561024415855611655387145171563811382212109384830778758896026945451627250914386229089067018350950571219552666814732447026330747649906672487005619936480198833075965138970689734166299276342844360820118879055999132679910851838188177023746653010349144456279354474916366860578185666521439576166437482482746952225435428720240146568752377388394764544309260978417100153186951507882651813450537688691926799177614797541837020358388323660758538932904307956196536504698375366199633461321128740521613834384974441375882649589876509276221753152748946374942922456553466743538110124399986059455411615994760145)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1267792054142494204109090363394,10304672454429650234265696719575043,8600633083084024112648552952436740,10142403270453049909069244167624710,7789386226204146541703005213366279,1312287004208619690570958978635682527713288,10142403264408420234480365308221449,1393956766192807864975043584161074729850890,9087618921352024811390322480584715,162181069650517147179861609111366801421,9817805452357987964935145191151630,10304702164991035931339861804750863,84416120145510086074261989878813661200,84415876746671973370733302711711668241,249923746626636680276808676727407646738,85080409565416877166995646704291878931,84416120135610186781315010644698667028,84416120135610193864954839932163856405,80427868191265308566993721445680715798,85080409565427757499354152972433266711,253907698650631607918955630976775788568,57163132643667681455728475384666265625,77102688553871819059429653044181702686,252580904514281318110729845164036495391,2052663664323876836022251746954880496637984,680645826161777091258467295845198891096097,696981374102783355927101626057038639700002,555392668548685893131951695983097139042339,1023691663359497750948041213714282748483620,46773628239745643809881306854939173011306607482917,128617809089700860333219428829049656055407378110506,1137445807864647083870656279453923267145172274601891883,9244375313765968602896380110397918853172734368122965006380,305892915610443749014706221,691534197289090749127813928426111381805108,268409573888093161784186933,37339633152170874705976,211586961295173613380835385,276871612173769171545462842,3723878398533908723924691359807,226095842306254599969642560,2505877188731220968510434711621,10884048715314325628350915348443376911242893382,2268132247813176961412035647559,2505820363018980637599341615178,220047522994438063445121099,2228535090779325331316591237197,152211778552493072009499121624424519759,2228535088418015971499210840145,1383067065512405376094352912951174004349013,1252388666431538102572930962232040731056214,1393964742534457030535913208827894083491928,249913362567718171992340805548128901209,2535607094701207700931704887387,6277850113386630585683519905906650463059998935193440098405,305886274782577214113618022,15172975706336231232647801678469224,688507950439738530894606409524663760184880647545690219,10385851610443466499399507460266097,76005891344041691077805420658740860813964299081843,2535609513881102575485661976693,696982703249273116671729099142382898845817,499303630770310708948834427,14317737282552639037985865965296409314996197501,2060180080992452322434877003903,2228539926335264039821157898368,696982703574187846202461666431055875577995,691534862065506381993547226121776928299149,281713808976379604833343631,15416364608281867225941056737024144,568767850125938101635598471981375097205812240438925459,155537363610271070067945943285973784725,69429624603336031361067983527409685141138795534495,2228560484568226127152182827168,11419206696423722363095942755017881215807920315,11330085368775503865346315405613373906677438656,718423790777537289436037446810386512863284768003102919,1743228743095197694121862142153,82218566838479671345881258259142988210561352603859,1842262738935684133750389151957,4659343235076331685799346800211446158886702006244729559255,1383031172137144089162821679480865202837725,37488107697126567352543,37488324114002409986276,3109858921414614328486222698725,10705370489942649309917622966495084144501790952,691534197289249177647105884107060301568233,37191987108970669971691,8296868230429859070570098719325586049813256430,418008781993320163227756798341443241611647453013132107057856190710,760349158121545135431000193394756200866243530281654519,10304078168249422613473980783991034,308313128414886849001101563,142243623358550576223581199858173614333,1882533338652209332963678425640128877344407278266654255091576497072063292048808202,50222282473774241574167292958976851361633266490000972064889103,224885587978555571204659473,149553565999368174913347941166700075288,1012801297660162302333749183912605430094106,149555107502112133697378280161702844703,6253318209919110816975468080483291625299341408993129928995,2080014525801965732132583763304575209904420,9902565434223486303343655326378840543877536039,82219369763317445609812387722598224954527704193334,3109858921414632362678088964407,76738991798911685016038167299531282260972196413661281750096192,2582562667589000491332455959465248478129795802913183573917208533855790151250548672894335994454659032362253773883539593624,8478151997040749042693445220695019457553745339727689552141350576344630872115288711657861254355455]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 114484864165289495136651360058228606853276822238695185876380927248934757385176715656575769069704232726498742314979988195787496785109659459330433125311995009615788323862920782820713597585353404377933966654136132207158821270677007390697909884265334519671621123740428149979052687588923464785678622903066225410350539830403399109312248296180046904216802724369240463949587582528848056277524836867409569569237640799255370523925261060706731245632527222676642481656183964423059958136933999813653424916922034113127923447238056556251961659575685613939261833697561414125585439692911422453736848988343437554354435554752121252893066980757693686062543998728116272004209202241598732538847066738922681403795504970795860053033239799752322672618335841908679028640558758811110237263363922601596429043988952496125141659786872130275697732495680108174913026000771447956394690069894907083087882158848735578178440292921837733076296582291379076103149516927896106496218237270195308988684128883504108619766618213914832426318188820519691070297581110839182235835336710057873275320928795059819716027564984648268733466347650984379299042443721681783665675449125364633977937596604397203033531454604062242374990392031977171113087714065816471752188636532956227225891870370843031311005659151061918720471935910732022067216722635503798066321191610508211151998411515254042328299506864148678337160355879956862134720245445510139924880444286975870933033363694722695438313486928247612755791578025361680149435606336467220105140560424213516971767728469778546291186634997727255630318752592211094069519353977250995161357079327484453123289724761900055093956449146229376420801077032024781455541826139381111988548943099723714712367352980047687737910237919009390018324609790500008166317167039475311433220359480411447473719132569918565970493924641682004568506451816350808857369095273880706650355811971534689454998020100590545760040283698000924340849498115080407918730140217616794853607762805316269775945246568047705156261025156255731113416833888640070257930714023790263726352583969933312845701037907213417162823720148811920292625764694158092494222582095000509333146962851985944253085056573564240105947638554980011057746410180215841553824619655768255158900003515960185502839893253924561823099458880760865191425272640097964206930508933974625344566683439335322733342237348284952806237803220600828933827409501797930828680391071004126376631774060028414098248263735289092831522231071345473129244796607167627705598679312562562295870247855161276136790943421620660534286476356962905668724394285716326148360466832699341127033476411304614197838259862900887482381132616943088885557791159587942295297156808782291625988154260186892090790716311660259695442046779117994757957201406645103898046885825776792858237370216111719262991810590639661421622830813828166271837567352793311469031916057893185232156465095815188571976133779499565673845355971597119396003217576380421734346580706048055576554336863438969512323534684173836727188259678762214985862760844215741148719268530812304851271804499209792246609277037882387333651925443943262663790766711293017530965885407551443996792881271299714677215091771197915203910145212386635566671258747592191822900967952659168339713968405556529492711648548305884873632537370)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [28272586359593284426270860300782855738967517691204172924245754476934077147,394966293548915498866041808950019561639077687248860507500448717556,1897354725080505149455516151752768685100557242638529106149369476254887275475639107,419649867103310531400002102542657732717638139066925446987449768785,1225142812747953741812305681068499315596130,1350403946864903911887541279135873610488676,51427535013901813988099791020569215688776244635540649935772543,93547390191408337351448245134845442577749060230023,51428221631771613476261442697267268575695715515847880718818191,284121477454383237738666897,1034938621601650452667035005782489858220668374290641281071061067889142676092065201043077471137,760353545034959394302416986104142214833806255887948708,20771693324627849370744020018666405,461847149182795861154798503,14006555908850129647673886179607260766988344233,7700017946468347169527766464596548095587179601081572563883,114739208615844654582854605683632911671574524107693,1143500081296594145280978704157170670101342311087938481,45609975423468798223117617324135091234722075166489818883765643526638803943,32321794436768246930408,281713808976377404467911658,10142403264408420504685349713517551,15543233657570240058367176137800559730757065947404613231346804249548154975377693613053,114741706005300261668640979545446478274438470769663]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1126098251437500960503771737739505486063550174004831956319847041463081520446463147625117847794056458271487886700267019127679354995278561561257574982350111882111921238476869983775291537741321303628635984763327516865741757795081090968246722632737950665786180388466420600492178022642348442625946045644219293307405733803580846230272044588044153516841140878396467453606696990153378870114781854080877493304865164460685664116098961471967002258613476519999538692943160743240176083711622727458832853070858096583719682404752351513217686069852230314578683190087210384377498179647630331020292025230571026972779649745205311029466698633231934770611701431738892361896415988674806957426192983859270677664912798875491188728604866732172976256137058752359653965194291813756139433729179938902397134290336317894081253885090869806754776099211268278158556626015994329515370743797970973959944724002625155909228161818003296611962103338342275656257659918031504850054704896182469079478909549276929124189496415291790649659454340441583447033098255653284319134490102713040268477149076749128673664525431023917096533074993665440058913583140057732981896100542168805149884452678475553256859159927388737586246140341645036564595918230003076667301626150300700835493276763249547890097827369001300265473989440215105230483928180858927937446394403095212233575155368219958266392588283646792442014128025284867722670869655614196614693688305106408724617505472013655430349499922490226920845396565835603953233788471895899944696542563362358479376026743258463319622887000239838500299728979701607559068951920852345839604308391211753899971996523577780908805837788235532105635505356065086846672559024551794995319433632355748600302918463918454312584465238280074127693552663652476732207398743367816643525743483800417605825153752310813313833935299569680952270148592393481722008734468737888110821584326985904373710107118445848824957111864446169815939900306166012639213432429212042843416596486567526167593536428160573778614523779053786441242444791674611869608660521292879733179695175895432475877322448225651607677649686651281325540327711370217100453874616089284393452747789820195173594802251700490446724863518838644205844642276632273342699154734383521945502999435517632974397104453721802784783204929714603063156313846833384513382365522904540190607818171489634999635674301763427162713185497139970928345397187380161088545001844726205063953815996408707176970708829864503119087421772796798629316731621964765656005383926850055532188104215217779406842872646938855252600161199699399681264158309401099204992893064759659056766272371365831825896815037554369134556148619479063641552186291865178725360555960657578572080710922253022549104426803820821936992157826549907511601287729024630586184834705606672756435805160757121951124389240914473328597882835375537597593077363224862736887827809075781967181844038284240481)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [421298987271159477864684740015686698517704284744962880224858217797,1128483882054815427291976250097356114758292156196822362,10036424359234089610926498144605149612190080357,1236237474771948237645946701200454775748410263541095795,137753666422673856860522377429902136530600011210113,19797899940475415222563374520638850,1225160094415779826884457197068861739441540,295005056854228226041060741,696982698705854903083654755735878830333318,93546141333343664564033575166871383179737726229899,3070244840157428127491186433420,35420847241015636303245,83086161893841705527436692252888702350,4316031303732320324158857435616023886352878099536690027923,150907894869622587603185731867889738111368883314070,13871934742031161713619331778801004199894818206,305893359197109194732150176,1383031172137599661986318966078362141105571,139584736134649415615173383126067796778044565527974,28051932709009094268211223797807049308202033247729897884380583899805556150,3109858921414632362679431142839,13661021169358988458546378363118393053364004152740484044571263677924569047744631840210,3923664548206860621511219514746612298316375035753045794261,6228780303331697749473353543907095777098214466321833565666,1125519228882940501402616968082970545801237996063989224,37340497948865331535337,80427868161520897701195385231209962991,9456506946857326146313468636504943872605199856,41524316847220711495532387676102666866988159052968605898080605285934570996,11240566562739775997636326098316812793083633142,9367738265001730626496301564346573950833477218960571407865,153834466535781928715949777273709214832048186105343]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 12669334657069958884086070225763366131204965206244870499223294784174725682687606163803911182072593122542814629669099612450741897124202840962090295138725339761661937475096747805398913372890850593754952089036970958691349491297433485730980767871820737142621125948736124916112539671690101041686077158432183521607778761385776543763330886459631965858438080580177131716934165971105489855854723817735145367094154571696167477867258456444113529202022621558717720121907167635209603069158043994106216986794961836175964353868156972667557152843832893878060869270217529652473642502710919023587184031720522065631993834771995997610948984298932747389071189704014005455267011928596750460965842986380012673627881368759815739729356956262807947356874764306899511027283381603612265704414608465688253750154132621797139069751076784149663033489972190332807840905904552335747423179532391544655173093084671938627908122569451543415203934037649596421507217110320740418712936221682569408812520677109487182567168065494762487590544655634730152616339224781883390086031053518290139391040553413021752469302776157011790756291855616248342376011917552723261821099628388355158490972465174320855618921337777924288447476353795519553200851714170565201008683316113024450642228465600294630695023006758106678871282318705801967338702220963389073753916565747690827055601098978563940047637305627433637494117681853677268935416686714555417535179328405668147840855340458882708421899403482923303357923309873851665365465370318638256527457902146514425138744995705249589946676401017712630908665606989193455285059886616922326363502687997702511069892553995743375163665660988738491595901410522760906016699711453819668616537760706728585147256935503283718202055150976951598173860305154567804155526369745303934155343433267900085191617041703543966012439577307382404192250547946579506854777216051317409073567044779113706393884871896680410474868324908826850554115439563425954661201245022727079275382258837472309563715894885532573358034873169948895952410510284666576382422744539183227107837609646433086168897373168065950950289952198674173932041711078253566255843842296988795927142817461549897949095312114575246335519944646152562099767748472431462624338229044132801145493194227974079854636782990137078228875840153701835472412620866158185208618397120862005063757391241547782329726502842589911450185055179732203260775794936421935407009275148474679814078222431770368710914077174560936549805407249971102595249822992611251092994835458784308519528529075942198667543655062625272800095418819238739548547907139605058077826283770537897067959603056190787308490520824768152611062953844615912130529098531752590764919270131384887115807844625784044340412333191989195945050412240170943553889320462459667185562826224111697942721203705465096256058203287224171934961353780851143268813236183250539704557001704440531172129981565108997065295336)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3451281303725338418721889010363697708433404405098228177625301864160904,1043085770496153995214059737674842049686851793830650881394670702621802486540871204151539539614,139579116047406249979484643546706714410000672136863,93547390278526606107273646892031527985241654173457,10259567954076958505603397218032326321330069267,3451281303725338418721888921144383360698706792709113105875130966089523,10750249681329853078750678251404813426775433021,48414844999862775698301851514910029381771642082230891516403545,82219369643528746965374291883344828675942402367342,1897361963521969293870738359523844438462902447367403936751137397936233801939951494,9244731529582644091174249915299982471812005846224264241035,478962957901670937805709749820467560016838953662619532,26505564032122892337483464214824171915905890450312759128148565389611310993,35356928440175168095509360116460720033882840229156278930546578,8010855928152845714602513955424187130780045852781142348736154090471344647249593321210076579372954,8544958632899140009045558806906970616857579861623958359044431883331885128609993771075169724276649,38483072510541380382559557954854732649972032875140138791495096979528641031036141985580671555686328209944710225919]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 39449015503207869807037069931497151722466376000347260918827658128211384735834848008334929934840646644872087801955336952344483837734275943137923743791156781644509279782566459503208418720114015459768872183272412011967277585594047033143077700313976295845143657311586887070935960543431676987023754330788700891439577943858137027638873284441196604519066427226666101602664098273398049267076232859400746615291630096623175597894536995477053971762241056167126313732535464446626707167187428251781577930612980029062527236343517868981033562535595650639103556872767082739672174621898980553721974742744439591449606123357098573490723408373741576107258308160100784423921701871455205863637825560622323330776109994528427354275417625293472658595139934429760158038509946619664234989613219603850087198130019110213876454875486248248202516358238095422539256678250543297116913500628721211719449646266061540520248783107564886204986751514408345260793249626696062694086786382851527929387756757960098163124282308657522589883633529982894960934565568503489659054678487009520079334914970775326283962011271594595854019781554848210534685191011383656953468290404364099447197028383086219138735444834681025143127678839351840821756032639817379473349256767453401799783299297706617090550301421644512541003524444143574935926498770687864340604687095352040897992342822092812906464284918845734789867035983414347610604663518628435297540718221841316552747718088957545791436181252668015120858385655229584510643123969625754992459225817413209389643680391112200181337112068449675861284828195492368611740591110498350544604430228312681835263417283234371826560082716791615329523924590549418685646595943569161365925096678218436670397300049483891593439799024150030235291057501745640708909868721992903204096170310737083870916630888380345537699005539917458959863560250577792914739407937966773536375664286874127763858683602636202701307599739195211002689321728808433597861633981436167398262488629218323245244082111920661194679856948926596765336331699645094284083300440966509109497391403430267878204804391907686571172906541172397954082681686766652715628564773831711776106117269632058360432422073470555051980373904005538132478990534408622216830013261129254673141363424282315914246847884480521009101521941523105047092268161094903088188748345124811228516876694954506323258926733527932793658282947450505990134141357846829132455636110463706891589483005594657896139782855042404936535496176680577672255220171814552913536098507960600703383005940094469354925673853431348197533762119713951302715231913744681708764047903698697186300669997892019684322239423607886003734088028130899634026933624881850808582217887511386257765631330772880511204949527524031591240159891942456986926703293287513945170889844056569782010156729043670663667705168868123412366241228665459444397)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [272038565226472660842094633,249914336579042632531460572692985716820,1897361962085961148792686980552488105407787468469516515389299607034236685274325248,3222075678708642552776560762716995213522846308330040978934280139710734,15543189193410071140717398823721884626786490264753159024997501485367386220065303830810,3451281303726049526584769869146162060239924318897830618581989912748337,10304702164991035156725125017772347,3451281303726049526584769869146162060239924318897830564538794384302444,1225149457914317579458801043042620798804333,573444107485957391904617538328072997301868657819335595823913799350750946015972826517886118525264926089630,315254232030186659791563724109872083329516530996447457298702712819430244527155475661740797475808460195884590544200098,70000501422468747451373461878545846026935569357862774738851680856608334631972427277733857304926495231]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 10981689378984236511293424801350863090111423460298632679960705443367380307676792909651934346715045706939039809138130502319350075367977217148796661367027165266849718535590188029859215926944795818399513538364996309419791958912605219493654634919892075774441693938830438272760676620603559585882743625734862520970944287218675208411623830131154622505253433882864920997504603154068755042099274153044894627914499246357338156469457802003937366610354672532828336027230343387483275150295346196117026176975957314747813780745742270292882152592233933255116375242886570030153809924343308199948617208055663719247794754485800452697056536879095207745388816656679733194275267710427008129716810984961395872679955882684949266331197312622852912450263045100072452481519416584809070845500177966249483584254647372591508530809058799357119216410230737904540397378375471978219308654415490552498554236052772323657981440978930107394156416902711480491239679432823773234244372911042448907010398444090409016687278228224275766473136332759699430201070714009924403573464526448859410820185501696922359683279595595208031129188996784930504477902210454076692444662430899135832155237353129078262483597229088936444456922319294727349781244871969188525094438182802978492096193520054721184746859971334005212826134178850782861738147240999636459695790681485807132026012878682558798287513075712170755619670645491881220151233159235650275326176132104044983166490460661834849886410411684580105807708674797059960139530541203204545982756757979215994425745049884272736506634411311755522964874279428918135693660245989578439346866054746829108498610561196094121441757561685730599679008052225151831372990619474961094149817134097809047230999610069890577853684893439988830781768894438115520073037020538119878748292403698779847176539020471670069129958808154864802941559653251855155309660968043908679788725565462682487935299618103445539988571391719633424149596282841769880560564121371622236607685056594257709890795089895343341631407584132653608919744284651555485083761563592672797790027641790638652417398787583623192324052151623535814913192833117822183187370428666458343160221483936013051488236201577722979995692103311294558994958001750136901403674228881888045789302551087293749262158138667842619328849821552643720051650710772333284378471404574934500927730070616714721982441187525920626716489641989213572009735543091276389785357878519930258413191998018985747856527696439958693918740759423431046493798704854871206028412520117907746845284095070236259361688593281709443812848898791257507847985789890786594224869733796538455598638645979578299415611399599477637950763779400431199831671847287449197851661804415185231618996761447886932603057256117607268980736366563465103462567933834590340128125365323445916755197905827914062082545261424547193688237463413852776)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [51428099032123959343461527244353333616918547198151336965972942,10385851542738602978499239236576233,430393531643407235837731819,19797890041790804217986280237179886,224885882910287967639086064,35420883443539787686901,156867889997223168094144632985731605495,3070233967941727076852239115256,374785747035486605189784570,461828554846755158048351228,1328615239042711351136616988286623524201471]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 36663425342351386615631985772804384776550469669612805021414354011993020809123926818705571021040392177918113356026394760245422076485584047757931317943180111360361541651778214761834090552659359159849671952283536174471636363381248890598899354511428544136680617718060931238621071391425894503438329955527308570590071341744003537929650267248196012742418561060863746334248987530731891045469200224316323916140519485403134111926121767413548967894945023024236119884994533429883161740653899968899980762732682919787677569733306819245216382197874498950296579804921419567488401986155226678138779084371790623142618117973592494975349622465819488141343871279239647109344441054381412799143578759177862078521918206899485465165326379074543669106736793047323784512636695188799085010340613310528722087465411721287823591301096886823698237015412355088319437200033652564878854067748073234957655743192479210624405697648172749526268774208359753497145862455187502797531435043650625734853726230248781593423316944907136435447572395755772888230027073957132451955987458839814218040857477293540628243486959064039506939115606188551534961531205150039217516887577648370897895588360265415247049325856638238767234299889131156774262029043700705400873415440759168374039224597456685703789867300677862807167378416557618360872056436530494324015521326773713431207949666409702902830741272384726386821769978529291568062957414731081312138673321758575497730428726801768571216762533374604948615419176162934374340915341642904007909363980822970614614329245498121849667034948226860275412137341423715840165802828188705686361373814590364298858836646012554917553924150122708173957247239872904626298500262829903480887005338658349138747829654702056345239305161045225285480568443836136208707636097320474697779816726413643103804596546783047925959138340656973133870393501343643977984792931368284431591531929780660647658300717685811688601437185113112346761166928046863292842728185386361368125509198654727269681600245188424129944970735099788549736609816561867642109154336441102424792964462305396372884433805731276294530218944947230068296836964591094675957366267045142037582150075659482338732656283136282511419917767173872619208163293762276921438047859949326046451900662937729929394064138521227637093570540066023059030196387274400913461597653591576825952076908081113007321531871635922170116886325453422012886922052776101100682436218975759369067322880393051271131614152618561376227672657280343621148729852356799172252763278496756612493534046817638002364008342277846963394647331401105641902661543241202869385359476455345322766759567843387352442888223609796064469392890157650797369678356559061107240386539118020795965891572748541566406750451326772751786629977066322039441594366401527038636831554816141282764848849813785753235046133684866887950891801149862844976954108679120894434176758301894640532)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2525695107773648283055474549760,3783299521305050719057461847042,37340209683300512244740,37783489987422799668231,3763488852275622205095306241035,309518217708024505115255821,379621450331966117467989006,295005647258153567937766415,160191284663678515975019082395018634257,2387033729982698209564119114771,2505877187107096842091067483157,275666374730057602871632918,37487819466750415643684,25680461966938727556134,81853548034146537164906132677528591316206136337450,2515714207646557479394593350700,696978715321966171322933243960776800904237,22433835009961551176751,23319422911065019687985,35420883269812655268915,290175846847588086878774324,290175847388020042164216886,307094019776269566512964664,1230603282409353191006350967718170017539129,2941500285440398139889424540730,116070898748993955215156284,150905753736704127701821282953430936052896224912451,291385954105731089848116294,2416686261453242200228716782663,2971186667866800910915966477386,2535609513438380717723344643147,85080734143406172115689785660422923342,25962752060549764262578407898850383,305885831898583260891948113,483584496656866072398341206,74445774203719413442108641271005520983,276871759909884336914474072,25962752021863695240961919449343065,2416716485631804297076852040794,2030447760270347919835995939934,85080409535702689889409533987412517983,11419359170842271994150201006772151561535497312,1693330138695022187753662765638481763607659,3842681952546502449131768652908,309522645521213707139392621,3723878398533368230394339828846,309522350535468914121024624,3763492480380958365525756191857,4278471909355921905637562000499,309522350535444721643168884,309522350535468915193947253,1257898213499792219662293148791,84415795191143498737903122121601787000,7133802972878185593,2505894110002770297798628615291,85075865770817532749033080858889462909,2347411190672011249870581933182,305892768649057669907096703,85080896392761338715454327031082394753,224886916450593578097124483,25962752060549764298607201159259268,760344775311653084103273238028807423292881545007735941,168167626213910435128985185269029414022,14686178061553964918808936002233480,4090275999424091667344141689995,253902021709162212166837388,3070244840157428127488770417805,1350402613336522240233946066489203585819791,1377607923699807780424134752058422789547154,83315585216033277548993429352652483041401502704787,340930363327552033328440468,516719769405069993941230612841532339605111584609154451391260632217,383170292933779820497694561782765244086701916571968685,275668145617477685215929518,33059844266730003113135,29856974723799454220641849069544627,3723878398533872686337485448373,2535609513881102575481635447990,3070237586159788581946303751351,3476289180570295207458482758840,309522645737417289002296505,7601540085918316944759636296580810372331460348137475089596,3109815400085126236027799545021,45749042318667342390463,24015403058946036131662312263230656,3783299521305122741461758977218,85080896402679366139698865363563619523,4090308651047897078217332991172,605577015524956008267683127116318517067275131454998381512012014791,295010370147117773816505545,473917517606792294112371914,2535592586705838537842411218123,19797969284462789789188843414660300,191033303629931729860306126,2218579583702166693220635780303,3723878398533530359980925166806,3525783811222792113366019253466,1109328481019049873395005072603,309522645683396082897757404,30505942506474107692912768907486429,28042221911050895467743,85080409565427757056632295203404031200,1257893376614985299336512185575,159522126811782509021706549908273505514,284124281611710407660217580,78429725772089539681106878219762541849,849412585440368900802466848523251121005850,849412584791272351811988817320238276289819,75730780806786180920514704866599682069438712954846198943130908,3892272080959114297225393612061,3852657999701982128428621636894,3971500243473378634818937562399,466979008735815257174868741141714768556845887729640736,4040824896299801541337764734241,3921982652528405034947448808738,3971500254099820245943413777699,4011114335356952414740185752868,3852658010328423739553097852197,3892272091585555908349869827366,4050728405987642972412481512743,3931886162216246466022165587240,849415244220879029128342661379044401095977,849401950967306072486038748647070502102314,103688871290144790111308341024348054827,1053647688574159076738704820037863515525975418016572716,849415245194553544443146553105021904561453,3921982655036946051787224130862,6958387894610103106052276052816319484069553455,6958513139126598181903083223097701277492258096,84568940041229698714745992145891324708477419559148432019465521,31338430794092949264702005506952391515376857572238299024794952,2387033736918908172859996251465,268409573870058940658459979,388084079742191779422971212,164844069010805937528557847453176014157,1350402615040284268275646059953129719440720,1350402613336522240233946066489203585361235,295009779797226828402894166,51428221700625878703436039380585235529305644735060684615591414,6958524029490594052434101684971610074817701368,56377825827973983315449,3723877189607782855722345997818,290168910709783553533027836,5709682299703242670097402973287401824896296446,295005647258153567938291199]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 888781261382181549505888560785249348184898585965885734095493867516409905835235052002516963997971580166186549297419863270867096497043975888408452548301775585223146768713752246962098544112689610027886148807425313584615910921715591943110456133100805748284178572509725266175936875951847116024614039977358839237706246391196863989622657568013721148043134640663149722944892667985065459756307330450331492478539929797237150572515134481887356593923998267671848053189677027671084943877395452480067470959242530033004566797957188509588849796744071028219754398538737513443253897183416647576205499331992323003907791466271271943356286870849379889009664619553563963329495651201548547128333693149287165698584642102653276398400335276503359859867884630890272103545408424679320090319739578359764850642912558970503575032952703138291305705664853373603028297719361221652703062638505803331303453802215874085205562959129138143695931858486631298205279046275583633613365028540657273705082967271098043876766967848153097650246521008491698202203964807169505963334700258774780559558712842056087010331370931608438671632845083180163044257899241790555224247029864569042492837698750594227436512071590050233279249284876707081345043467453020775473959814231587405647222870811763736336373016635091867085806688302940301828263613466373937222739172264285114141950417246127266136601620175995931688805448260127928745493676714040098506738722725467251393609305791652996944711962399733990779091634905092903773840256204064448968017247322189365290036985383787087526043457723407564856896519598635297842297008097686317383523286399883173870284718179295408454996951447878851077583437239944000233963541141676161248079589339665506381234840073955244595903625065783144770390072971394930090936818312668897524574851748094968810485337178100049109352213732190125171523493454274302450697199269994944954871923207487815943802737954795606753135381474665128485870900299773221735719590478637127335976962645362616466922609107317819900690016088936840394447224241782246588847673603750400850665270459445052393171389740937130290094022495632656232821267008023882022670196196547977711030348839933446848050272370626821503411024113127200329848238500167803707504951585176491272793371808256231689222756111528516754816165160064586953465760895495059749128879601613157366401762218678888537747787436746430116211835218430736271342818071834574821987854853109061915605775439438794158333338078723047422426119997120036778312963612333759236794056455718019376692181204798178186443183355857008381629686303290075061313945146611884142591514463893403323539329387465313697367552910195545634433599428979331213850401091835108099391843033491603037856195497999931289095451149796221542668130930485002908744203425172422021340079078887195152843655179493990463374403772680307570543076434467146811382263507066435567673960987946131915042432954546371753763273693930566811175009735968286671160399860333594139017840724840962505933362876012536511567786533422614079101686480728882103360048097787419979818386177351896723949119258798775242448552947078408783465755883773509364742623493540668238593275572626869078009058810785487160379080165344823363940576714218683743433453366574706951402717172164735815565779147190967415108982852945713346175975958717257343303116691522987266917458034740112422758988350363017400803507068673289088032566208985128582694486708466208435963263178822132058025696880713400438083571994)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1198462580961709028253224445441,10385792183279755500077183667578370,25151386313074542980998493984040451,2208736510122649265711853348357,227304768017763045266859532,1388477019642038119039463061381837851862541,3109849250008075445639590815246,30505942512520507732433790361708047,57004228849584287372452027668345548981063087433235,3179183572322215534766731339325,3825492040294549470788819031610399354904383538112588097089,4232968350966505092727785172468640514655786097271330599617005074753090,2416686261453242209030447605315,270822407724497255390914117,191033302783254999914653254,2416724952245188803124070229575,25962682755250377395123677681919560,2535607091896906265157354628684,302264220284781517737895501,3070215825937757376390993782351,26861594019615182005841,274490611761449387114373338842778412629,421298987271159474941636831185742509059121380847237047819526743638,309522350427382523064329816,26861305789239030294105,766340221473960261098087420770304153036181906249360986,85080734143412214383964900943617304156,1285058431381535281484831390976496324453981,309522645611279106643568222,276870284008211258962716257,302264663042668083249227362,257528946742000473761556067,10142403264402074446423825830946407,6958513147100018797669975799020999585036445382,29856974723800339718382989396682448,1792741509553738363145053382359,144901268014102835470890397018098181848,11374398296402021657743469043825362634095339227,2297839180797813474023931684572,374784271350003903954626269,85080733578840224238141605506566137569,4960886911180758387780826252750279321341454078734091549087745460872933,229721881895335532666103527,3763492480381408787072150284008,257527913670236370182448873,3931886165906009633920026552043,682516887087279823831006481825317631370414530187110129,24096770406034376672897843399370485,17282643431280419404746526927562492,3525793483219698919139366250243,2060145021258005562479679284996,10385851600766894692003453246678793,188614861280560953529607952,307089591692989752648967953,30506011848044368562140501685610307,10304672454430092307594128318244733,6277844125614912915807843908810278573445270903556357891967,30992789678531565876379096182630274,4107749086650345350,1634276720863646549063301474183,210375525024782773476140936,307094609675629017053276042,8073822667487073805515604519171244398524376974,10304702164983951516895837552584591,249913362488490010363574226686024394640,3783299521305122723869572933522,210376115320593132181923739,1312278359033765847422600298639397885880228,421298987540878691960954951088579722488056742064527572314167846827,10437935793404823669523213220000890004599351216,31338430794094410944875973737767286659651998662396132132267953,466979008825040026677786605558324281185314102087395261,341070504147312094101546720430298602432516968286346354741785925626834338064334,80426732188102589219900705862163670992,2387033736033464457321937741777,10526986316399397589405208557067323868124686294,16530282385046878005212,256315297474860923352917981,1715106215930280768305070483389440180627431,138859426403806446360785379593646057944312815069161,10103348121348016414074170301952881628893535914026149357546,2248670961509706490331322045985120718825456,1125519959678420549609092000493950363319481901222995963,1383023194659818597600288431481179838752765,12683955003166002114963209469867195359799165966874378409904742982277034226334924356231146152798207]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 39513427829135149305945867169188622370803178950584375462409288242121804458909404259376051732825875094036037595285017971031958433889436242419131071066335698679369373674887433996612601853331578947682950710607477214372739494292582146333830913067600815498310488210954451494365203050985976053700536632328075316004325375526805275359025527608300682455394378456584927682477972479566308312545480871010817273917360110057104585152782625007462937276443871470410656220621382111175547317169465574260302082158520648408278369737410983630803231810638419597298751314040910771797428407147828579487003895163636860946055636623968181145633367010004620094922434956780129525398532637779740967756647945215893443604379361567890155866545312722230561325050291255999010670525117959789932710822323691569525428416182666848175369439376004300753945511126494402321291705495421663100486634427575831747087584504310126617512597449850621582661446527634384002714829142876855202718705164322486308231407810447933154835516462385508403847665836599198642965237398052408573090513896415150372432399244189768937628116328128996555178190952135783196506960626936594857363100301516057861655417533993688877302203659540302510889374162968426943104495915819221268960626410011333405385359022568202705322856183106365188987674128590023389399315859830214681161127662703601005891614227095393829303589060620906534751246842794913736534891954272579575376357412106157224340265744928447257710877251071044748049890804607961077146297767639254296389547500261768884026914734408744290622636350443558791959126776131419515983799900639204712871897525968813796584855609143313159092926984204588035107092163608121367238318476578258915759324267734502536771680492402084274766945019790523328913180227951431640861391254502291435377817068269912308627040681064177082942881533354683403412515891865804406845830347269812431072320704005221212213403707747927266138665997268379370246319091576706574166672456832262936811771838460884767237865321617844321366188118226856988092208069742550956081175413712805201994976366088598574232855680544792512901792587535024100308745014640212268866068263965752943195621689519238630233783147190588071097146797338864609804187527144870551764195635466708220030977453173632939212088700833230959331106517177832632418245374317556290106576656882209496215748148715564232459633203844153224492197422180575817199611371282766397899837873315644603261841159045411471173225561420927891815913503525968764416434519467234920848106275315511372343170942626675337928617803182395250592854109983057208528859140905984957163008047866867999031451995679643832532376636142694990485625892754199556428986234315964380536018525969764027695158252463312598848150144180482244213123580976200627500210090313765891266228671264608716442004616307291403523661593736750873419850071788018069852031698850365518293826764172651884187836401899089352851278920981576568716419634946889676875075470786021689889137941363372560017516827351657797744948039846180334377396960233043982551741118799415789029674221961989821292192727484166999605752896883672408105037539326674999229984152535116236439385167272027529842487969159174679597190758209574369715582031770145348745049911577788301602012275403617740020059252253850954502785161351808464891039862)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [13871760494860150426920839419245234446411769897,309522645521220304209160299,31436512846421143693422,66505283028040727906905340736509712514422160632035,2515714210007740720829415958783,696982703249500886758034990827336755194112,6277844124151448758453626325246331752838938204206609082849,766340221473791481044094635292426319230895749216479714,766340221473987483687441095847381223004776447706278371,766340221473922149472992275662396255080149548209678820,766340221473954816580216685754888739042462997957978597,6277859094313879632088385048517236340833110082126047226342,305895277099881549112682983,27747164064665387051496,34831578539479455082985,151133585719689195734477290,272037974534283957713119723,308307963849053923833489900,247857392611126455057885677,153551437575069246501988846,374784861591768865961191919,291385805793076000358279664,160191284693422927431077164956466948593,2931588309728621241824291498483,1257893373811242338514801830388,162184477422205975480544065952685107701,3070237586602492414321707231734,3723869934872273547237672102391,3070237587045214272090736470520,1238086335986581353322952043001,3723877190198438989235613903354,10385802025136883935279261779667451,10304672454427731124352693495114236,9817855003816565987181850761931261,10304702164991035048625535794326014,83086567571750387526993280501240080895]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 83735275695213208145451365014608553086379197949777309745422254570449546540159974879625893864706938946543032791927933980254683578364058019455936518823941446451645918024101146771946387315907366022329523872359945991356684946821626018187671250060833371640671780461484615964586827834275001154937007422863554559276005131353909174856763103316602154097796114470547438500312821840084559372383297595205181365517281889986305776714528922632356836492039923714747024839947431275243235168456251008713474844293773392019105762942621557247619430545310566987239214754589491470973901547269163528970786994971007007948951140379692219377882004044334918293798384920192858944564964242052372287724723345848559119367041110827709717347165951486701653070172926905304808803815338837269880807236875578244319859104021172907027679199056004857948879822083761126007238994479804792743402017734164009453611765710248567714483822086206715413788657182608027034606951991046054704393823031494092290223642923555199162486522928510183169110584866587738778158043470472681006288371432996726677719309025530146009138722355382351893631926818391718911269892434804560420329696636734484372888596930085293783659939956015398797904566576955561863528487534734994964138919570902521581633355494847004819282705871363484865367799004956820287886752812108283273206267424368020935325718181214044997720895335653432871336289023389729408423161521998280552381376713781597858430742141088972074148855213547798076771055624945342621781020263214285460431192760137937018984347402663386526466910341299955729188704114640396762015013444155013408646088105146448650670734387982931799666832433630558277803315979853635529826760631162636177728298203603226261586970807051419426615958432347486262001816816723803805512790052318323778597019766500167457322714918901312022548811959962704837582338602465773021632937535720013521732059181440617850685219960820563363750233305992941620203201771919416120861179209517076492903274222514437615277339630652760272754476975323807976050237228748283269110841409137560247304019344981645673945704242395022466071833390123556531359732023474646232286540386990252962598654593710369288969475050745499682002879957681830489573382369282935498740561617181200705717624779670603157175522219702964778839028213338822847096562230760904673903090304720627681896749927780722390830522732915052092778168199228293031143082616623884328816388375087906135357366522332662918860275685512590281022032281958010354757973671937574643952161514019945739393190597584347977793143514770258879470474363166879834083734456694593980237669667261057778299724588469956583546724773841461912492203971490147760680997514723380900053428060175150492531928600216966826709797374787123224809896172047647108104232523909300512902816053603093391576552885928086685935317348177343640697983251633847195754879259102958232376235319582608071638345548838670397910838419717566794761279367978393767983144311434765928094793268237612613660)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [10142403264405468647333385704090112,849396633568376725564307410851741938362881,10142413171556249846133802480871938,32209664899880449968965264942967303,9573941134288273868821874663762440,8276074915343749669611879468182025,849427874401857763387448199624133571717642,1388476354541212878492315104092577715857931,10385831735697826784416854743263756,9817716331555491848114816317958669,85080734083956028926590880087207619087,84416120105873029470470410794578520592,85080895838114635157125884663571360273,85080896392761338567880387636350822930,10170359523441481011677625200416631336666671635,927922373769325798920854030200395931908882486769429012,33797804233626825140758,421299992171473321542457109816049761590454083698570203949265988120,11240882385322113926363819748690379780670663194,4090226434055945436083524839964,1219712913545100159365578365446357834017312,57004228904036777401745899767350410833930228017698,92815345858684146030341479871382571650447173495333,309522645611285702908029478,295005499630151183516183080,37488107697127642933803,290169057346855454622657071,309522645521207110069627532,168831428380554894778233581111838911146,155536227834934048204796763342107454128,2268149173217337386396398955185,5567485711191672330030443218257146502422290194082317959706207318846138,1023686345798863789622151651039031749126847,290165219415158657712532160,1257825871763028268083420936312711474457286,303466651949645713753877191,3525783811222792113367361432264,82961315465910088550997001943995430036201525187610367925037772,76734430544409790058003468433990717315016251138179983305026308,26861197702846362200861,2047287607698993388079977440638156289026848,29856974733472189105285962174606162,2525669720921750189604904676234,286550102550648480237824907,2476177510334555939558418131852,2060145019782139935793348881293,6277844108074484727459887693980126956960657522594375674766,20447046011898444968406301624445843,157532098346906628035911611146004474775,11330085402674631306506472129119391409184320413,1393966070707579345547084126364409061583785,286548627387671304760994730,309518217924041152817834925,6277844108074663138871311857528100164340553207653279345582,155536227834967902260212982032114789296,3451291181373830729638696925568184055131084095158455509457497381284858,696982703330828668123036808334367241251836,742391689778461578733492632851036873088584152169327615]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1999308867450529652299420884345050423580252796941985522721510798634579669011078917162824751302169474721035370203157649498791956077439089028309287140535517958386447086135671209782608697274710662713456488849055235825999442923231784406462446993575675000619730184491921003002263191051644200207319762616340407272078831482303284859402702634054329818285734499106563089748063267096425096915393793408943197975800412904119392824919053823348044533510905678858576134829519999166498805802581678227175698586133236044433962971250763686043585217215364071691842849320762977854413453625444258597672430613537664287716582321696301809213429296866382326399621864567494343686506332103358844591655643394482839860762181408497143501924865399753313744451047316827808531420560427845066224425044815977398509796075194395132159904664811995705154545056739141098930221595607692695452331778317542279379739189606793184959832037265090553726600862349215306249867432426395880856503171788142940851616166830240352130797404313600299729182743230425695038259496729773889683467080365213138263623688875193721247034309256385815314915973661332478772020829942459593823965815512031900761942855691543494227140196061598080901501180904417326836089910468987025824379521085527631229448041433748559754723190965767821445127668078406095108032186620966996691362608724688527226836881518725077570609257325689754185527753365720530087382565392605866892561041864786121606840008469095255653050962570181459587894401852787305253676708108050255725595789707680393532655460104834795039154935021550194104502496762011190974715336711755639203864947893742183949081170791049067107823976026592281804517849885090681509700292772061974047820008053035782193448591545876734747162631309597662013402970141297658907068582308127784795607576885326062612173040478151858277149111567121469320604065962898257952080444848960680833865627949466905907722375116272666745548075846453404249646971698342036054653305886586134504923896247730362384200970518208761090941877897844305686545238097806789764765473731484846222918009965153997870297800841097137745743730102574836950342927269935021466927974779878098828198360126323553281389042824857543348130120222276536091734617543637413126441110953176440324222411828390681209952400154939208039955196149586649988584019437957347321831789897095291385260495174686614960015047101620718356140957198938645692711301086022926615309315436693040174985951147921009831970688010920119200478465964198888455976938077337486887495914631177897423921234720730504226531187307320199283858596620020583366372543263900330712930027965720737001816845832797778617453081853995640302944643571769986454614995490201056901621925746860158694843080668882948952954330711844709797981289432266729191657107236457880829425651557547598762950753544792185700509907581907106669657929866748477949485374292087842974974086665793557602233006405997990762162537641507581886794615412515323359766338124955730143537186561659753728595967594238111745428535016765758863195081946462369606611168445094828883358894821656188736546351732652032165082947012871173081631681276491343872672)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [16876708002055585573992883529362590,309522350535431527503637751,309522350427358332196891897,295011108070930515604155642,3179184782133839194698481937659,3109852884902137712962876288252,25962128096456822802554303682227453,291384920349360462299770110,85080895838114635157125884663303548240,31338430794092949175520789490248019203425171728742203116432757,93547167004264663569031472414435775771629889400208,3723878398533872721526152506770,286547594045645034651266451,276871759909884330202279316,220045751566575029627956629,24339485793635942417332289520446875,220047521877527757765619100,270826244305052601908145570,2228543553112470649139099872676,2416730996874286876269943762341,305894243776030252389772711,20527650699663326245305792701803944,29856974723800339592255804840258985,46773717399171626304107717749603101361889751477682,3783299521305122776650426035636,33507798548936882687172607150042555,308310177638429583765122495,169495393806867154705285850161490996679,85080409535713575534448358878604602825,1154341478521897761958903074373527151717834,170161873905285388086339958203212508622,20690187310116941333459449576041935,19554233678300153738670968645365201,20690494353107233696643382552440274,36561739642527000414875327246743015048835580230291656654335444,46773717306586240691852218624334817233959721512406,27451890065298370506199,309522350535479910310227416,302263925118853128750181849,290175256083420963406753243,170161711675732421837286639006563315166,20690563612460502578270565059931615,1393966072005653558972012535626816637775341,85080409535702692103018822832827575792,25475964284228668315058909844975089,37339579102378276302323,628645820816498926459479030371256463540010294772997507065041399294,628608455019804999059484015179508831176780943975741555808165146111]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 97104649769252200543567696697537383488487051314672254946562887729136852746555608839716270436324049347603635000015806714017752773700042842819571316001670981391199923610339828236648276195175739796480975808294598681740588787476623410320157483753241510456949214495426133797172476186928644176998198842176051610448477581252816331277628401655706066488804483784393649913716576208972941050785024917754616173829154230186671837289413179123900497064684812174547802339079725943349822713002389601075244760789890686308873996607878573651055263127899192878034690165687221736060380570329510601446779922658287567360995183366485204931302149542876668191538671636813160110992557007925162784221733300510937014808788455090403306598769172261605962089392656104785251597390307945126110111929002548424542550444157076329581418343662303567599623171071444798087957170651830662053711604669071097375429107756513271628000809696417396979597785076661805339607326097723399275150900229735420013971406997788380442412180488717879971035946037353099888886342157964107877254796876725861110921854370392518483140548950930315048884145620430375312192967850537708577774505025277296992657849275688266003467841027936792303782575314027010013563521032772745375294410674359804693257930704980028267081597603893842022262415146365639074460096973484259619742646958956443411559118737952003649389405550786487020438844687502418486576132852543642457242853623226443691132799624810334842697997459325207851419167956206651732330287682642878626379167505157322393922322798521702032859020347040319408960288295224930713573171427183852727487334109412589553511723110172460186769600403829930755781417266086610116560094006415340640832349188846944017990005240599332064754873653470659955890495348893260750525206372798304919759322478293920508033921379317678569322140287472164122826899875086543471037718201411301538953875254073526092099439262695533124636070368570246106244061885155462770031020590237330850906107000945087389102735299998396160736257382284676158614403985553614829266291449463279875527812577351060268041293178294113010891926668157478741574235277512453148726193177806881411589943975112537138978019066079237396002325869635735780215609999840495686686453715402171732865725158949505512443956268586326442230668205580935314629854355695144247614719691745033947336919610468403160619615883197646559113421100540966553403020545753335148009630472910072566602040733753876348549186376390043748839415381396677981657688123310319973528452078854660643108425969371629180744411568712251468857127246994094473750948212749704458698689871752338983888152471456599421175139419616983350585149066394695096613357019467239943729870125661518481202367036987414874553728173868224604864145667215676660413756744072932417191513815635147220538978153437156608081994164926346519328699911512480351601417581313705161123023721795076759069403307780930092269323943199083698836719407705180545310282547013919878588426215618882042681586718239015729711312565865460192761233839260253008312568032369618508)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [45609193476405319260456035088204386662788394784801104170763538912263286283,224883225155999472362073612,2386991415808124235677608488464,305893801810869588326657553,14006555826428095419675884380261923514299493906,1638841090027471652714579095282313921342998,618741051983561578488737469633438086093327823807750568452659818008,75529913572212106749075344370489631657590973939841945779252762,10127113704334950619196780080748165732237146098005663559197,3723878398533872699523302993438,42187652762831105369550588616100440491771345455290925169309658225100729895,2476171464524974373866021662249,302259497341767516307959341,275668147256834132020080174,270830672082138219718520367,30586903716127367748288533996121648,80427868042647220530197195795442478641,51428197111834920961533852502897060895291463393604238792601307,170161874024127631858132787958612111072,2535607086731241386799484776165,51428221631765401737523521649400108609929939957579600846794536,6277775261847561078000482189595234368719191858687813496636,1350402616338358482909352967107745107062589,20528274684314352480884928457846655,3451289535868856569647366170521238196064085139436636200801438163414992,18499102658832936652349835133726673,156867484299465131733755488860633968595,25475944480814817207829395441790933,170160981320802880477821166983538061273,3723878398533818643129607958491,18499736590530773621099648954544093,191033303774046917936164830,379619974628471217819824095,24014927625896258540359340074905568,2476164204180808097878546821089,3723878398533656460770491019234,355440572648317116497342436,19797969280834093634738913020620773,3723869934872039289680519540710,24096701071720770134685415650766823,3525789855851890149130914541545,29856974723799454148540266781781995,197400175209253154515704488907918061553,1238086335986581322532868075507,1361291648915733000280632564531540670689269,2476177509301538271429878001655,20446927153937308814435948105609209,9318039867473340079527091482064559441914732195113734123519]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1354954327835721117535193272294477862559162395007265196707356740014477773422549210421695430316730939334658944554036368541923957382310398972551102367700212925870852423165853961936333338884886401963555250285929528662321206671332942162207249525021473507818600236871945561094273015821520071405552233081715221756239170994256356090367683060439155092746299296426133213878211193579158595345559655937108093478525841583883334325606040423955025191135681720570470356655971024372009460116192109419442490544777819706131158809673353511102881237916349043616884751003019777296304394712595046057755558170118366950923788952270841488036110417333801008392512939296692716079322974275236438562310345819696410785265266663828368077014945588938174740500426102662870220719020592193377258655555776516069006993431815547364324023913401215958538305963321775404588704247896710269723328267833591841534068787599088304039195568897394031696141172580654804024587278790738402774677986402316868204893676734124480258393533185126149776057404764748874421114537692615663443667166663163430755508942033184383442068354502167967320739500459684259017234844467279783427061914106778904890261756134635621953366097133134500253196790526760914971337100912897615331516368502247466782328894379237877377866466994924011578701477305990252501531113009039025375779861839663552614880376853292820179770351679118471346021828735324380665822471801426417101377225752123160263122567452172465193448399249407519092293422336916423481811336530915797605919820133402050944534172161458971325964515149842410880224803999004327287987779054473231407674155479432099637203734987085582283539563613841623104744884919402933160930689000191136175658372088435843193314357935784363185050674515372208460667496576741051467717003904146948615525534256145666702799495949830908516310928649222074830194874490454873974601080434676592530210463600746989941549244431710512369496533935367879626884092501544208469600373419575102420485991540780957360146716103935438425941473659306152558710279356750485787420061308370394055338453196631850910506670998089553976403742836187939187642232275700856056475755664163169609864027325429046008199268713187259922784252467484379234292729833580309886023887437727660964974017837862492342009361568197083128236543918629243366016402960818067448632364158293530454389246732365869309894086392127338809401620626388064925426962181720536303402623224159225493182070337672518880230186520480757699201376210861935452510784769633324787402442342468538578876545419895800206017085687314697304416448421936119678961839334346731944059740022732880316835066020025668487621737150483210742075090057495594239999776783408602819057310469940877901316732031101323440832853658781662283967400129171448985112647263265590285427243318409901750388716573432978337524683438373776971628707122680034325302496970740980258297026754973536005075288230596879537514170312793774002545373995067910808715530863103990932222800703996109724685911011748168141813592204381511083281499589087289)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [11419288374824876989762552299057132572001579024,696982703249649497591336151901919766654993,3723878399419406447471489757202,10304702164989264791711600574509080,170161711735166838512799811756113145904,2535607091896960301766819196978,309518217960358054099693620,31584104822205691113525,20771713137705284642474047010910297,309522645737428285191499866,10304702164988673973479291074097248,3070159005391055660314035695713,85080409565408413800796561580231372902,2505877188731220968504529137768,766340221473922149472992275641839350049507717545865321,25962682755250377431154673724076138,93547167004264663568892819498092257143818969559148,2525623775984481977979913515117,25962722369331634563323470496051310,766340221473960261098087420749747248005540075585548399,6277859094312719938892216106009834459297777149481700962417,286549217377104904187687026,276870726549887625942937715,228514579497248373164879988,218840516320954349440086133,218839925862963826614218870,19148456740462296870959048230318199,19148456740462296726808675782373496,304677644146914148392284281,30107896884559181426810,15254115247062964247501100112818299,275659882268902548737273980,34535439787401395220605,27451890063096927400062,290170534095326230542200959,232139881090491989481664640,290170534095339424681734273,19148337890964084968898972359733378,291377245927299041492611203,214004812880342056900112516,218839925989115193715470469,276868955662456549825982598,291386101679529702525382791,291377246269596802428579976,286540657367278762576457865,291386101247184138297815178,291386101787616093582274699,305886127100489819698901132,20689919883639188628719061265428621,766340221473791481044094635271869414200253918552666254,226094956790444053603692688,226094366350518506822185105,766340221473987483687441095826824317974134617042464914,247852817170000828301193363,188613828623330326076076180,766340221473954816580216685734331834011821167294165141,475130869257704381985468574,484802275814621415383117983,494473682371538448780767392,479966572536162898684293281,35421856179289668890786,156864076537753578110005566054090027172,11240882405261345159559185922134799107276812453,19067327115347054652525311435878567,160191121948836123903521067915704938664,116985045916353089963943431456661844137,224883225155995071631208619,2268132247812780589637029474476,11240882385320815505482450760531303770826256557,18580549281233080221685624165249199,16633428052134689979121675300384944,170160738060650326441718982474143248562,18580450235147833857084915903770804,19554570412497949287559853805285557,154205377038411748858817700849389547703,479966572986573441640575161,19797483953931865911878680916668602,34977837320018503053499,19554510991376063571292260137840829,35418919665189675905214,20446927153929782092425736781869247,27451890063097732706497,25962128096456822802554303413792962,20122418465115489703475776383103171,28272963777453458327467160781771910122861775615560376084920507721889755389,275668146175924032565719295,46773449806566117454382389978762281857601324232964,305893801918962566251753734,3109777922941762106782305300743,12657233855728945638843095019827467,12657441817564368853141728910717196,1128476572137865139849703086395584768540730931381416206,103688384304304099831715761307719184655,493264757777030476095959312,473921944663196409300660497,479966573761269555174191378,489637980318186588571840788,493264757849096867300651287,484802277111794463077708057,489637980390252979776532762,475130870554877429680058652,12657273474646496345280767196279069,103686761533247053860815310798899523870,15700574048968539785425436795322053353448288544,12657273489155673152846862868164897,478757648319935300976390434,103685625549932478767639177399416008995,103689925955632301895366345899813777700,10323356938626672119273617922444739768897355193905834406181,103690088333706640049269313795533910311,3882368573485152388556256063784,849429203630041739367366151630409588846890,263864414585347761010185261654877548843,927935163469748164361497812473505790420449845632905517,103688059746131522083106837242858516782,12657461679007545268076914257309999,73922975527953481492114458274100412746391210523892116483879216,103690088234701664036984491982849978674,103688871290144790111236274634217107763,1125483417096914451555540328778172010933385158191886647,57004228925830801811006876685627080265684428042554,57004273538212893799881506151097591940427826475324,304676167236186241733865790,92451130218840630637493399833571052298086536098111,947451795791039073986072121813570503455041,249913362270612562563849539568848875842,30830530399284500837718460707811651,149555026223901571120381048147688304964,14273696602754760098027559993153110508974256453,85080895838114635157125880259350737223,24015492190628864552934718363152712,103688059845187285230020964823627215177,12657273481902561029092044146880842,166170051781438978803559980753209930061,544812375940779369649167378341138541146142137937441108,424355986058996613137707349,208713946784002256839533280177427558743,849412585034631556494866013281007712907609,696970071039894946382862043457019874259290,3921982653561765003026821427548,3109834742898240070094595469662,33945288092232380035423,10385792149422749001145461331374436,466978643181869267181362149255613592270372218564555129,3070233960267827496788071068031,441280947605667812788285824,103688871270337749187594351446072373633,9219960152857923187147639239332647414405662170871378096514,466979008735815263823848504987932301194816182425629083,245252951054120384636087392799660192157,127329927459689641205852090322922644992510391577444328724966041716607357843490595702452642,295012731564574978445980067,279812878904908067903166835543838962086,3723878398533602470351252271527,4576211425201861034,2535609513438290645730796745131,2535592584787070889605378650541,443698799244897071137698222,270822703088575216857526703,291380788044465580995555760,160190148521906402795225599551141196210,218839925862992428948926899,3783299521305050683868794794420,2317687322395056865618732921269,304672329250560600919912886,849415245113423904818285129519799531090359,3070215825937757376390993588665,309520579431856258723262907,1393966072005901220726263573967598053634494,278084522940441689919992255,278084522940441686161895872,278084522940457085498700225,2495965203722267075880380412354,51428221700619301946095273572070128059612537713390574409494979,37339579102378276827588,2525689065358411596978977649093,31879811257309774590406,37783489987423336542663,302267762221753456221336008,20771693310116754191802450431586761,51428099032123959343461516610285948682764317171350162394460618,766339856098311362939824202709819967783531107524161995,287759176754973586400719308,276876482852898336198144461,280504588657459513487667662,3644641772358171363414600102351,4090307440055771812398194143696,2258268626773776076794390753745,3109856504005696967994166817234,2505892905800091855576773013971,1862087913304042560185091043796,2337507670063300966395765469653,421299992171491280474532003237455834480479142997636254979570151894,28272896461518570843070578366626449296758394179339990669615127201582035416,1747793926594273654987941253083357067948509,28272896466455286412132720101139668525851357566713859964190811818952634846,9817854985674709519345596144857568,24096701071719736882810317157216737,10385237513598046985390305850470882,10385792179651207261888611083104739,33507134947786305012396238086386148,84415876746694950045612314105944191461,544812375940779372308272407018287583219258929185698278,200053681728310121778990834621716148711,164842852066229718428332432609404695016,85080409416816924345767013384495051241,8118320681469101621472336860836964307699642858,249914336579042632531460572692985197035,6958513147102128168272382792943821551691510252,85079273245348761317871070309357367789,696981374021574437365432512788460351762926,57004273505534486515112546405549913346859303055855,466978643360411378937680118171903883548545946309505521,9367079724781137725978675049189222456799424175062115037684,51428098933346178887275174742537857723626630335675727237493242,696982702356718342301898281168583326478844,2387036148129485328607315800573,73922975527951654615067794645452658140349724874304988839293439]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 5014159239375558116156319654927175786705870312431116760047650587168168217133020250291340487570408611843769657528143243505858986441099787317616240742737876911638903418494492448453854734655145814920036230786090931883554536224721497111705610480863692930897807945814331912723363197804986010712288736722990028696308303507091567166141777720547287316374873248311733585885682567253376684373110211470089806515721191564614687587851613915943655904324951548491368178503439269197905151393749479139680520739445718283630335816694575419284975401407714697724861040715667492442532521086297556259356446025135440392042357010478450133326409958899484791253920890117272156120332911112333911903444918532112014625843468341716942243011130063472919701561992401278357093652631381776418932033466853545583039472415434625609965581126152566131499721209932588134392211081852788120429311921195074053380893486468367683795704361083080717640196071812619617109148198680741792928302322445875030598508047773960422150349009462650306127121507783109332801074685203339140392582420064198116569773147356994689319220773650397192463072955352207733608599374253640671781262070803528359737280029704186661577103432928011992993798845056229598548384787214385675398803535258844281072718224404888718801455704375117602542664338991364317771656021325747554355344884359044593985493707351279306354570128721007491009418419920046093365729328599795944122583665309744110328694880898779177098660139136475041180705701070415560270388539045339007150483869184770745385194914729618926965294524205044253488098894870509164419835539171154375042851943898500886854953138545892409418815889283458395673484882567152636892220529180399217565094951867660169757614200567160374987483142934466792944099462937951137158759883676368384933786037972878823986102688756974109868627670563870554970499291511331112396023461584214282042692752936582270866493100145142014503544612140744946656364512131481531641161325471008585572477459554678124484702305588577211108203425048934740958210910792470826794806844182492555170597804094069109677945290474389529176913508449085088442194421142669669474881907926835802451333733949512878162891313814769959593148324960138091077347854718102390646730085393130307710182781660620540126128374113068358923266381118158336135965890058115271927831474960052165371840189562037721930984761471724161929037798103211526897062979827722043009954702431111072752107331972434586256018411064921905771883952854302234569513061855901856043874703444934578597773888726075879689370189590562065745665742527830789847174873301766258794601819338269051934475175929036844226290011783499425059596452413889440377278082415171281113607401429054199304503282650347509635605380808342828662243165402878412235323090818827614393672805185293293182046782243805076824737564816623743816876178691196660755779537169860759812883538956525497335961207027832200325105439862428630000904526033208737351847648926323413150286982300791687210905680130241118144681807239999372759545495354162106270487430578541386612138427063513511187088610370865647046942248501050893982075991899852127493914657347977486455270721861051590574111297963381391955605242507563087262292266802207311262320878998741452799037833381034159081216726351567276738525358060721374748580318732280864718105387767782110286534854868069735323824380515711544425286367135243846589837203085287034985276182628037525129927945105366392606187279283318493458776959447870380279946534258823448334785767326306479885645092201567836932681048791635303588205653548383655507543814350336821257527458016365870614873886354626694134557473925892744016980348497564408722831926708008618306039365681525966361316512235236103997266163132470060108255919742389030077626981273978640191904651671051609275884864594148641072479470921632089644250056427316978903228408825147475213317653547364674975806307222)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [22829086850549601046929147390032049681623387020482181995097956621626706739223530975746,244588336937356662952553453684469838339,9024180864587597854027905862816258186565806066616371130887,5709682288401640689646366534165284651285754376,10142323978210235342823097411908105,5709589710994398601618888193412633170004652565,30505942512520507894598563736072726,10385237513598046967382504410755608,696981372966463275720961035451447728976412,2080014540567569833150925644613477519569437,137388112438588189887150912995674580003311439458847,84415876746694950044855696171990299168,10304662511008142319449672326230561,3070159005391055660314035794466,80423567765763286565339722536773792292,212686865038479993867570992698153218597,18986563948292719939065280275034663,1377615236238884231800008175715598564471345,3783299521305122719464814522931,309522645683327904588476980,1792741509701258254941374263861,166173459632324530463304768363932037686,2416750341606096287780224250424,18499657307960841639601579058704954,156867484329234935945228256629308142142,280504588423245939216593472,33945864616753132089923,28272950397868959978664687606754070307936437225391606775222555059535360601,36454819997761696739953,15543189213314597581378280938316864261375598055925336883432927617652078673228511195765,164174911644202984502972279237823574655,51428197180692841236386566723473560309971161536491330512761491,64283799614467685506405934276500847514777382602000825446183574,766338393704644224095681073363559111899202462682067610,231612340997088711158688546965309289948401494716707505728724429851587335041706,51428099097976665939774261384347596866917158829741911382569702,28272977364397846814260263303633022763333816849919939521096763839116882670,1393956766192847482679684316559761602949875,6057143811623087472835917292269267275507864081583008592641,51428098933346178887275174742537857729678343091585956914803459,51428099097976665939763370354682785639219057021963097235927812,276870726549887653323354886,28272990837785143638198181687939914381331104661022542249444837939307393843,2823705916303661200676415970283670410688731692601146003485368385388089845662757724,28272990837788960336762587690592466782249009353190409498754011224012108665,51428099097976665939763370354682785639219648326595165635359636,251482546107898733073052565,28272896464806968683379095508779258603442420004902227647833665123912528809,766338392098957902694251797080494321001581513173513153,28272896476328714681413372601222644544192010831996399489475561387094586317,2371653599148088823088916673377778827301734253084278550284544015392150786927375315,170161468257109038321079407763691942868,1306842482686674560739539740471879649375191,231612341010568684491307493854305596653895348448936667995149645871371418219501,3451292827682004291327226133711589428430129934243531271772208504910842,46493560746806597691858193861770532108153742190142193758145760268349486079]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 27711212932959329089519044839078921318354668301438004567514323569384138692911914777550408249906374534354487192047405928458865225713386436875845492637202326973252265423330400915827436218475824150077280679777118599800405572497262024404115012368508890689522871233992882032935552143868478002644374303846650655518820898957247229669692843567990230082757948292575300922150167004316660127292897075895140809877850961537962494775032173466418269488479412975034215194046115014676599495380471182734259345552812029560601753963570659963260211524474576259947229319419463250170575675267476829204703493491147387402000669241198786526868736563085759708185346918050808992411261155701102660728382747193215550245947350736921790295124532304049557495382246699793882332179146469938562426495812040960354161411872946490471223260683222911681231992426178125486349253632106812054841399876116590373222673542322848044192861752857435907094275228879445692110987485181368887956074723597652697568629686816434707142591278151348006229389710659944039479149526581070249842825184884896681521825157719569500478528449345184138807684717028263486133680426976121110627349544885492948074909421785868607094571716095217166315683552564440950941177906765303567525079246047760674677878217258493704853319967860203959176397426146861476446189005918169423211551251960861788710898810595251068431676234869382482783670637871172816118942008149804739566776742544792154416023744436250993441242161436468334070762478270885140236449684642693818554092474089400690505270772960498829828945231182713927905250821829662191570697087773533504160368901550682871402363153443751752596194743388832416884944368256790287880783718246066293504246015704077146630886682247841473900479289114172295291361815681248629603041491080376300783425491515566952270520231202087066026505301373310804426842711758486553194008641815649964594330297168282793567348623818246315253004955087117525217811808836370236905103659841081877733953320330455981024388719001345803826491299568141182216546962826248994295206438010063650416106811298386218642865906037888346648860127943281998571287945738828250364260379220378251508808267578403123913654574255658279124663545309935999541535190085988375055606896267318380260875584965298909588453732882457161490717805868389326658656733792145847076278291190899569250996496168419662851162814709820486354918774726985343553008254403842869352964436797513416303817644536369769444893601118303256860543677047637629022879773390569525330139106316738085956881769666858829710578552653138131198931279393827731366350850358820850149671921924781957116703534743156407458722353559906439091544704662005210694446265420708841464355728592321411115820169089604966318139209702850754261865405188464429158254690128360797496183318954752889211385965538405500635573715455161009066602756881023875855845997346975851834086680760091710418946004647321318491595298824769944840930489741481265585138215240827371232525207536684127854803667078065348788196069037085528)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [2379064292858616509635883332796392790522132452911963376005322679218639541208134769,51428270755453350136196366444340626653669779063258019636589689,421298986461971897444558231488211431091507802359222955992786285691,231611567192590854041016777910969614099447199047583427083330796746798697166100,218840516320954376820503846,6277844128170578261113608214461774363196740882406916896040,479973215561948798254986540,11151407182623355832900614496390346381330363721,3451289535868071916962839147389377427029640181722644764311719127168355,6277844128170578293781381837751557309492144366005571696105,6277844128170578261113608214461780409007295276194749887978,28272896385814313237428805897022898532363015903949948905880931218697795062,6277856101159819821620723343374258720127678337717770270207]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1036889484446272187223945940600845825811582858767943070249289744272953584705137913792999578070595603861514384697925104637348443988627057335375101826777931765276840575782522751739902878386915322192018055414309301428771424186626445843317320846531817816961976521558535544771144630556838477402956779086683058007649340962740871945101627259887526976811429578582441120742174533982738306368759819085753966592288758250574661888305737714315681067835217543406768066013708720779294286485571693857486850372835477245577118102353654180260994868354166480429828916552094691456006921309734262033073339269407298286170757867757712738741079334202239711410066153127980993602814330843575475190474918911071641744932871968237156569603684670578709813046889255538630597084183030895983615671413653157740145393839008010074238534131196502170919125956336762288035444618720863900252564191433860661568742112419109635797287510145342994382318895168978147561406751097626112345698346916605902453882907153840448731079125518056594295928750157558351333957180974559502723913705830998068101603978170191798658364050285096002786350523934672731133386130837251071742766341864541961156290053427706553763623915597021311888853070767889813210649792302625896257997683213585205761273288528837587075734614080966817559403664978206814211099863482073556135608328452710899700174470750775887356893703609584177907627158622014230789544974286272116660912313169581664826783670766858490410920029765294007439891839723521085344450451714800657140659896391823816184530712645794175674575234478047305439359120208797930525612464351272580824256201910304887724075012876469303294274263379407180909021517031476416087130023624648180889508403901885571391633352630743292647280550366910258704933285323950796480978075383997993728562338407751161132079257388317711444558400321466613962877214869201115863693912446100451226832917705849374097741081871450129612956114168636992037220551136916121428209575677789752214371018754293435546911680094878841890895635675914280876106190086016778519871012213237591249963913179438678067477593964893433687366505368862695599521685106662631890303395997698489925967511957093549756160116908533265605246348986775457595931070153079334003645198251878852705825532988263857204583897232560519212275122805773630787742821543860186896318665372614029677690375510334117584058084164066668094627233285683749456400950452739559758663429569067684705813254665820073317386495417571985629005464365276437427386875569581249645473690919789742091364992292829063465967404669735933472007495126687695237279289070162603006926348211146115223705041191911239104210386316435810775656023014295578958345975063299608896377975800043728262418232330320800754631362057846385105958810390530437585352367539082541744087011811022897510261265209439106001485462765725228285735123358816662678924272505311390149989352768695402891949)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [766338394552072541639844752741915815819914653127816749,51428099032123959343461516610285938779244002690112192712029747,272040927094223846230603380,76740511651353010785279944039436481779071071159542206245516951,6277844128170578261113608214461781617932250186501329925863,103690007114992160138745211350684678045,51428099097973377115042678492870924917621307810874291460651003,81091264709727376477944521111415109630,196735561062738975271094779144227174399]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 6142774269092631727981764335376601139966809158558979565105891136700113393625885046264853248836660928606383618680460008626133487470431996033045826068419834206044199327118113988095070727167485594189885517795806228259391390362674238082100714525926593761845845711845883212029024920875069612922770504528888406035468105143936212992075725604750214089854127304089936597371660656642730395176773146711874706479038795900711235335159154869106954759183474172687140709081324825120593998919522919188274226163173463894919021307311934777580701608677798325369669986629584968584933893560375233321535687773230469449266119535220660095188624920109907251527457729846450576052797967631226399934203240052205130110602021255618929676884969115397011117460076480552877653874661595314046317231975496773621876785281728251094372132141537245289570793236466239550870657960493750220508047495202930733816635930666966132427286982408488177107883477832207256528902380490567374294008973268379793071197283013711770002381482016606544051567197899953017514161964319142319408903704113179607963712088638486399842525931122453525022107687340754630283806264385509416335512224074376081692406766115383131111034553488227415417241650052259269887597410191239116128146342754233113522142584950908482430037092332192821137000135711749588967737925801508607435807260635320062390767384997396419270577166702232362593408918071305078027539319792679186368084598678517021116258751473182401017778765632455617572508618457994006970181466763261319204517823733550290011462623524244659864266009120935352518481453280883757639054679688800783261899288572451683397857046108706346014336824970120806486193183538473057312604087538824614216307379035501343069560044133540346037711681809982947074371202514237849098061220837412457541586089288940545335325344321550073004306971779666433097241638106586182529050573656887268111149765244101220643034818736939919586597718974100505635475762549194455848326689722377977678611416341776509822236235782600156618540155314455235725659849082437245589895139529788801956422278372603099573482601139976123413374042493287738056419766366311028044701144332865439809150721445549507321717063452472234877236736220114357667430022737015511162534650071359025852207924553708251178821651302480115888665219166867422329582396364610818357414295739382795273508632476717562837338875632126442908002069501999485239720785968506377414080383237702262853476754627732138077245609480071701117237257809830271929332888054059197087011937070217978422642912959980777153946607601559398557009001982411276351152593295508983603832799670493166102243860077440950818660067266643922356346190105157751141108418586628731141730552732946338643804271646426827530463625270009176905769658843379227081836755117098399809281029976608451854545783798366535677092554916419498)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [6277844128170578261113608214461774356113083040925066606952,20771415946257989897001589383051627,282920816586768159093963170,305893801954967168909982117,6277844128170578261113608214461777991154791342613805808117,6277844128172719187098512260513206400101428780020716681722,10324027419311137279110752627491617994287493366581539256829,11329769566796037572455757660676340907928074751]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 21315686957053864981308005593329250198724199372640055321746776495895321172435528810232066744275294445789512947219655574868152403682535416520117444089228538282983686567459974853944568749463619351075229816871299084802873783247179585508849202912543359287343152586979725449169280774364650501009645647901130059317409749736389464653989823356152152378245583733867293414163948329060286368264012517463214973586768631119738000061106150258595968657230041690680776899446719108837896598321648629853370808855461348591976080681527048815601881450083923383658150105337152497353773376101112576378687246117609577745848485411441892216799448551845752709237891037330686140004939689866230639072867319485293508934367454099994921565992156517036879312364924511739537488277575432802189122548149232531576757179829149884938980323968602584778633646010864111598437496957902610879334189920070703335451788572237785381999961922892462202125056381020599923484221633986749822311621783480929210803592853754624042727746461199134652698115617104507364008293051868051383864451818092730001928115732723069970983126142967650873106135246069773403278470662704217776714248898591695815824277279353062268177487368241449924285279944421395151828240544069483375912320469053524534563418655710043674372918095125496771994259115250501273990526048940674203581984472380069056991917266072764992791266238665952097855996288987704173264140085230725024230824506167550544662513314206183262337140673784451380578184558333661441937273320310240359724535767617437097998594744574007068457097124714989602567656485683354453941731503275023374303659976264731941226975587486332990764621706819563238282845729375795424408376491149693609082857364103232972585560937754932542975727426339209114333137091823435543524014873687558769578874792822388331718953445118870416437231694312355182489673167381556302341308583277737205556320370753136253124860443814532485111412306287080494381222282231942837303369597834269264493328598948602111648780823190543975562043337682407696868131668819284117506345100150171073929980505727496464634401273471096225855948933456031912469002102468138076538292274081361182747877694276049608215724104842980227935269880963207487424416171806053276146585234951592750353484115930170247061006142009719382986879413605744931776158505109096193452735953222703572940799961813199281296853340231300220576764965042626796230885355214363878834313290545194930703642568268246071571668684736418676639862166891775694794427378137815510724909714033690257619179194144074901795350420153339585668891430764166012564389027866763197659584707969049731182574442790801326118166454288916051586357401759858522612720944568597272710013393417396989236771947211296023917236426292807449134487268205017533207529013654177085084249350049326023154056837233070055966181001590410471729048543188339871823333838533)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1897361958441704276304009444646663078702671453930593258630732225917695718375340603,2297561125886116571476978597232678844596148222174754305773512042206668700988783169,1393945463616726969874311505635407171566147,35340392576871211062829139529950399683525286437648238604675487517979327067,6958442361723831200473261129844221413451250419,93547167303719792680645111418690895380269866302416,160191284624064434127591094443447991252,34536232493501968694229,304682366927719370751425495,421299992171395498041726247852906412013612723075957994848137395163,218839925862992413916543965,19797493853823631704524158703385569,28272896385814313237428805897335157971123519858301127182942421869642267618,3169280050826692269940902640612,696978715159736605054662801770988768345061,20771693250874666430022193978948582,51428221700623321075597933555095148582453193915562853669944315,6204290321942875564991999958509920326404304615160025070591]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 494394251084948357145689520773498127350157648753116677674096386366004013121466024746891734694319547546320153990052076285961419836329604352040673718042176568572035863526121824520104289748885108910789103900704169033649811982147239680757644653159682256232235136595666020093568283227481746986296526550081827331061589814114421726400103402037036439791620927275973280534953823424068033209753912416858513332244263139291422582525134231976194779530648621963851706342556642032132247459985386268935165171024918487425944137477661996134961099832399297815503034516124032063606216426963410714724568374819641149569136143213720682123540125340278208636861889327856801118976378308410897628465941897529554278790367678593597759315300117318024263970052207875189987350698288016022164330106992377525947949613308206549657169312965859131115873060626570770843818889868971925860965839690055616293464400501486005889774318817002524161997205048231151527343227575409934722206735286870482693634158689294374206146582475243456197807354326749242158566155212333389882813676772470613499483161234755897674127683858170052498964864829763029852352367533541618573179113875260564897658358937126261391530618644912115954565449117121976307748563513390235477541217231513767475016123679332194858846942860772222875669865123902680452163763506681416027949626462084752618532069757270901582651049058380329298659812388029554100872089965208671628725802454482029913637518078505247439903728838951762581494319062338274288994100035492852907908356115857182944012268105707249292160220470217329440608498327076829963430445847277549582464766705107679800199302163771980681357241765316419256596721051203299868408599005582397983676080438934349172721607086277363588970307778065719015883745223143476048657427190105045291882620235636572064308200653165013352739605618298615609213309270486771123432148072963139531458413684243627165722736462433845491283767913164275137809286354042791812792748035085454315630029494228002264116766070857149635722752349013774598846547440867679328447642118982591477626965849984856781187080824613883086488488608216665480580888828326262648884756128890720300196969795544948155556332306751884093399135300527872097808954155474450956414217130496216419814341578177228602993503825537919605765649538621120607191358984038369299759527826292619327139980146890967943485586593902573380765298664885366325957022369289719080668677303965411540223891144174811307383162477352675318678244114459703600402860818477894279756781944627963045128054272445744101431083470141228029939320549248524208623876136711426986419309559544457738162450628261880260435156434599733929491190730194535943373606011805620081479209582450641055887869016755207644845337986738021048058657416315538870091528518714444827330882647071441804952391933784408954722946664614579886984877805079904404773170971926104923643145094806212197786113883175227038839230219454)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [421299992171506246251432103377785176655300652776920832638400216068,421299992171395497676127825607058666627817431746353329923156753512,24339654167988837840328397263387756,3451281297096473783865821032384097809831031072486285380911610488306823,305893211515041622128475272,939907784882942610096387956626444517664911505351654543,766340221473862259776414190472269796118599726340652178,3109815400085126236027799714963,3644650234838872595242509941909,25714074064434744971415055217974515465292314787374725590203543,1125483417096914451555296939862928928992283107506666649,37635807906645855321244,137388112438588189887240055558836026356512779549856,51428098933346178887275174742700156624215591045990219221187762,51428098933346178887275174742537857723632828549797272982797497,20528155833606477321803828464336058,224887064042325242608336060,103690007105082594604852082070420077758,27452034184856035376321,150217936529106346921109764978412240076,32174923050122514119891,2416686261453080042056167865558,2278081712621916133708207635671,166168753697309941793319843056325639384,309522645683349901532937435,143573987278221692486536657732689771742,162183097960829963087813759206366788831,3451289535869175328720231873826020583390399877534945157157825341701344,15416493386689754228425211498806500,103688384413259754006138321474584919269,319167042945894836831829222,475138102579309437428579559,1125483417096914451555540328778172010645130591710625002,20528284579370858365524937439853807,275667556979220712499297520,51428098933346178887275174742781246624363340473329950118526197,103690007105082594604780015680289127686,276877514789555197862362377,12657461681427019770365314628467980,10385792183277394244725372342648077,2268133457181772439619415981329,26861594224124881779987,25962742190879372964783418978614548,167497494786494425800171499262053760281,305892768721132856131075355,3763492480381408793662777605445,304674986644530335118048583,257527913382010391804919113,2379064292858616509635883332796392788470425781028046639013568479270705525865364815,332936933034016827568366926825126477240528741231646241280896233729873209605463,3070196483124643542324197965144,51428270752460193801709885209360724906912080718289318796115309,766340952135499675307903134392705074317912193419754870,8564509849893042432369527083070680216254627195,62276107580893864108825618002299582097015055625204863037488518,117292464925289604314483427359026775144189662215566,14317927845331143470183183605634862644076625305,19148862829530012900205578496654748,2134500912848824996602405788250981037555102,1792733045892301342635363024287,286549217377104922441301410,272039156062677578816568739,252695751770303437095189924,20771713137711483451037746409127333,232139881090439204602035622,20771544752475598581775229837524391,19311191453972049745166629358943656,20771544757314843635095898770259369,20771544757311301860233746536349098,20771524945434970015690831451536811,20771544757314844211556651073682860,214002894220727439735012781,286549216494302620199828910,214005698323985027191160239,286545674719440467965918640,308311357329262189065682353,308311358410126099634601394,308311358338068505596673459,766340221473720695665553723878153472153036712330542517,305893211514905270875471286,281713514026588811704548791,252695161474493078389538232,272039155990619984778640825,272039155179947862596140474,299847992139194518105275835,288968249680012492239945148,214005698324057613212204477,20690395310649797015899153089052094,20284766925617834895362375478558143,19960248367123704818063108721229248,170159439827960015153288469695788105153,20771693327044076849648708195597762,20771713111114525105691147350457795,156864157726811902872102258094409399748,37486108081297681333701,11240566586001509312811776653022425097557556678,25679903520584933621191,19148862845247819802914793068576200,156864157607956361950121990076624682442,170160494651914733626291090148775837131,19067327100837878781721146892893644,18580549270350091117593823185616333,20771713103853590409509977912655310,2525676975803932616399736683983,11419201233958515039528290102551540499584269776,249913362864823781420832196868780637649,170159439798244618064384983616952614354,170160494651914736430394420322253028819,20771713129249887617018924960202196,10616407079902272595994191462562942684024946133,286547593180824133759286742,305893211316746887271169495,93546721228952711591584896188872465588253105208793,170161874024127635990095367469613858266,170161711487537726734612515877011996123,169491985827192309217415040212963048924,19797919763229569857682621669981661,28272896461509531767507817168602735788352825160672122398752255242713054686,162184964348595311135956495292905176543,10527215014066758554404194124471516428631948768,286549217611292103064567265,231612340943162232792879436342069223448178970801873456911745627412245733326306,20771713137711778058510970477493731,18580796889792675960973340571483620,170161711735163216163099909332633796069,18824344281917985852681858799517158,170161873746816969224714495853090192871,20771693327044077426245811752025577,304672330403614048532708842,281713514260775992327814636,9817775706736720409282428991225327,170161873994442456586211814121495477745,1393966071437250881410250036443197662445044,421300394028661868407891629413338613914834112312930767879973780991]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 161504130881578092623473726595365680744110154667327724635515801883662264811584844568992691235195606389235154988998612216226672852813489731677471560584467566465630794481215695341988233733157813690767908523696035254832993838455770552688667177962511683482699792279768996364787229795439586097426303854515009989741823281465935631930167935465384325157660532985547264158547168440406192283836789351836894669381606710603058671996075038395086795687387158224025358980204133192286775210033269651999609352633654357317910696570169473158904502468783625689933313062040329644354990368078275871348425713158803023607409932099064081380420092033994281733289231211453818579368196773225366311606057640710906690676874915865708120016596855095012124073455658584992129876022268502476860778346216760643450929775044927104024173740976405792205944665151615703523471492004345803599989265592293484250844437933631527387148072676874486991003059912701491546649538034341084269380023434857577004291937820732950295201097275203787263517416990879480902961447281701001074570601132179843563053393692331730872210200384418398028028977948055828998890921867176603258668742147517653074526141936057981959457628485177251310160389853395436836268035305093633082234264082931456316164361999027651288459101162655584111322782463384944777387975639813961790889358251624627129498539439878258150318706937121586654771037873146288909605153283581721943241768746242760307770028044044293308489210689966983976316574743880312755399552376815568152411392780098130847706667507119271073398276707380904233409606252219974998651027969412795188869325931218918357997008908641280160540658047922130596860601320669001485172877119799799718494960795148619970872438153093338043026044019807891274163312171578902257590375358498545035082954628724461081925779664510803535491994543408919729597450142937323739799773950431056079159149584684831853784059437536663554029419104752603571726238902567732049154320509724720345182135114580082005208268757775614667775133538822579400620041289543966159826414051619506778778218541160634293580544937889362995426890065301811475502052068058103897405308697031188283812731388302195445758524600910734103596674674672038904923703937903970380255834490946624303143878729750961082714509752118898167790411227751757091699719064422924209808432033204318335527565804381816632586121595359929389164491993660088563103708400712603513459587838415081816911347219278100390824733994787450897778178548039633633504405505245107312550009617764313809087973473218667660233990207223705156501532963986838776703042657012506057866299512622673948550842930441774426242920354976965022550488498926595006559881657095652544658092686601702567569214395309327415192959212345090203552891022904834243570979214885190421540881967948810146884853608180288177899726245071635398699917637859438035704881229480060724012745388311014159012435437812877427855422394883880310731303662910201740772624822977429392764191243935669501021899338075794553292027438885394947125808076568949481412020206709859604815799553345555981685969258926773995874044933662620266712141256552396321671341806898780278596986999509587870769094518718245515729654120041869013934024612466376737908169532164579176844445065919161287564494520941959815580267739135490397316765877266576743517488758514290175481969445806972128644900275288687451249899313838580416548134300240630786387105797712963431782559733935863670012465884600537010837371106835536185518358015647495160674577915357544945314143536832737)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [162184964348604983133475755429859311129,170161711735163216900429240325731401249,1393964742534457083734110066515359269010979,766340952224539361117012855473445686596231679508889146,11151712107529240231471714259587872900990778942,421298986461971897444558231492863972465626729667001406689280671298,162184396351992309980551979539750600264,379621155274132930663104136,18824344281913263342061810845892256,305894244352561382026788714,766340952224713592335097702410810581778460026273152966,6277865082087425821509552766263838833123379420146258821119]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 34013231089207185040363943065971724595723732352991685506028998167443842181984528509496944901327289571196631857013801152198991651768327850361461911606804937265743289077815247032324847836496008709793798854781107446344299103597114718734306332149845420871441888485046867801069323003511458239198677103276039562079375164875476106390909248719789295473227412388559475169578441082305896203375996090017092333341562114722998563692599604221741907168550133803559624117219882195890745542370504765195334105113771896132129485683763309674273827372677978754870434122075731053169792860194951577080883855882058012844402160228380787583344899628761733382970729847473421757097523003629442771381191591493149258361539571617331170475798074539029712297428313298179739283030265554503912789509730150952901791614151928456910343932308175313968841334837463707380574671873418238761233989887740788651452434931794588463138342533193495784835414811655496468391067580969901246658254901103481288116237120637317089412810009018774312234733783001012098402228729001129544947781068940736233084388654166243180731093349088551465161798486571924131908368105368643296412615410597571813063090945400395554730339676041336274594531395142728923219398235296113125909384810675621602551918637287012302986526030524844464517700958319438771579198313251218641121182778714372191616875269911706419445110666485018375994546537861084778185203132833229238182701825796217029627364698717170556280359897417989345768006620315469200729869474304208480497352633750796359875610963358733891718298818584853548982933845472978035044442320163081705693057455893929851320047304774469572077585832995819491597442997410129902610429896429291726510613731603520622042001371904004460058387082899963687293514709879251965297345214656977672462831073920420426890294500215049483639274358086168740790622177311595072130860192250836301639529991950793011739884826889354962788132908194445416503999741759998371943498218750965947980416883244751930266285287967761523616301370344364085923795103035715830810359841608741663595796003906406097611054285706990303940400048892129341770654630249823486012073030158922326184561213508988256151375063635856174324630467550998614139785919296004279524042975020847044458306932533748492408294381731212441754693247301371395123303558093584127830400878866764041671093005013182859606528956298945788698292335737974750126573114455080930573382737132799982480934528281182693775497150544225145786444835603338113855292172381864600949307792491149125744404237442980039651797182523182628743021227458519152372723498612826271237878201014825023385118363226789513394898854499069004867017469425299790798347266713468271795636012727618770289745685478335645726084559103825267853329709541848226741471642867189599948139775390140532923997737162025317367681670855876161697147111862137567772127204778372412478650052)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [93547479519597089980104108334160706176239241412950,305893210199757419438817623,6277865080623426468049307193828456625865019751592698462554,421300394028673836278487490096452663105269663524726475727741796707,1393966072005653598872319913010773179122021,231612340943162232190204106963273147929762140683646147979158504539193829376358,1328619228187190665770298213176136713519468,166173459632335415518498164853682618734,3825489046408490016249500160089527118792211530800216031609,628659079673763162633834248751207851000522055731429311174516031877,6958524038797705299195175376663428960340197768,170161711527160275048301463429152915857,1393964742047530683515466000457538925904274,421298986461983870432327888371031298618764977114908892124448440750,57004273505537809828649383891448771517079188554177,421299791304139964936967973529071475561225039967911244393631072706,231612009659252011367790610906464728692425244676269017769908508530698907173347,137388112438588189887121208479361351426794163421668,6277844108074484727448586497261611349039806215223960814059,1328614574590972735514535232105943923573229,275658109219477544166638062,3109858921414632362676747092463,13203641914912256642042047860971860448208241138,51428099011171872093698603500170780195485481806391977976939003,15173035132295443576883392380027389,218839483141150066235818494,2727419355414665851440061864551436101777418900154952239988459129441626939057914367]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1190712406110617026803610365876621673603333822975087709605657493274440470518598102530199125775073760086634140179436884662121496825265531599485726911839612759465356222832896763499325851549972456371279584913425341609147356068786296432726797231502657840278192788579234645102522057595941222860071528122045607498437710265301741985305239964236084136704446801464672747878238956242412186739563601231953657715195890045789620592622024654229278853952038841640828770150749085003363398736173127083833359409344594050167769157337384886308589429741792573505485761135018424371787879080412308637689497977905810595492020203673342182883103240151759667282679595634149397214981540132155230675833608420837664454718283265090053561310497722263241030107442595519741756120475445303248893133537117458636770747157340661784622818372671488653601901801511987883230063510295949280370961121142684336853954849945231351623589345974471042080036914877228208830145913882145908559737910617673299410125031771135237913770180889568091522739818169974229963579176035339798926266747978443488986810092604830626311216630187381846568039405579116856619516251300396367533303602717812134575910209152472164006528380499320927285568755970525483495934480842781496017131562089785847872590280150140474729913632096637751899160585219276407597376317340455543452497799650754461580431140784594868620781335457846543195665846712328725317642378611077839541811883754275349985624166618318033460081667489161576734628699672593278948511260477777372696858247188254101701381384054506535948079518601654009996302451122506099515855816433482277681971959753511620921044948089258637289083540968410611323297864114253992476979363718197629321130960424014013460393027277615450594319729379294371066537705334056096436093626478107745927867027246695692434203530435164255374072677395938431959826101883784372537627666701028055444813766519547268171672392616085155531457161088829724848967244470584487555858017199351212849887166907547424883549209295505719189908206867849253894116327621702724948986034860791098010022747973696825533359183310796687654023951363643847094305446368641042531789355662714466847470886103975562053642657557262379043894301911079742212207160241705929491872108693174248283526346452989986153471213928420397361687420666277891920460776534294135494712315525578359791025733769118719020555827933407247106308020707464931831209417631686787136820402643049422762181430186456639930259218572340799595955460912958779001024342505875374924692471381982825048515031901509349508792133605005139924124719929247766727610692340503363187929612583190133267522267515806232234901603777211533490657088537549742776246133963546906590696767262733537426607198462395251845099947686082653127455438602972705188131770517607297501436435738996129157016083376849452234944742201910222096600816853917818636221159772867084778435157838575362212744150929175966446301299737918)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [345607658033327188050650848043612282675586377345048819358614664259200950878726,947449801624536673929008658380174585119240,20771693301656340156369061024776717,25962128096456822802563099506819599,170159439808148138378668025816145609232,5709671412661667801437751461716731398862979604,20771713119577005843090320407806486,5068891272410782253294843260721375366527747691737252108894440901853722,1393966069733360111230947016623165025436207,18256288239655006581368133509497393,14006555826428095419675884380261888324557980210,280495733103050742009479732,155538256422581703638525419500115739196,170161711527166319382197462853672124990,766338392098936123956126271500483058886376865269695040,430395450176852902573916740,33507808469375222360948313726894668,2535573241236087290393057346126,45200453786290130808349296499819932000055196161535083975426643,18580549277605859644649608217248344,18580846423115005415671783962329689,33649671702726923141722,93547167004267986720229801281238981322663139361509,156867727846904409283745762513615995622,20771693301654273454500046208647952,93547167004264663568892819498093193938720950993911,3451291181372629223202738179431639810883041965446135409046894087652351]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 274537056375153294744779292460549253920155048352214785201221132633853016313911831929835876141546967974817897197900463223001257887053132847884588433701296307687905665879591083162660705605368343753195683830830691492319626296933229239976236101792124626108033689550429605248965136832881933462017884851420003998757879354212243305318423677136025421976649080243289114629041734173612053855686377953521081408343097433558712234960130552863187463861776764215491966373729234208629192032207292202053408482674230069977867916010157172032699926136179564577915580149327230143254265596446227224969702534495064389480177051665458157257450579469110343968113910961888787372413154538181918560807826587446417890482191877102991281186239329701978261816599485202773165387103176635080696774610971881695528896119433848391438672009036847318433247040930266547377907148375538713502545925084739478998168328512934111735538573969085672092831665774336237556985225355218374907267067110375701295479117163013486454086116215406947072801816487782402626967967368936280422048309012816983125982723642114693850808642247182343665725077531660123729997065143909813697208129868506967355808359210503558938740999812729709370061144076654223443309197480188994949075712895517810816025933817630105704555125158651952305287070796266294276665873911604731797227430122707728152125933634440643700103681403144869873253463769785153476279035297998523368590925664184173842737471411531390540243539696991608489310090345808711024485078554316415960913063991206967199752086814684943936174662949640776619422366331003216098940235900598143486366066008665441746862268140966554566786253795145043814196774543250970617897444505162227948236882672784193534454689082709438711096007138178267998071327514611717439039090199606838710548300524067600565523333380605832990606028742334746685553438378016108701888773984840501466734650001844937069830423596981805792581650625477974368590370163078354494202831608274074494845885082217841756093720993673382324061689380817607228157920778278653096778520089256917389686493927354241617734750604073542835357675586098633973993735477792770626490124606176487360693626091050769969302156759877650556853008082902931458374887918607265785298560521423841745162297609355259726440306045098289980615080018969759303416660544452003574558848196502301588683255615425273479757005130196350823602976871116005874526660434910163925888894681575502027264608633846403199120741138272847304338565699372486050638805006521827397900569712462746324980112183840766082947008924633349183669545867316792709735829622733839416545264175657052971275501933707281550511834253239726534780887407924333400718944217268387037904433002123707004306184682729529121567423074915301634435348243604760718771329735214214824979956781092048935436321076587342620413575115566333106908893623999580141630603960960247308467391398999913296703875536856328130972344337351873)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [11419331909700276314562111755138214982570624006,162184964378319170262821382820532732938,170161873875574831866758034389746992140,10385792145794495298304341807744017,30506546673200631337074880896975893,75530698371579881744057189391342484673642401527583056734340124,152211859682144786423509962238632805406,3723874771756359779454902060064,130081719490661365672761715054668823911636675740715,696978714916476435574042902411688863908926,1852177140172531365579305403472,51428099041103425403222590121255359423581358170579016054883513,3070237586602510439711037310167,28272896385814313237419825334836898577623238846502909612975280559357838607,10142403264407829938674408676050193,766338392098985127942142811265030488536633422885307666,766340586849130034372890633121985105751015954446173459,93547167004264663569041372306054138586275764913428,766338393258629320125068580821077976830498389013447957,766338392098936123956126548835326422810668939049059606,93547167004264663568863104101446129552105474508055,93547167178495881653739753232225483801757729309976,421298986461995845246261109659167449343001797557598472427656856858,93547167004264663568863094430039572635072076858651,51428197180681147885183312572772015149803638314303081556100380,11419331909700276314558479811582171360330138909,421300393906005338377231129504036387117117057436394249700567303454,421298987271225331302031855079730616306839402021410196281627657503,421298987369337975010839460921868485601220753908061202471157908781,6277844108074707740361707539194086394120196919114561635631,3451281297096473783864723345054929088592526134630327643582477777126760,270822407454404431640937834,6277844108074484727461216678240300873314685666632554923457,15543189163554441431477503232418664005175834304000800648369818686095829383418716177914,5567650285753069089496183039705975405950030776087902825923192778507775]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 3121663931874541788319847505943975677576587064977752143230994225254931210768731527551392941039212095120159834551219523877278574225638385907650598379049173894565428540086343608847655937850264622435859937146439245081545627255063381091544421924868381666102320974022334599097643746517688603517271060661062903879784141858336288444677372474132769558300419082467606066597770738085961341516478008525109536233454409275214103180323346305934604851953616683512299858957183458872214517819425490661718662731803879268119616802850241751616121206191686290121212990224979202559076668651457407820604138735111657899409230038766009682035501416193929783124294456831792422338331201277762219389521887584443021822898228040761111948271201439305085323456623664053180236396852029290992194147666841302534855504286023706149332930862490274651370772423242077024886924069670334371708342687719699995482413172218175635290488805271960096418422829641900214227927041479143222514754775874858751540586834228173288026277922543819762743058629600652230567005857004645937958260807982126732328206660172001560847045657849595654147677006948498844204583149988285489823372730848395142742686290260092147814113975600720512852640462252324917195066064530760877122701999882297533954174026925764864205059330245314097790160721496208889023564060174354695833665123606855728431294324782192658844171774739446327616719626848239176584508797048982271057264425031188427323952552412740274159754659451810912923541793027848003343870419145336662262144869641423026316778937542324371695890594851720955245191795693061514056611623941523075116777918954050084254883242131580867404431857933041189732346473147640196647775374965007006240662398718365228556240888255486355707661686017184743647345230369731116748574193826482917212941790409188574055086556981128949045124708383363529861318486625249192965914890237529084968116732747755764565224239251630419041031281869397081544836087268572176532777038127523492474390342595581872529743402191087105672065627455918665741730143413256192862987040524334095325700039661753586582873083131755992399784338451368459298865777761976282660326549207431158755735176761792473105688282926188232280124500542797659544269720620603374490106568806618856423140954156080908465220335257010566039735410008607783687515158255875044176587041068023506839100680755712926008741216943279895984046785820198031043858737686194517471976103284531295135329751030299380420569302225263609970545979878829364510713196792696502584605060920044599723693035673467335051404300452717045972124465124478156545565392942124217043205855425347505458901695830146015413954059371662466988901552992884214264652112396858296959914173429530990988095825538899414368109614895769592541798257288091714355505442811060725078711194707201112672000804794810668009831863099112334585326630900988712003594153716528210546753949950279074843601738248783824301490712092293281454334500376042551296803017847077679139867080628226852051496916124886216868776)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [3070218249840036750417498555904,3451281297096473783864724772318957345901274273254749708615146552575532,156864157667390782019836004192704415348,11419331909700276314558479811582210945701529365,93547167107717149334184552836862088703094175975191,19797899952563492664860387698427672,18580866232573486287518185548564250,1198462581552004827618424669979,155537363451806281673038019179194500893,15879116148762373660117796634296554649902008095,137388112422251976845329306463322759508369481811744,76737569457474860141856138495950045071809889437276847289026338,37044431135611504445219,36454927958787216000804,36454639728411064289062,230932431028391262469113639,288967363281467862481258280,272041222278157823139268394,288959099140122840602134315,288967953577278221186909996,20771663611648758923665701782570799,5122918125149620601472443498900152652622870636566926354536669452846898,1393960089262727914359281841469707669882681,93547167004264663568863066616481544155570633590587,766338392098936123956126241748813472901861651421841212,766338392098936123956126241722215628878583745573799741,766338392098936123956126301211043264334161055201511230,93547167004264663568863073878300639234756765959999,93547167004264663568863066621203946636448824706880,93547167004264663568863066616481147790421423343425,93547167004264663568863066616481147790421423605570,766338392098936123956126241758484879206559513500698435,6277844108074484727448586659530801376615594057098607871813,510157840868507219246927705410701223908407985767564577265238722374,526612886441719279668477397240931570232951582598705539142933858119,526612886441719279668477397240931570549867860023661689741230622536,766338392098936123956126548826860251715692697679185737,28272896385814313237419816200630098445652170894105173221847175031574906698,28272896385814313237419816200630098440331364242651104027805725762639415117,51428098933346178887258822579408638468851893450328108144838478,421298986461971897444424274570519704354450279410246844337701406543,510157840868507219246927705410703008790170921760154879556557096784,231611567192590854040943134315561766466779257973823428092757404692303473067857,421298986461971897444424269128660695407749574227854858997023164242,64283799614467685506405932280387154569452097485178150605866835,93547167004264663569041372302806502818588306327381,421298986461971897444424274570517189018734685221591248178113693526,62275127059143947661978479664392239246631834200142157626066776,3451281297096473783864724772318957345901274273254749708615146552575833,766338392098963347212122502343028124282250600477771610,93547167004264663568863104101446129552105474508635,75529913572212106749059010817120894768051316607461923264153439,35049241881443712250993904023488352,75733233179812991219642412187749703827349142415704759667935075,249913362983666025192228665878117664612,231611567192590854040943134316292695724082049184193646194058496514595056666470,28272896385814313237419816200630098432355996267941608642808930811280902005,75529913572212106793742178286920266386161918333019667269830518,15254224199086228690173912272488311,42187652884616320679941298661999942182643385686252794366712185070388397972,421298987369239189557053680012374693393507549462471934420068485025,51428099044096580756476279297736258372976300442219075043477410,51428098933346178887258822579895970969021242181253122942191526,2268163684311453280484379740076,421298986461971897444424274570518162772478158259724316109857245110,18256298154051520647834328122673095,166173297392877715749121102995073681352,11419331909700276314558480255312888225401292752,51428099044108638992472475794177890186838891754447445877999588,3451281297096473783864723345027703178684009142761833819955305902917624,1897361962528117785374087349097112476698606946282756622913248160277760458768664575]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 79622029678409823097995018732266903234245446735423773851300509240316025343219766184203068948324950431129016247048217512483090762812285304998386346012590985767911363107767711235298571365448255825673387215254133333570652315180315221849088913605529090644830329744998149631802829223113416408762119959920314796344182584815604231321695496603285215233566557761050453472674215971524834091704137210876976087898500303922639193869919344193801895964915770484066711034061366509037670793098270953855303926826913858216802107084259527810677013410202258313743811284995590454733689380403223321747202873862004016943422947667062288267039779393748266396801061932957031505024588079087725926464822035204459126245825475672961302252041457611322899323599030575959356678322583913751214624186033933131750946928425314862629705708359634597049807686176049487386394033808360418221494527501952868381723654895145237205026052284293880275073119038156700062048625571767852739046959462517815710972686928764340327425292344716029854358432194890664541446995918512727729521086956752065672832640390038192065598736710021942447032265539297358572536312452640287922365168024461118425564472964592519174063679587515678152246932404206705844623127579929518500104707899105107971268089582371724836976170030874864060712556667433366052958311120149295984438407776660481893711949762685552524170127320268210508850050239134403779713243946064414648979456875840068342084339887433110375010675473580380362978496449943142883632008744561171576037131656850116475384457620338759091624499429830385804482279549805431667370473929813994839140548694418477459591085768234806573069888866874895809000684135340353032862923664889281972375425226431428607594274057909335968208199218113626118145083170642435091916512696401050629309111219855123965201831958876675007585641869731945100500551357667229115805184949622615141574604067156233082550285112853388018371475267612901811436240337850808520878655272134079434108100268277771096491659866992682207217047108577988472630554540544441160432086175230002303327908523144191244327305223635996729330086781719771443690803093099615764225656151006319663974627342779896510872160889794368280390406425636001503564202921889493674024903454745351407455557530334669744106604755678984355343778410097060222468857542178270597786121324845723928199962705387735022680866655545926434830121622557421097026554070398845273784679111179839014422776189342880694382539231020525211455988215669629756896157442169051253558482281330623711676704993130092898168869997929365674959949436157121374037027590016754926339862939605089814962415576527434965382117722592282056124306791343633215579050395237953002548874916983285707772018352338133726546461386589067342112445970852131252411532878415390880951345869767715523732474025717174167776301775415105408954140658567196546075491650771372704207978688324504900056774091657893383562477853957549917877961018354951129308455447672172367928108184718810641800395888027899825157368390573423934625338077360763516279286018868825589198766899545259346358938711214935644682378841838798591632808900913219026327378454633320852569094365768539050104275170955978372164351189287713501001089749594841292893107269209998122504115925869287062)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [6277844108074484727448586172663779962140156827293449078907,6277844121229872785930370419253727106429470026397335308421,1361254430288363034708100125188166201002324,20771277303020580756188138555984232,766338393793896212196861507508881743934878145657588143,93547167200273953136679814893881458686189135350192,93547167129495220817124614493499540340381347367391,3451281307944286484541060490602331268723285636464028565614979472837089,421298987369302049473493785989270143684592599128042078572083300834,28272923437922092279465572053314743043256078976431995243027728121314822631,28272923437922091372216237046998450311456549728745570114405818848907250159,28272896451643735693825590355970850422087706818175603195238058826497149429,8544958628920736168847260279506271196988857763251051950487002431063377001737972051512674025687551]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 716068596465960674865582481936968744931223036938831335101089998282648271223858245508252564472953631766303814770688554584027167464179801594189056058109001244640658069176895860136513998729003540998327069407516267384493101814995003631584572026472397024512810206198698185146607319452853963369804875302146407833478319608948785497691002826253861439535192252851895534916076195912106262571827885777748478036027671951601068425872651375298830231682147842463851270056412374115962541408804493833541476288482357714644455317919807627505295829221978604841092499906599828482483284904517494107466732944830846782559749602632574476305225688452018093517934673331197694832597435648727055591699075644334539097055975486018753388485118850321113939536002264421924352953936541901303729303768703050250832879504715989255432868194060736799167553922892763274170007295912302439364255900307349026073052953749868106118210925964247530761889020988872947394728879627271548082533656403970560516476283727418103124919589514780396756459689413726929237165115444847980070784637055875602004846166574251016525441367414677969255318111917345947880327764596818885820623676830040527474013451840599951074217482424558657983355803031088861237163039292493732233468728561973308868925831805428663994493946261609707904413896545007112736436935896169565925196221540659313670134074216721364523800021029522685178653139133822308760265170396768893659408582561618055793179937924144568499867108783446262067748102528242837210287445171797487770112103780563721008317318650149711892318867337312942818992551737007942232704605532499662802069889090731588086850196531453944778977818937220371465304925380033266649863579499069462985798521111409621222953798995080045276788495893200220013212417043433648912268366628320959841732804467438803786328947347337818651105229501865775286596908327933992625578132318583588259954876409266932073235669240892586149955684423597993965974158362520692107747191524103985896750018948835853192196877038966053604090195312927114543018867233866434076577112198839138716532736317005663059766783419328435710996227943233557061526230271714232579057080394456050466303700912023406838019718560072549084472757973489604254456273167125632896096645834874099164752597343425864367366871278355822759079926998050617551324980771343591886795734177679666841486836326155654939289766971716899017793542545291427693884343706140023349370126654193661577255203379268759734959311074413226136460199953066072800175929932761554828304734589757397476657866331458292784679896645584591447806600998828666671204332075589783665106235023538454722794436286924381594386254354049928134628988608652338043206031723237930664144995298651679316879413300185656268439907358831348189732729560709447070085276404326203635222941790864741166138909161841523662577115171384121456793105744361118728709219979144333732420948)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [11419331909700276314558480550460793404754119475,11419331909700276314558479811582180159375952699,93547167004264663568863066616481490114574128401287,177065043235100613282286419244220528650607540289203472876729092686448887218164349297773460,957903260208184801137535755035559721179735943690472439,692808846731161089926129284679224458568700813590206521701653433343]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 5394546138845888518198532544114400221209591395474530361602586378665196144156115388900719122474550443077891431159698925468924487068265917367728031527040107197402788821082401920171724061478309314381162327870494776773763270492672078119770294939020747998243716507573279185250532862059945278544999044743572441871049418495443484530900348520927074568100162698926078486210543811472590775320518332298704964468504340678498362127005817115017884100011056569717215261377619572313133078965739221735149222142534032159419013876433653766466512047991060362114456601226586231447195504707252819708658382691859618892248691138639540874068902332185906617291164657870504524782611149942231944588697387536250145349975546357200317964125900109949917160704058960818877171995147536889747557637015920257469641684996491850963611457230115319723667438061491194729880494579510755226767366967608681094856288578901149640910766864691888848271519561751721216181331279205599767496445911860642525201810287320986761225379391021289823387818623245601471520195118095866578984214754928279508836001029743972898328963770198000089413777418399255429834028946977658839455894988322497185124953051020057970499213338805392734366867018411001472609553007598050636437130717941273736200869553592967727190514718952739233491293147349477380210756776728156469706050367766858091068455009378402986725555831570349784026113838952829117467127548584865659840225636122065194194511865968010543338047107861312652298727141821904814156974276438362927272298172449769290700622618349372715574322856375394814323586865634073331446284130257770032517797983941958453078131338124375806897111756162820838719741566676616515161967188147850937725545005313325349762446317998116250575008088134624060662178072846834151739566411590043301514414353454179081662051511953619629672047959224649276387852299958570852070471445034034539608060832149245471459817644902218127677147181287024631279352927240744081220864745671015995437244199564385429797292211187548912625249758905611762827528677972656468240469803373506712912496298642653338761346847579207915287552674897008137577191008639368023438032814376457399010301503662499032286267880232480770416256938199889184865840500760204759069180004826987111949751848739529566733682794883937007766298395966318120861004911390159993221806475154495498153341376953381294751834092209602756530084511125473910112442645175278354428443749162098721257231371035519067515401444636692854335737852118499468911389731827823090471921105661983773759399010981625354029641588283968076036709524641279605960067084770340370973014300902550525738339377954369989051766090872418852662840781374300933757859693342091958143206948342140874619088251701303022078523743679794441648406624730433353375476656829620979682032770497756240264957068)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [1393961414758334511054501930124776777337972]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 117 s30 19456 (Replay.Compact.unpack 117 19456 12168350833856491372300836482928076078432540307173218049580257967101532368212214507482272675799784795248480703197637115121272109825629088441726092076850126549036288451370678568637077407818326466210748831706898122541561749819049492525140539466995965837084496884263368487595970275662968539552463591291042941566521961616790471526317895610476076529363974415589641140465622698987828444234436162468083945093453362455053799532539168388804237677017113785361746849918357363850381887404712534948218502348399361688766716949520271553054485623212575544839981703777210827022843225816260071789176125272897906865174761388509869)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116244402085899461818230605877601314942643599936990590897768251867836943695872 := by
  have h := step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))) 19572
  rw [show get s31 19572 = 116244402085899461818230605877601314942643599936990590897768251867836943695872 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have bit8 : assign z 60 = true := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 124 = false := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (116244402085899461818230605877601314942643599936990590897768251867836943695872 : Nat).testBit i → i=28 ∨ i=41 ∨ i=65 ∨ i=121 ∨ i=156 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=248 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116244402085899461818230605877601314942643599936990590897768251867836943695872 : Nat) < 2^k := lt_of_lt_of_le (show (116244402085899461818230605877601314942643599936990590897768251867836943695872 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116244402085899461818230605877601314942643599936990590897768251867836943695872 : Nat).testBit i.val → i.val=28 ∨ i.val=41 ∨ i.val=65 ∨ i.val=121 ∨ i.val=156 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=248 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
