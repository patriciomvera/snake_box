import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 1275109379))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 90719709601923)))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 7231862348606289805445)) (.fork (leaf 39033669476355) (leaf 39034206347267))) (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 84122371432581))) (.fork (.fork (leaf 92918464454789) (leaf 92919001325701)) (.fork (leaf 92919001391241) (leaf 110511187435657)))) (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 7379382255801213173892) (leaf 7379454313395251101828))) (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (leaf 41234571812867))))) (.fork (.fork (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (.fork (leaf 1155085) (leaf 42334217707533)) (.fork (leaf 81000834017453136196747268) (leaf 95117487743109)))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 6346382602072256233604)) (.fork (leaf 7527046286980775231620) (leaf 1171471))) (.fork (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044522893318)) (.fork (leaf 96217938927759) (leaf 7600770206283894702214))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7600842263877932630150) (.fork (leaf 7600842271574514024582) (leaf 82209907429036952849072140))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 88520417992845)) (.fork (leaf 88520417992841) (leaf 97317584773263)))) (.fork (.fork (.fork (leaf 97317584773257) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (leaf 1204243))))) (.fork (.fork (.fork (leaf 14844950634499) (.fork (leaf 83023128322179) (leaf 85222151577731))) (.fork (.fork (leaf 98416291111043) (leaf 116008477155459)) (.fork (leaf 85222285795459) (leaf 116008611373187)))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (leaf 99516071190661))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136283269))) (.fork (.fork (leaf 7822122132367603810436) (leaf 1237015)) (.fork (leaf 30238650343447) (leaf 47832447000599)))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)) (.fork (leaf 87421443301523) (leaf 118207768879251))) (.fork (.fork (leaf 118208171548823) (leaf 118208171532435)) (.fork (leaf 6715326495144419672198) (leaf 7896026205551489900678))))) (.fork (.fork (.fork (.fork (leaf 7896026205551422750854) (leaf 1253401)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 119307817394327) (leaf 119307280507017)) (.fork (leaf 88520954912905) (leaf 119307280490633)))) (.fork (.fork (.fork (leaf 119307817394313) (leaf 6789122479188201341064)) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 50031738740763))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 85232590831888008332066826) (.fork (leaf 102815008776339) (leaf 120407194820755))) (.fork (.fork (leaf 120409073901723) (leaf 6862900449933387776138)) (.fork (leaf 8043492070650799079562) (leaf 8043618171440365453450)))) (.fork (.fork (.fork (leaf 1302559) (leaf 52228882915351)) (.fork (leaf 86441664369572614550765582) (leaf 122606352326811))) (.fork (.fork (leaf 122606352326799) (leaf 122608365609119)) (.fork (leaf 87421577519247) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 122606218076303) (.fork (leaf 105014031999119) (leaf 122606218043535))) (.fork (.fork (leaf 122608365592727) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)))) (.fork (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (leaf 1318945))) (.fork (.fork (leaf 35736342749209) (leaf 53328528793625)) (.fork (leaf 35736342749201) (leaf 53330676293663))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657))) (.fork (.fork (leaf 53330676293649) (leaf 88521357598865)) (.fork (leaf 123705863954585) (leaf 123705863954577)))) (.fork (.fork (.fork (leaf 123705863905425) (leaf 7084274890716363292816)) (.fork (leaf 8265006124671624773784) (leaf 8265006124671624773776))) (.fork (.fork (leaf 8265006124671490523280) (leaf 23642117529603)) (.fork (leaf 91820295217283) (leaf 94019318472835))))) (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 94019452690563)) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))) (.fork (.fork (leaf 1351717) (leaf 95119098552483)) (.fork (leaf 99517145063587) (leaf 125905424130211)))) (.fork (.fork (.fork (leaf 99517413499043) (leaf 125906229436579)) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (leaf 125905424130181))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125906229436549))) (.fork (.fork (leaf 8412490009117514285188) (leaf 1368103)) (.fork (leaf 56628540203047) (leaf 88859811084653856798556166)))) (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 96218610196643)) (.fork (leaf 127004935774371) (leaf 127005338443943))) (.fork (.fork (leaf 8486322021408760414342) (leaf 8486322024707295297670)) (.fork (leaf 92919941079177) (leaf 128104447402149))))) (.fork (.fork (.fork (.fork (leaf 128104447402121) (leaf 128104984289445)) (.fork (leaf 128104447385737) (leaf 128104984289417))) (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)))) (.fork (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (leaf 32438747504683))) (.fork (.fork (leaf 32438613270563) (leaf 58827831877675)) (.fork (leaf 32438747488291) (leaf 90068884478223274941366282))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96218878664867) (.fork (leaf 102816082665643) (leaf 129204361732267))) (.fork (.fork (leaf 102816082649251) (leaf 129205167055019)) (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266)))) (.fork (.fork (.fork (leaf 8633913991695749628042) (leaf 1417261)) (.fork (leaf 90673421238059478307651620) (leaf 90673421238057828838834188))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 130303739125925)) (.fork (leaf 130304812884139) (leaf 130304007577765))))) (.fork (.fork (.fork (.fork (leaf 130304812916909) (leaf 130304812884133)) (.fork (leaf 130304812884109) (leaf 8707709976289488486564))) (.fork (.fork (leaf 8707655931444491223180) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (leaf 1433647)))) (.fork (.fork (.fork (leaf 26941189349415) (leaf 61026184060971)) (.fork (leaf 61026184060967) (leaf 61026049810471))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (leaf 97318524510375))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105015240155307) (.fork (leaf 131403519221931) (leaf 105015240155303))) (.fork (.fork (leaf 131403519221927) (leaf 105015240155279)) (.fork (leaf 131404458762415) (leaf 105015105904807)))) (.fork (.fork (.fork (leaf 96218744414351) (leaf 131403384971431)) (.fork (leaf 105015105904783) (leaf 131404458746027))) (.fork (.fork (leaf 131403384971407) (leaf 131404458746023)) (.fork (leaf 131403384938639) (leaf 7010555477762724118670))))) (.fork (.fork (.fork (leaf 8781505959783715651750) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726))) (.fork (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)) (.fork (leaf 1450033) (leaf 35737416622125)))) (.fork (.fork (.fork (leaf 35737416622097) (leaf 62126769446959)) (.fork (leaf 35737416605713) (leaf 62126769446957))) (.fork (.fork (leaf 62126769446929) (leaf 97318524526761)) (.fork (leaf 132503030849709) (leaf 97318524493969))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132503030849705) (.fork (leaf 132503030849681) (leaf 97318390276241))) (.fork (.fork (leaf 132503030833321) (leaf 132503030833297)) (.fork (leaf 132503030800529) (leaf 8855301943827497320592)))) (.fork (.fork (.fork (leaf 1466419) (leaf 63225878470707)) (.fork (leaf 63225610002467) (leaf 133603213615283))) (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133603213598883) (leaf 133603213598867))))) (.fork (.fork (.fork (.fork (leaf 103915996995733) (leaf 103916265447573)) (.fork (leaf 103915996881045) (leaf 6936804533563976614036))) (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)))) (.fork (.fork (.fork (leaf 9002857885867424645268) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 1515577) (leaf 35737953558553))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101716973658265) (.fork (leaf 136901614280873) (leaf 136901614280857))) (.fork (.fork (leaf 136901614182553) (leaf 1531963)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)))) (.fork (.fork (.fork (leaf 105016045559963) (leaf 138001528627387)) (.fork (leaf 103916399583387) (leaf 138001394393243))) (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))))) (.fork (.fork (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 1548349) (leaf 35738222026797))) (.fork (.fork (leaf 68723839311931) (leaf 68723570860077)) (.fork (leaf 68723839311917) (leaf 103916399665325)))) (.fork (.fork (.fork (leaf 139100906021045) (leaf 139100905971885)) (.fork (leaf 9298023808194401632412) (leaf 1564735))) (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 35738356244511) (leaf 69823350956091))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 69823216705591)))) (.fork (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 69823216672815) (leaf 69823216672799))) (.fork (.fork (leaf 69823216607263) (leaf 105015911243935)) (.fork (leaf 140200551866543) (leaf 140200551866527))))) (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 9371810785588751548590)) (.fork (leaf 9371810785588751548574) (leaf 9371810785588483047582))) (.fork (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)) (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)))) (.fork (.fork (.fork (leaf 96718788228420168508112928) (leaf 1613893)) (.fork (leaf 55531042021381) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125907571875973))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (.fork (leaf 125908377182341) (leaf 8412670172896167502018)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)))) (.fork (.fork (.fork (leaf 8412670170696942895236) (leaf 8412670172895966150788)) (.fork (leaf 70) (leaf 198))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)) (.fork (leaf 15503794375) (leaf 15503909063))))) (.fork (.fork (.fork (leaf 14430036103) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 1646665) (leaf 57729259987013)) (.fork (leaf 57729796874311) (leaf 57729259986953)))) (.fork (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 110514274869385))) (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 128107668906183) (leaf 119310502125705))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128106595147913) (.fork (leaf 8560262142083443753096) (leaf 74))) (.fork (.fork (leaf 202) (leaf 817072465783336024931681452042)) (.fork (leaf 14698520779) (leaf 15772262603)))) (.fork (.fork (.fork (leaf 13758980235) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (.fork (leaf 70730204155725631133859978) (leaf 51132727140427)) (.fork (leaf 114912724082885) (leaf 130306155323595))))) (.fork (.fork (.fork (.fork (leaf 114912724082829) (leaf 121509793849541)) (.fork (leaf 130305886871749) (leaf 112713566560397))) (.fork (.fork (leaf 130306960629963) (leaf 130305886871693)) (.fork (leaf 8707854109071898083468) (leaf 44535523139655)))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (leaf 1712209))) (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62128917192721) (leaf 132505178579145))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132505178579089) (.fork (leaf 123709085524113) (leaf 132505178546321))) (.fork (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)) (.fork (leaf 8855378520966094717072) (leaf 8855446076609906933904)))) (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605361377491))) (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (leaf 102762089264516544363790356))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 119311307530389)) (.fork (leaf 117112149942421) (leaf 121510599237829))) (.fork (.fork (leaf 119311307415701) (leaf 9003002018649834406084)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)))) (.fork (.fork (.fork (leaf 9003002017000365523092) (leaf 52232641372183)) (.fork (leaf 119311441748167) (leaf 122610110881991))) (.fork (.fork (leaf 135804250415303) (leaf 119311441649815)) (.fork (leaf 122609976631495) (leaf 118211661586583))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122609976533143) (.fork (leaf 135804116066455) (leaf 9076798002144061571222))) (.fork (.fork (leaf 1777753) (leaf 53332287332425)) (.fork (leaf 53332287332377) (leaf 123709622509781)))) (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136904298930391) (leaf 123709622509721))) (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (leaf 136903762026697))))) (.fork (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 8265118743802991411352) (leaf 52233044189259)))) (.fork (.fork (.fork (leaf 52232909840411) (leaf 122610379350219)) (.fork (leaf 122610245001371) (leaf 120410684874907))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057749) (leaf 68725987057741))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105181121517887267174711324) (.fork (leaf 123709890978005) (leaf 123709890928845))) (.fork (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028)) (.fork (leaf 9298167940976811278492) (leaf 9298154428528259072156)))) (.fork (.fork (.fork (leaf 9298167940976408625308) (leaf 1826911)) (.fork (leaf 69825498701915) (leaf 69825498701911))) (.fork (.fork (leaf 69825498701855) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (leaf 123710025195679))))) (.fork (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202699612375) (leaf 122610245099679))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)))) (.fork (.fork (.fork (leaf 9371954918371161129118) (leaf 9371954918370892693662)) (.fork (leaf 9371950412022486253726) (leaf 1843297))) (.fork (.fork (leaf 53332690051153) (leaf 53332690051105)) (.fork (leaf 53332689952801) (leaf 106390194929471084095537184))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (.fork (leaf 141302345490649) (leaf 141302345474265)) (.fork (leaf 141302345441489) (leaf 141302345441441)))) (.fork (.fork (.fork (leaf 8302034753247350751392) (leaf 1859683)) (.fork (leaf 133606166798563) (leaf 133606435234019))) (.fork (.fork (leaf 133606032564387) (leaf 133606166782115)) (.fork (leaf 133606435217571) (leaf 8634112179769926238370))))) (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 107598678076773038304280612)) (.fork (leaf 107598678076771388835266596) (leaf 128108474179749))) (.fork (.fork (leaf 130307497435301) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))) (.fork (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074085041038983332)) (.fork (leaf 61029942616135) (leaf 57731273252903))) (.fork (.fork (leaf 61029808365639) (leaf 61029808136231)) (.fork (leaf 128108608643271) (leaf 131407277777095))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128108608413863) (.fork (leaf 131407143526599) (leaf 135805726941383))) (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 62129454243941)))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 108807751488355205487591464)) (.fork (leaf 132506789404901) (leaf 136904835916005))) (.fork (.fork (leaf 128108608659625) (leaf 136905372803303)) (.fork (leaf 132506789404841) (leaf 136904835915945))))) (.fork (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136905372803273)))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 59930564976683))) (.fork (.fork (leaf 61030076604459) (leaf 131407546245323)) (.fork (leaf 138004616011979) (leaf 130307900137643))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407411962059) (.fork (leaf 138004750229707) (leaf 131407411765419))) (.fork (.fork (leaf 129207851638955) (leaf 138004481532075)) (.fork (leaf 9224444023324234498218) (leaf 1941613)))) (.fork (.fork (.fork (leaf 68727060930667) (leaf 62129722712109)) (.fork (leaf 68727060930661) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792429613))))) (.fork (.fork (.fork (.fork (leaf 132507057873125) (leaf 132507057873069)) (.fork (leaf 130307900350637) (leaf 139104127639725))) (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298240007367613317292) (.fork (leaf 1957999) (leaf 69826572574827))) (.fork (.fork (leaf 69826572574823) (leaf 69826572574767)) (.fork (leaf 110620845065368920025317422) (leaf 132507192090799)))) (.fork (.fork (.fork (leaf 132507192058031) (leaf 140203773452463)) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462))) (.fork (.fork (leaf 9372026984762365821102) (leaf 9372026984762097385646)) (.fork (leaf 9372022478413690945710) (leaf 1974385))))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 132507192107241)) (.fork (leaf 141303419363565) (leaf 132507192107185)))) (.fork (.fork (.fork (leaf 141303419363561) (leaf 141303419363537)) (.fork (leaf 141303419363505) (leaf 141303419347177))) (.fork (.fork (leaf 141303419347153) (leaf 141303419347121)) (.fork (leaf 141303419314385) (leaf 141303419314353))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8892402629997261095088) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679251) (leaf 7852679219)))) (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896947) (leaf 8255332451))) (.fork (.fork (leaf 8255332403) (leaf 7718330419)) (.fork (leaf 16577896691) (leaf 16846332147))))) (.fork (.fork (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747)))) (.fork (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715))) (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 68727329415269) (leaf 68727329415253))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 64329148571733) (.fork (leaf 139104933028083) (leaf 136905641320677))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576181) (leaf 134706483732693)))) (.fork (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 2023543) (leaf 69826975260775))) (.fork (.fork (leaf 69826975260759) (leaf 69826975260727)) (.fork (leaf 65428660215863) (leaf 65428660084791))))) (.fork (.fork (.fork (.fork (leaf 140204444672243) (leaf 136905775538407)) (.fork (leaf 136905775538391) (leaf 140204310421735))) (.fork (.fork (leaf 140204310421719) (leaf 141303956300009)) (.fork (leaf 141303956299993) (leaf 141303956299961)))) (.fork (.fork (.fork (leaf 141303956185305) (leaf 141303956054201)) (.fork (leaf 9187586568371679461560) (leaf 2056315))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068411)) (.fork (leaf 69827243696235) (leaf 69827243696219))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69827243696187) (.fork (leaf 67627683504187) (leaf 139105067229419))) (.fork (.fork (leaf 139105067229371) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 138005018665147)))) (.fork (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (leaf 141304224653533))))) (.fork (.fork (.fork (.fork (leaf 141304224653501) (leaf 9335178535360133824700)) (.fork (leaf 2089087) (leaf 115457138711704186634747966))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 141304358985967)))) (.fork (.fork (.fork (leaf 141304358953199) (leaf 141304358887647)) (.fork (leaf 141304358887615) (leaf 141304358756543))) (.fork (.fork (leaf 9408965512754617893054) (leaf 2105473)) (.fork (leaf 70927023841393) (leaf 70927023841377))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023841345) (.fork (leaf 70927023743073) (leaf 70927023743041))) (.fork (.fork (leaf 70927023611969) (leaf 70926889525345)) (.fork (leaf 70926889525313) (leaf 70926889394241)))) (.fork (.fork (.fork (leaf 70926084087873) (leaf 141304359002361)) (.fork (leaf 141304358969585) (leaf 141304358969569))) (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141303956250849) (leaf 9482770506746634698944))))) (.fork (.fork (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139))) (.fork (.fork (leaf 3252619) (leaf 3416479)) (.fork (leaf 3482023) (leaf 3547567)))) (.fork (.fork (.fork (leaf 3178765) (leaf 3211535)) (.fork (leaf 3244303) (leaf 3326223))) (.fork (.fork (leaf 3457297) (leaf 3277079)) (.fork (leaf 3326231) (leaf 3424537))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3522841) (.fork (leaf 3244315) (leaf 3326235))) (.fork (.fork (leaf 3522847) (leaf 3211559)) (.fork (leaf 3227943) (leaf 3326247)))) (.fork (.fork (.fork (leaf 3195179) (leaf 3244331)) (.fork (leaf 3391789) (leaf 3457325))) (.fork (.fork (leaf 3359023) (leaf 3408175)) (.fork (leaf 3522863) (leaf 3359031))))) (.fork (.fork (.fork (.fork (leaf 3408183) (leaf 3424567)) (.fork (leaf 3359035) (leaf 3391803))) (.fork (.fork (leaf 3440955) (leaf 3522875)) (.fork (leaf 3350935) (leaf 3375425)))) (.fork (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (leaf 3506497))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3211591) (leaf 3227975))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3260743) (.fork (leaf 3293511) (leaf 3342663))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3342667) (leaf 3391829)))) (.fork (.fork (.fork (leaf 3178845) (leaf 3211615)) (.fork (leaf 3244383) (leaf 3277151))) (.fork (.fork (leaf 3318163) (leaf 3342687)) (.fork (leaf 3375457) (leaf 3408225))))) (.fork (.fork (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3539297) (leaf 3391845))) (.fork (.fork (leaf 3424613) (leaf 3178857)) (.fork (leaf 3309929) (leaf 3211631)))) (.fork (.fork (.fork (leaf 3260783) (leaf 3285391)) (.fork (leaf 3342703) (leaf 3408241))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3539313) (leaf 3252619))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3449251) (.fork (leaf 3187075) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021)))) (.fork (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (leaf 3473791))))) (.fork (.fork (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (leaf 1138823))) (.fork (.fork (leaf 10201653272) (leaf 10469212167)) (.fork (leaf 10470088732) (leaf 10603446279)))) (.fork (.fork (.fork (leaf 10604306462) (leaf 11275395112)) (.fork (leaf 11543830572) (leaf 11678048302))) (.fork (.fork (leaf 12214919222) (leaf 12483354682)) (.fork (leaf 14228185172) (leaf 15033171975))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15033491552) (.fork (leaf 15301927012) (leaf 16107233392))) (.fork (.fork (leaf 16912539772) (leaf 17046757502)) (.fork (leaf 10201686040) (leaf 10469212171)))) (.fork (.fork (.fork (leaf 10470121500) (leaf 10604339230)) (.fork (leaf 11275427880) (leaf 11543863340))) (.fork (.fork (leaf 11678081070) (leaf 12214951990)) (.fork (leaf 12483387450) (leaf 14228217940))))) (.fork (.fork (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 15301959780))) (.fork (.fork (leaf 16107266160) (leaf 16912572540)) (.fork (leaf 17046790270) (leaf 83572547584016)))) (.fork (.fork (.fork (leaf 85771570872336) (leaf 86871082516496)) (.fork (leaf 92368640737296) (leaf 95667175669776))) (.fork (.fork (leaf 100065222246416) (leaf 102264245534736)) (.fork (leaf 116557896908816) (leaf 123154966773776))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131951059927056) (.fork (leaf 138548129792016) (leaf 139647641436176))) (.fork (.fork (leaf 85772107743256) (leaf 86871619387416)) (.fork (leaf 92369177608216) (leaf 94568200896536)))) (.fork (.fork (.fork (leaf 95667712540696) (leaf 102264782405656)) (.fork (leaf 123155503644696) (leaf 131951596797976))) (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 86871887822876) (leaf 92369446043676))))) (.fork (.fork (.fork (.fork (leaf 94568469331996) (leaf 95667980976156)) (.fork (leaf 100066027552796) (leaf 102265050841116))) (.fork (.fork (leaf 10469629980) (leaf 13892812828)) (.fork (leaf 116558702215196) (leaf 123155772080156)))) (.fork (.fork (.fork (leaf 125354795368476) (leaf 131951865233436)) (.fork (leaf 138548935098396) (leaf 139648446742556))) (.fork (.fork (leaf 92369580261406) (leaf 94568603549726)) (.fork (leaf 95668115193886) (leaf 100066161770526))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 102265185058846) (.fork (leaf 10603847710) (leaf 116558836432926))) (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 131951999451166) (leaf 138549069316126)))) (.fork (.fork (.fork (leaf 139648580960286) (leaf 94569274638376)) (.fork (leaf 95668786282536) (leaf 100066832859176))) (.fork (.fork (leaf 102265856147496) (leaf 13892911144)) (.fork (leaf 116559507521576) (leaf 123156577386536))))) (.fork (.fork (.fork (.fork (leaf 125355600674856) (leaf 131952670539816)) (.fork (leaf 138549740404776) (leaf 139649252048936))) (.fork (.fork (leaf 100067101294636) (leaf 102266124582956)) (.fork (leaf 123156845821996) (leaf 125355869110316)))) (.fork (.fork (.fork (leaf 131952938975276) (leaf 138550008840236)) (.fork (leaf 100067235512366) (leaf 116559910174766))) (.fork (.fork (leaf 123156980039726) (leaf 125356003328046)) (.fork (leaf 131953073193006) (leaf 138550143057966))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139649654702126) (.fork (leaf 102266795671606) (leaf 116560447045686))) (.fork (.fork (leaf 123157516910646) (leaf 125356540198966)) (.fork (leaf 131953610063926) (leaf 138550679928886)))) (.fork (.fork (.fork (leaf 139650191573046) (leaf 116560715481146)) (.fork (leaf 123157785346106) (leaf 125356808634426))) (.fork (.fork (leaf 131953878499386) (leaf 138550948364346)) (.fork (leaf 139650460008506) (leaf 15033172047))))) (.fork (.fork (.fork (.fork (leaf 16107823216) (leaf 17046683727)) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (.fork (leaf 131955623329876) (leaf 139652204838996)) (.fork (leaf 125359358771296) (leaf 131956428636256)))) (.fork (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 131956697071716) (leaf 138553766936676))) (.fork (.fork (leaf 139653278580836) (leaf 138554572243056)) (.fork (leaf 139654083887216) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)),⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.sepC 3 (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 21, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))⟩,⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩,⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 5, 15] (by decide))⟩,⟨(m.upC 7 1 [6, 3, 15] (by decide)),(m.upC 7 1 [6, 15, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)),(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 15, 43] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩,⟨(m.upC 11 1 [9, 15, 3] (by decide)),(m.upC 11 1 [9, 3, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 6, 46] (by decide)),(m.upC 14 1 [15, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 6] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [12, 6, 46] (by decide)),⟨(m.upC 14 1 [10, 6, 30] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)),(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))⟩⟩,⟨⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 17, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.upC 19 1 [17, 23, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 3, 51] (by decide)),(m.upC 19 1 [23, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [23, 29, 53] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 0 [23, 20, 18] (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩,⟨(m.upC 22 0 [23, 18, 54] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 22 1 [23, 20, 30] (by decide)),⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 18, 30] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [23, 30, 6] (by decide))⟩,⟨(m.upC 22 1 [23, 30, 54] (by decide)),(m.upC 22 1 [20, 18, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 30, 6] (by decide)),(m.upC 22 1 [20, 30, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.upC 22 1 [18, 30, 54] (by decide))⟩,⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 25 1 [24, 29, 9] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩,⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 31, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 28 1 [29, 30, 12] (by decide)),(m.upC 28 1 [29, 30, 60] (by decide))⟩,⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [29, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩,⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 26] (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 30 0 [31, 26, 22] (by decide)),⟨(m.upC 30 0 [31, 26, 14] (by decide)),(m.upC 30 0 [31, 26, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)),(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)),(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [42, 2] (by decide)),⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)),⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 39] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩,⟨(m.upC 47 0 [46, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 43, 63] (by decide)),(m.upC 47 1 [45, 43, 63] (by decide))⟩,⟨(m.upC 47 1 [43, 39, 63] (by decide)),(m.upC 47 1 [43, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.sepC 48 (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [48, 54, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [54, 53, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 51, 63] (by decide)),(m.upC 55 1 [54, 63, 39] (by decide))⟩,⟨(m.upC 55 1 [54, 63, 23] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.upC 55 1 [53, 63, 23] (by decide))⟩,⟨(m.upC 55 1 [51, 63, 39] (by decide)),(m.upC 55 1 [51, 63, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 59 1 [58, 63, 51] (by decide))⟩,⟨(m.upC 59 1 [58, 63, 43] (by decide)),(m.upC 59 1 [58, 63, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.upC 59 1 [63, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 60, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 62 1 [63, 58, 54] (by decide)),(m.upC 62 1 [63, 54, 46] (by decide))⟩,⟨(m.upC 62 1 [63, 54, 30] (by decide)),(m.upC 62 1 [63, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [62, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.upC 63 1 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 1 [59, 55, 47] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 0 (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 5 0 (by decide)),(m.bitC 6 1 (by decide))⟩,⟨(m.bitC 6 2 (by decide)),(m.bitC 6 5 (by decide))⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 10 3 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 11 5 (by decide)),⟨(m.bitC 12 2 (by decide)),(m.bitC 12 5 (by decide))⟩⟩,⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 18 1 (by decide))⟩,⟨(m.bitC 18 2 (by decide)),(m.bitC 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 20 1 (by decide)),(m.bitC 20 2 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 21 3 (by decide))⟩⟩,⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩,⟨(m.bitC 22 5 (by decide)),(m.bitC 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩,⟨⟨(m.bitC 28 2 (by decide)),(m.bitC 28 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩,⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 34 3 (by decide)),⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 45 0 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩⟩,⟨⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩,⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 47 5 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 51 0 (by decide))⟩,⟨(m.bitC 51 4 (by decide)),(m.bitC 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 54 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 54 5 (by decide)),(m.bitC 55 1 (by decide))⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.conC 8 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 13 0 (by decide))⟩,⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩,⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 2 1 47 0 (by decide)),⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 13 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 13 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩,⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 47 0 (by decide)),⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 13 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩,⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 7 0 55 0 (by decide)),⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 13 0 14 0 (by decide)),(m.pairC 13 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 13 0 21 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩,⟨(m.pairC 13 0 26 0 (by decide)),(m.pairC 13 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 38 0 (by decide)),(m.pairC 13 0 38 1 (by decide))⟩,⟨(m.pairC 13 0 41 0 (by decide)),(m.pairC 13 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 55 0 (by decide))⟩,⟨(m.pairC 13 0 61 0 (by decide)),(m.pairC 13 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 14 0 28 0 (by decide)),⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 21 0 (by decide))⟩,⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 28 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩,⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩,⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩,⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 22 0 62 0 (by decide)),⟨(m.pairC 26 0 28 0 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩,⟨(m.pairC 26 0 55 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩,⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩,⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,36243148801,37316890626,39464374275,43759341572,39464439813,43759407110,39464570887,43759538184,43759800329,151736094461963,310099059052556,327691245096973,362875617185806,433244361363471,327692318838800,362876690927633,362878838411282,433247582588947,59379802542102,332092513292311,340888606314520,464033908625434,340889143185435,464034445496348,393666775060509,464035519238174,94568470122527,367281180872736,376077273894945,499222576205858,376077810765859,499224186818596,57720213542,62015180839,62015639592,57718050857,62013018154,230917039886380,230919187501101,230917037920302,459649822396463,477242008440880,512426380529713,442056560644146,477244156055603,512428528144436,512430675628085,477242006474806,512426378563639,398961164933269543421546553,58794086458,63089053755,55033827388,63089512509,63086891070,34536232497912903700544,204530908565569,459650896138306,521224621297731,459650894303300,486039175204933,521223547293766,450852653797447,521227842523208,521223545458761,21745864779,25503961165,29798928463,21206896721,32174977212080062009426,208930563919955,477245766996052,490440443531349,543217001664598,477245765029975,490439906529368,472846644777049,490439904563290,543216462696539,208932176760924,208931637792861,490441517404254,490440978436191,481642737930336,34536448719079703908449,244119770468450,230925091967075,244119233466468,244119231500389,512434434576486,525629111111783,512434432610408,525628574109801,543222907768938,525628572143723,239722258862188,244120305373293,525630184984686,552018464051311,521231599505520,525629647851633,552019000922226,525629646016627,516831405510772,552017925083253,31947657334,33021399159,31409672312,31408623737,33021464698,31947067515,31945494652,33020809341,33019236478,26576785535,66311590016,67385331841,65774129282,65773604995,65772556420,67385397381,66311000198,66310475911,66309427336,67384742025,67384217738,67383169163,60941766796,60940718221,56645750926,302267762492004626020765839,274909317206160,274909316681873,257312835670162,556419732115603,547622564827284,547622564302997,547622563254422,556418656276631,538822176313496,538822175264921,538817880297626,279307900653723,279307900129436,279307899080861,261711418069150,261707123101855,560817778692256,547623101763745,547623101239458,560817241297059,560817240772772,279309511921829,274910926442662,279308974526631,279308974002344,279308972953769,270508584964266,556420268658859,556420267085996,560818314645677,560818313597102,552017925607599,552013630640304,18986355933254229854498149997875379,35421892403824187412662,2416744297419774144179768430775,162181069680248262223061613017412341949,2525699939344351588941450088639,25962752021863400147132925538177216,25962752079892577304352679485509826,27451673835331179581637,295005647204103767823323336,25962752021863695240977312612389070,23909610725211147210961,4026765523,6174249172,10469216469,36780085463,38390698201,40538181851,44833149149,4026896609,7248122083,11543089381,37853958375,38390829289,41612054763,45907022061,129757137703150,120959970414831,411265941475568,398071264547057,398071264022770,411265404080371,411265403556084,33650680691584670011637,31289353326164871090422,33650536567599693697271,33650680682787769553144,33650680691583862575353,394124871286943072905269498,33945864629959086248187,472847183614204,481643276636413,468448598135038,481643813507327,472846644646144,481642737668353,508035851194626,516831944216835,503637265715460,508035312226565,516831405248774,25962752060549764190503219527389448,2525699939344351588937154498825,25962752079897299832976133247766795,2476167837747515523381427867916,110874169613,86178107662,26714110299565811962128,220047817025446136090661137,37635807919851809476883,257527913381994995692802325,2079954478262363281442927644950,2079965361398734984301899256087,3109892780192054758674024435992,111947911450,110876397852,20203726429766389912307142815322402,295012141304800008190693667,114094936356,4209126706414113260082641113381,29856974723800339790458176694391078,473913975381508598435877159,2476177510334555939557612818728,2297839181240535331792960917801,295012731600610359648588075,2060145022143449308805405741356,2476152119350389026210031046958,2139382855178826834701491671343,2476177510334592010144664064304,2436553755900015486631912182065,116243075381,301056917940763964056211767,291385511383846930658562362,36750364204313750999356,461828554846805749273661758,278084965896596592349352256,19797493857452180284986300823703877,31288614639056880046407,291386101679666085457367369,126291426936989628764777006963582243148,102284235086,110874038607,301057360662582140735721809,26123706470962144219475,102284431700,3773395991840173693419877044565,696981374102783336584288512231770890441046,113021522263,2466273990020326973536880857433,696979375635865440794415236090395668844892,83086161844304760700203810415336296799,102285480289,3819501137640591715,301058098658518453699350885,2198811231504886504404969623911,27747218134252147839337,8600633083084024076584563507335534,2466236504464184582819367489904,470287788290532664729211250,470277161668759962972721524,67797605706495997883648211980384342392,301058836672367999631790457,3070244840157428127491185906042,278084965914610986563867003,85080896402656397139494066357909393791,102823268736,111948763521,301056475002715806500065667,102286004613,37192671763905632932231,111950074248,2525686644997600917302305558923,3783299521305122734857978089868,2139382855178826834700954407309,3525801946881099906468214346126,284130628156466261864092047,34536232493505190302099,2466248593722380715915632447892,297430878405763610013012373,1733320387077744297390018793878,696981374102783336584288512231770889916824,302266581756288516842918299,37192960000856571285918,37488324078818037895587,25151356598886822673028004585443748,244588337076039802588686110225809772967,30830530399284500837764638853992872,308312391481982579375968681,86177976746,301058836456188620449812908,3773395991840173693417729036717,115170382254,461828554846790351815905712,30992789678531565876414272769593777,479958604479581744309408180,70457359891139638563532955323616924087,110873776568,696982703006230821012279327862065770959289,25475914766627096899847914417197498,696982703574227489305465605738508566008251,3783299521304960605267365433789,114097164734,195868859424670205243167167,227305210955793596409876928,276871759909884336914338242,116242878915,30830530399284500837764638585557444,3763492480676610742045980365253,3783299521305122776637540635082,3783299521305122741453168021963,25962752021863695313052498836361676,253892933046530587658666959617190629837,102821302734,696979375635865440794415236090395400507856,36749283285420354081237,2080014525801965732134944946546010033033687,4288379048182891887775764713945,301058541308290038167605722,2466271570988042082564615311835,31289353326164871647708,32027223089113253712349,3169340499331282296842927215070,22717170344465971189690463112794592,3763492480381300654491941310946,25962752096817538850997489246409188,3179160593728676871368181158375,3179184782133911252293593731560,3763492480381408776077034000873,374776154674522877107835371,3109852885197285618142229107180,67798417171261757632956485501488140784,127895220370994013727906730510039206600894300590579,257527470516024240295743988,2476177510334501825987165655541,114094019062,113020539383,305885979634672033417990648,3793203032468739777818263032313,302259497341767517918794234,241814238730091270764696059,109799772668,461828554846790343225610749,3793203032468739777816115024382,2416716485041508486718147039743]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2288951884543537380193573126324804156119073252123954753302857704556382598591701350632109103098115328219768871757898383314718133641596191454775885302875783005057042658990019895393910438626776049255142768163594754228988781424267208891001861374708456627765719078169169711728304976070451548388571671888600497285754170103374373512420460373206238707850821608271450504532402383832393264759156477391905871456558386573958226716807333936989589758912739475555196738992296716491688272448388893058204822686511882169910567471797039858440815450544101428187359852391925047468459900701347159328541231165252841153223921139058145649985882071331016701333435823179766032959602539041952421715058472877751555245030673390712704403501955990852107469054797628251310171977893905052180384996751378643220769539960814398831918159498822131425455578297999138320940253461481070510318487756964945225955495195772366083114271557176457643666213621187040922475911578375735610123935948266768260089406678306991523760072000844815477394505465847185970553395111124554986407214808458305297820682606861385051983774310297921620438654570264132778214871873337042731830606119497306662772490952861492066663291190123625984541447299753114655650450927157216587249342845940042930474148820948838264273290110817396489423880153836190114124575042175168761801383659642693133491004541460652791558598746358301469605914584998060972854395008654495042934437373544649002774946100270949787988632473306820098845232922651539782920992122341036677705211644336350190624145354857729726924342918448901185591966262525920776471756018971542969209202239635195255998585249946262510206086723695979317449514505902608928121060176418182250099789972677680511896740228637822213537992742366203290017088222448222602467619835892191965556679839394877524755377733047923471188149454852024081505258895239068265394040558423957123990849501057141477152993920518827847747106027390013812825499759368888718648254236332368803148657290263191593792391394730711550437489991971072477993244625576697296491737317383942976964097542121945237732932679706185798580913598548982176385991182961982407248415353413812262285279714357712982905696930288297187761683126362613642902675721703277817764193093000505568013353538977585054350760471171954802457356775528830185512355733155680610917025627588529557767110142729066126640073715939849242460937041370266202519503391768103500582816704583254165150264401587808164884591891468885203486605660131667655360605328475535538490897818740059871575262427752996003548238699733365821991964641557251004885358879183954559879846764966319992001816400580054935169275545195299543764181038462079617430545786918288541512650717511095834680231432000734976902484818817172535694470696283424362409908470306959313942815583810934761497051557426761774188391446336746326791724328896957990351592604543631262510750493661500945985702439039967677758837324519526732732744362577753305986728333120441509443781228546485304234011645662918082914147173091535095544956617265161781595625306448462725571041194037561869967339722414580555660560935925398859417223262915316204939855589406837999249994236974289692252162814973472304378973400580807707530051104862516644998935196041799103514900853664958944231950118013976922517303861754657499879389732170671427572069284897513779816533489042888511009301691006630664998621981855504067639729520125245674312836153514087671789956348461097698328469846249917292239239138361552701335647528927899119446421677700688124755296207494285792332257676880198244000487532147530327427884110874642793889785274956279512867829442432540313743801305609795370347960997067473270950545631961813531409201461405998611761843584390652534588612841411640324596615707374404037156773005313469825676086837758130704503649866931018496063906095036983788681068765865204252735819451081094577179326687835855528184147163416297145001933848558446957657138624974973722657565513079541034081565198279957999071739178310179880238014041188910245496886400570742913450966625716701413674590346575741113051240912082952931589068447712712209356685272372665100881673380493992762371906912252459570765387124561608124731160382181857717161536079557897791818664072712132993590556530983961012124099958936082108165901043120967910229841324968512729721394671543339993700223738819599325789206577854782180286823026502316200407025733108498434)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [29856974723799011120428926998319617,37339633152170875228675,24583548243775866126092999677252106,25151356598887265412911167240442379,116241764877,295005647150034184015811086,3080149569840360739476367479311,3819512132756869651,34831632655246777520661,1328621887211119427156409596718410164474393,25475944477188039748974511996178970,696981373615926283982748220930853237166620,111949287965,3624823851101936661010415194654,297428516934256594264887840,696981374102783355927101626065837685215778,374784271350003903954096676,301057360662648111433388581,3793201823100090208032274453031,3466348180898822679940456747562,3783299521305122770042350178859,301057951030489675896197677,99063206446,224883225155995071631200815,29856974723800339718409370964759089,379620269776376397172642354,37192743583977506771510,37192743713720954688057,26043881735241000870702729293337160,85080896283817780883480220993607144009,696981374102783361978372380764608531010123,116241961549,85080734054267234404707669726008054358,6130718568842716715837144479154074700568412177562327126621,11240435898962770664658081603812447496119980640,218839925862963825540469345,23909826915584906826343,302267467254038449236808297,188614860271684261275112042,37487134778853996597868,2545476756236518946122540257902,33649779844097590301296,35420667275173707649650,26861378024972473799284,20284846164662158320711406885868151,1725642296463471030170213359362204005234672552574094945684502188593807,23909718829193849737873,696982702356688631741398027796764844823187,11285538356791257764309948971861605870817874584,37487062721259958669978,20284846158615905638880020959695517,220050178208687569570337438,19392043726113140500672379533660831,33059484033738884518561,257528946796050265823351466,23909772878986988360369,32321614270791040504499,37191986873674107359925,2297877871589778082503177015990,3763492480381300700669818606263,1065607155981816017762049164301030033289613099674047167,696970071039894946381681397786508253991616,270822406301289403860783809,696982703574187872805471228394173193687751,93912765731424776234510328389331880686629547807492,304672329250560597161808673,37191554706249824998179,34240472037204135482149,3793203037191682791817545257769,270826244341085788651361066,307094019379952799304160046,3773395996563116707419159270191,3763492480676610709047746138945,422945697620632844874624442236656308648775063980458432376400122842,11463966107086107829011298656320370109385217000,37486702611429177889770,682521272930399882597155921174116331865328462062294002,2297879079482201671667853497331,169496773109745734460018316939911959540,3763492480381246595901639005173,256319724765496208757953526,92816594847483712604384223844930572279827131241464,126335402411091955372443213367247051952879783940892048905361115025192002415416334172951551]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 4436644674474340593599295384986942361579347619614563841514360372818347603781081484134156286964006128357964067241178496368990154183053523584312547379975712306814894494059426187731122884382367575393023623553297920719566186710334615351280160380802841361010823272422950215731901451543260030802819767885024312750458294621944362984059306341192236294129122724689818965703152478370347752021010588748814948086446688984025320022521201951894667963591157973108486416423151716948590790404372998942665077446307542023256169484831786424724466755983264145211578127299494454202855864176490049673599377310576409128861964585103271675575787715815093510602506995491418269620798076009459389138923330904878801873835595277500920542034691604831101114780732873340219010099021904256627627604567716801258272222944718146425797547273545490514750297298303062524828452396760594782422721942437954743910766768687583948783269909869713239203043131300867604829830048132154902662578322863295891353137334723872997161334403070495815217134969924917502840813507983038041244983089458476717756276032637838152784371237417086383242076377831838553951857979269875631511943977035552031578667780922791545464105927888504172781770847114266748260250012901364941608181016197358949279865894320838660312581344538662978205130997295968178383930345200777622085626685796209153434352429640092642675123365125339756057558376056758593744511417365216388797736925218881080512635025006727663391454382272544597630432605445380476590040513695329875766812615510761425073671618927077268042631170010229161175109868100819341077128884383870743481700426745457149877441615778410288246788863445139911916725068589078032883753529437064716800066570077795427457087681428785511102531581520733371199974921249326075308266627999049310095191750276776477897752615384331075363467251928438718564550497782445778260917200252546544598476474986206276086717328780427716723571289749454825317713008204907615563628489919762662040262503433080953121228029952260070294471932154143304141775766942221816397276488949485548627177289753849591189471938148310642551446774962053136399580386714581867249721885456904318773376821182234113632009265825077754365288481198036880702686626692815262417765644581701454214848137861485720573859774498589191439184228440824475434240319679051351309055633450244990694708228756733079325941226497324528953947977779217136297328151329466094826329181484137452679656873143185140814437679665766939224992762403941268367827463317917815813493017711519730503319306811021130432972850033936544934792161072439444415236469738009295890909891475528777197049491227248493174900527981738821742593847806129315395897252867079396096168523075664361016320036682400397136087385873948765473679688333438260027350029010996549918957867861865344289604523701072968064469426410884512777434847962228051314622039168633757037427751530672750070250053877644707762326298707588002189029228648147555227282012662442653866300021229539474408735079679607430574853335131813354613380584677101865885511892638330132538064390734989481789566617052149951657115403520932390688305247759196027297385668779696758780950550205894796057675574153935530532574240198356188582425898287927651493843280462486)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [459410703171527897864082689,6302367047056782461874712898433026889355059328496463385860,10385851581424081578169382155883785,85080896402675740690495679971961869579,5709671416650001142840272022768066078206072078,374785156793719442012574992,2466254643221347166923028043025,2515763782460643874219018294547,2515764992124333251796575065364,2515764992124405309390612993301,2515784337298990773598057010454,2377115705658083118772002886935,2515784337298990650452754699545,2515784337298918592858716771610,2515783127635229215281160000795,2377133843235266624492458087708,301058983453555100071367965,278084522940441686430323999,2377115705658155273126285284640,2218658173032152608243228480801,2466258271770738283597288838435,2515764992124405432535915304228,2218641246004390461198912328997,2278072040624018564600384328998,2387030107042054009225672004905,2466254643222373994235138282795,3763492480381408751883483223341,30108185147923100734766,32173968282603196323119,32174472685761461818672,27451601799733551109425,34535655966782998517042,33945288098829181195571,34535439789602838222132,34535655962384952005941,31584104822205959607606,29517529023204852634935,29517817253581004346680,25385530408289024742713,31584104822205691008314,26861305980577678693691,33945288085635041662268,31436639013189729228093,285340291935891636538873151,360275537912893099765470528,340930363327552033328272705,442483380261475680100226370,336094069753274360757032259,355439244338615427194230084,355439244482730615270085957,423138205676134613663028550,20203726411630140552030784188192072,308303831273901293110203721,272040779628476411782600010,253902021312832249476519243,2317670402008572980256427611468,2773092083064675681564833224013,3109856503562975099229216085326,2476177509596668168808595821903,493256788495342665231177040,493257378863210619048629585,113023030610,105504937299,475123491568991181428036949,106578548054,107654649175,484794307758040261008233817,109799380314,109799249243,109798987100,282920816586768161509872989,282920816586768159362389342,282920816586768155604292959,282920816586783554941097312,282920816586768157751776609,282920816586768158288647522,282920816586801147127141731,282920816586768156141163876,2317699420803900954982858233190,2317687330660261093148757726567,2515777080644479486748745667944,2377127796244516895956285658473,2495970040015913402349822809450,34536232493501968684396,30255578934535570724205,34682797512225863112046,4863988760683451761,4863953572553266548,25680714368654209062263,23319495072034088424826,25680678313468911031677,32470161148247404025215,20284796639806441709928708836300163,1267804147680352996499180033413,2416677798529620899475105158535,35420883269812655396233,37487135036140255417742,494465713594297782285440399,1723408403692193909041206793619,24795342688717003560344,291385954105665107338073498,443690829170483356947781023,2099742175634949512620741105057,2060145022143449308805405611426,2436534410725430145565474788772,3819512132756706726,2525695107773648276458404779431,2416739461273719756116578145704,4576066273292424618,1312287004127529658985087727291440072627630,34240472021809630516656,2317670402008627025684533745073,20447046011897116604632826269275571,34240327906621554660789,1742414542274605278140960888175974121739705,30831778316589461103425851427263932,270825064199759061132023230,17363723529121797792983532830594495,162185370066125326029101556459362981315,2525699944067294602927847085508,2387034944959824462117971301830,37192960029468036306376,167502525477800362327216208234809529803,27451007124446385706444,155537688445777277235920120474265064910,302267467019820483630142928,302267467019816075650635218,3070244848421623515705372251604,85080896313483610685307660605618066902,2416739461273719753907621893593,27156778182317086840283,268409573888093161519683037,10705582859377772678389526551765289321091700190,92085487222342264795765564327662313262997802456543,2060145022143431263619228374496,154209028139565681923057529752102639074,63810651965122397204138449283530167782,1049896470536797712518548264426,162184639830051325739460439622682809838,155536227646769579642156153874609477103,1703601363063627824642283935216,224883226236867782588110321,1388516236492808304883015699537800056411636,308312391481982578569745909,26714110365535969744375,166172485977601756558102564550025909754,308303831273901288814614011,20852704107498876407818934840202748,34978161647371867461117,2416739461273719729718365951486,2238410805652363463629657445887]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 147610267485250286002059212359746227973654813943685251256594132463255994948864852114559146552295866108870448333806699489733289238536917184971342411482801506625131207118348306863645124334143736121062523925841359219116669453609096409215564370540295174229703648990910679296050391954744071344313684920917578815542017428881373023263426234007630278483910702727635491876753363346430136613085293541190966078984497865088875079662937338456759162397956152064174303349267468180538137054340870420646745875018143568943340845978412129198177614816371863061076010997821072577362282972179393285979266419722431604684256533365056804686491768461915132485301564711701309218168205268417801801642236837012897384199971463730009479913077352036317614808953678335153694710458668022815638810698650901156470378744022096171652781386124691346337698989327149011542027428498148407493652211878907937839020832744498432706869737426794548186980987843937360084212192563728206391134494850150722697482019965179453527727347202794127582365487475214871072627920942350626198439218645630263847931926395416894626444027435526633053453679689161334479701431478211386158564428659253706159989427538984224868501648781137734885068935854161282773833918358349319350846564478973431454622617565257305044387496687946709998043304013279363696752785668934909058569780836233578305497508632671817183779240150567365087414660749043296028423150645895065385136192007059878491114947405402942987716644281937516370455278603289884395599834301433060366910914181311564470978466017010595004031691357439813297061142436180886376278904237390371336051190377855859948849091240578729702336462785957640162050017798226683015227626215192938348696155259768820184548404554365930337487036996238405327529061887207704243906860123788630920818555523530343359406281392355288784912617521136801338130526914990162322024496249987767397277166639899927834504830209989604021981675234576587847967709222686703577520331826577744923836818862081357379259833082207583568252794488360935069415752139068337807492570383855390532025039149618267589832260097243071889308457168360535336833247838564403897778139841293602846291261163332331892457956326131668829241957530114192551260368772925951537712940247489182601512146030938424839315710321706689905106577483168475256760217053332253012824516191970819595722576715835551951649353814291221103340134946024802228803441906984989827390533842867980486889196853143339654031276238672487563099453257173718116395739776468457508345123751334184512363937894630217971690067469350688107721175090301227707340904001630880365130595276809909562894953683839608090463099762875651592237250313134034940627035478007713832809435330447527322363927067279375123723117464966667207248395347777551939945579785020232141432654145910230887686390274920334882680147125696796397588994925094332071875105478627846216791750700268522563407862060900134181592320699659355410436121155938819367194133707429088178724415178507316051349809077160200608010612759296237614090337378447935504343045465238350323113399115040260085024967735067480786793147991313490210559491668633320058555269778156787892001248769735447683715521216676586986349568193037399169120523201471803095536465279398319494668993405090883486176154901665701446013489579191184572894844491705276565165989919927694972736982305203174687013049003758583611289875024288422827308294646759904140894055532117234389468971172060523865114057121147359523927139876095315655894914497395034064)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [220045750990096677353297422,411048357058066173695497797,270826835087190140470203979,290175256011325970941253197,11107099725437737976165628399232131088874608272,165508926764035427104408342428803536731,696981374102783355927101626065837685741490,308312391481967185406957491,166172485670591416561234960056685762486,769331914879523603775942755673372231944248066025854906,218840368692951995351570364,2545509405499051036976123713470,297428516934256593191147456,34388838702500582397889,304684285551311819914483650,443691420259010822885676995,295009337021220287104063429,3763492480381300674281539540936,3109858921414632362678089488329,18662045389796670932001409809127370,158193547863025361476930837198251366349,37045314008291889780687,2238421686427551918456736683984,295012731672674566862411729,2297893588806168727225953851346,2159163297520647770226830481364,144902403591351316127886677234905126869,15172846946064592977805315045988312,36455018197933184128986,34831632655242214119388,32764840562511371802590,297428959638095568348846049,2218613433034261641730739705826,295010370201167567220512741,696979375635865440794415236090394057906151,3783299521305176813237878626280,227305653569584767202826220,290166990302589735440488429,25680714168521618855919,2347411190672011249859039205360,17363723536375647930634081269585905,14929656121781454110424799922886644,33208084954392925542390,2476146074573644942872926820343,37192905966481298561017,2416720116099134423836301367290,2297859734160186512993977931771,30992789678531565876414268742539260,158193547872934925977445975184945059837,3783299521304960611864435202046,94766929919]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 47202329078281280036128798774229880182573596773168494575251289015293299724692719671067914267680396894731447195472553928427733591464053997944732527455447176871179650500474440128238416245153939839247991683949790137518178148043075228010303490648595573537893743157870924922577870991457794760509858141625145265993628802661547417133948694261638108063400722209170817843470903941095608801847919133433616733812868712865452181178508363061470278855832366560916103943153132716406776204182946308002842763227358487341573577764719221481464903780523124080740943428088398465531223786917503042144922684248725905167452201363637566178918116758185974458984128225939902805534030919021810732170739211111024210293313159069464298292008304414354151208094711646318076599342078331530895940544004549668592649580379067532646024132047797074088528146762920611205796411487013616000744007721534410713073748579238420102146314002895352350514700670529854046896011873518356235259220826493605944118253685983457438311655662182701388822005947024595397390607546492054257230207539566211669732439687810188460205687641332196257851661094746817035274031749399478691897032182847034733847783944495554286407156301828432308400025482542640747135999189245316050841625616699001295343869209226056839728333022610047521356688455723373190345668311166000565709324186073951011880239544490918853488394050884513826967303795222340581771405001255504133153147998798674149458517720699054529878055163579398327412112091479993201606748396271103047954957043197449991852979076398504886933155789491015307527665739490909542110057666110345105750585040431607150250364008079945146601168926064050382095107448867521458220969469652233193604369792690408349322425021411430342553370691629020416701543221136359042401926702457323769385804691142943826471076415424055072429562162166782360770763799056695632132460182391485359883707988484975115082972725061233554748880874894341264125710364087368242119945776618752630864380209905429863187851872985278585890288548799091956054014495568799703384018971727262037981941433904177711376916781262389270493243618246476700191264982358932543133187366625493904925705134613130582541973470844669138464691669058036439209114467049694394236908589639785811355121160345307933689475539761914136821920324159753963605105531942997559260297489054163092280968359033903069908329088179247454241777220408132627528598076330167882582574927046645667462949856605074227099488230873710975693658333889622600876963777687187578639380051842146338234094613942993305390950783921429558240043365315955734857592498543476935172417298481956616704894414383384875980861875910785636383276820961055081054538465378562774170714888589929833697392741800188151635571358877071253686995847268404874912155127024364697539198792563728779021476322507904015475564701909041254761257010525937753507973695437368863938437616828929748403007319474853702089105940350751367607727752405769494881247261638064844795279826883225362562236758289398519857964664844157250826141141595627398323328561105002857348176833797556363196236794)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2297896001934774965064701188099,2287990063768852693607158781956,301058541308287839143499782,34093618750726335109129,207960034568794951560468490,188614860848215382859585547,4143813095423580172,20284687688992545070144558971295757,273244834714925284021344271,301057360770741099560048656,388084079850297963568535571,85080734004727866412416634278225385493,37634727000958949562393,165508926764074110221590550971465734176,20040902584573217726409714872490021,2278081712620871291992487630886,2466267943767591010989392140328,261155133526676654541412394,20203587747832137356028714482014251,769331914879523603775942755679416861042321211899385901,34241282748907394603055,696982703330798934589699265315005591984176,1383073708244919693518825412260563230988340,2377133843235320667687986534453,85080895838114635599865756829499791415,270822407868612443466766392,25962752096817538851015077942564922,301058836456188616423282747,295010812923025336249751612,270830820106540948193810494,3763491271455481086042254514245,301056326780088714058274891,2387036148129485328603557599308,2515764992124333247398260119630,25962752060549764298615998326020176,1604558906218305766707298179154,2060145022143431281212756727891,23909790886787887798356,2387032521352242679496432883800,2416735833167915194939288623193,1355848464654430051045276923774328571304028,9991866436278837767995297776654282891295856734,262368634679266714182948959,2476167837747515523384649160800,301058097577487400984385634,116986019511631773278714811225905174628,95841982565,155537363828188413600327572470822213735,2476149696628070683185024571497,2476169039441184532649277724779,302264220284781517201021036,25962742176372263129407868882032755,37487819466748268157048,1742394604828461926028754881976698865064057,37488107906035924113532,29856974740725743968868964479965312,2466258269556318346819215956098,165508034337998357992674528516778104966,302267762492004611255801991,26714002272539253151881,85080490189924980418096507144166086794,213351479155266679680882796648219744401,20203666995343958978912835674708114,374785747035484401603123348,295005647204103770776639637,36749301299813494134937,257528356446190115056556186,20609275568500769161980270103894172,3070196483124643542324197759135,34978125583382422362274,34388009943404070901934,2387025270895963620950886193329,270822407382285270320552114,270830672082147016885278899,252571494337873805696005995373471340724,2069065681615862216261681204171474283141301,287758586387072645086877880,165506411566984833351370309643929524412,228514579497248394639710397,2268149173217337386396398393536,2297839181240535331791886784705,37192869922289237235909,33797822254624552360135,276871759909884328860096712,273244834714931881091111113,25962752021863400093087526422354123,2515784337298918586261647005900,227305210955813386277001421,37192960029470452226255,290177469963009358474123472,29518339688731844581588,37635645810052944599253,35421856282648058960086,31436639006588096059611,2387032527107626828289685723358,36750039923142027221218,35569556421802632583395,1604558904890050121407663053028,442483380261466868974721253,459410703171512495842433254,295004614078322860752017639,20203726411625418347706094336219368,272040041236183747312163049,459410555597559907776633066,301055737187024657055357163,264782796915679820830972140,29856964834787577992600495460948207,10304553583165017636569135665092848,20284578701906152033814639065143538,9087618921352024811390322480584948,162181069650517147179861609111366801654,85080896363065285472934564519535352055,85080896432395979681468193672747456760,253907698650631607918955630976775788793,83085512698250258351621328679371315450,166173297363152648434486575964558792956,11107110617132178985172921621992952200954779901,85080733846238899944036504130804291846,15612209517943605191394862202922440310777485578,718439504150714070632344320048903718878005868240967950,37045548195469024041242,20203577843105996864890802501654813,211586961295173613380835617,276871612173775768615229731,19797493857452180447151076344535339,220047522994438063445121325,226095842306254599969642798,2505820363018980637599341615407,2228535088418015971499210840369,165508683404873060615665811981295556914,691534862065506381993547226121776928299321,37488324114002409986366,165504139639996363151761309276721518913,461847149182795861154797891,165507709779868097517980824092900464967,1355827192138164516632391992363336887834952,297428959638095568348944714,295005056854228226041059659,16552139934422512410727821809162572,2139382856949714265776266058062,696982698705854903083654755735878830332239,3070244840157428127491186432336,304676758108457352205048148,2515784337299044816793585457493,10385851542738602978499239236573553,305894244640800547561445747,290169648056909019190172021,34536502762275232356726,307102578525087812459993465,35420883443539787684221,1822460533715320677875035838846,374785747035486605189781888,461828554846755158048348546,307102431437614166920010117,1328615239042711351136616988286623524198792,1822466577016127052733388953993,144236167139355567821764193569286789516,2525695107773648283055474547085,2525695110135119790055116446094,680641838234351290371258073467804696746383,3783299521305050719057461844369,25975898278440523241875,1842265156787323341012868405652,3783298310312817347042902776214,285340734711847580704872855,11463802742967040094421943772211843445182831002,3763492480381246611295070230939,3763488851832612105955277445532,379621450331966117467986333,2387025266911683102404143880606,276871169560024181851691423,305885389230764286928853409,165508034357877941549259241934612732322,295005647258153567937763747,25962752096817538851017276697385380,270826097595949486737201574,22433835080338885351848,290166990302589733560687017,1355837825961972323916392433655598902286762,2515714207646557479394593348012,37486918810581583501743,290167877601823504884570544,23319422911065019685298,307094019776269566512961972,116070898748993955215153590,291385954105731089848113593,3773394791769709966293831424447,19960089892662723320120210279307714,85080734143406172115689785660422920645,85080896432393562271902303833058974152,11285538356126643766398147631945992729415752138,165508845664166816708965192033545099724,11106936357995843779677305045549503365270870480,5709682299035464655925693369731698959655410143,66505283028040727906855855776673368771733427722721,275666523384999464892766691,2416716485631804297076852038116,256315298033421641660537317,165507466272087639893478888389913483750,276871169560024183193868775,162184639830051325739460424228714715624,11107110618461406980922775989652666615847590379,85075865770817532749033080858889460205,1604558905332862066562939361774,10304583293725960377582953639680497,1792746345847420716211414243826,2466271563903627561574280108532,220051213172135061398166006,253902021709162212166834679,307093872184388361979369977,5149955419767916506424799856095416357779821281497661758483320478571007]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 101871907164611875744093608558895529990861235533841879670088391114211094671033249347643578484989227038058322569657918186938053042107300431327379896650971121998887747923809967947297827231938881377908078024590796219234743804766382894032546166058613806244676406500588821797742367412926572774453671783791070819902988158656547629218226022165035366338758591996028151958975861060456666589435990238118983870239448834022672620325469628809270243746680026100324841280047325913875343419366529017521746317508656036433362620639605639142069435772518360532188255095628681597487777070804741200752439612720165892930892247744249808612723505136225600464933172545254794277102034597483021764318114272895784931471708202249669245705949118374506061367251241551442282885234048811578137086502031114020299706574524205297997824328504509182413993992271860683217311610725208171128075556976172182977098748466280930160780458158137130055623974974013140896863142184303791355608802788777940019410479395612055640244835419573348302671371145652431712564189397034384262619303394325981434590727173268689490085385184615287059459206044190690965370052217362838547567876575669599407274183841850382160340366058845343291587510465559536391592499346139658932327581317920614121509501770912463138693262817343248285101340414101909465012175758543526818511731588107261605078775521712967984513654631886680284120951917335576025751757552054906936046321968554742003995892456697039910654582810522121402927328317292384254592936832413926398852157305670428860622622821946360054156040208079792153740333953945230829698328011750113527587593342951372049084693956121855636856237247137893204828382977007656414451020078384520985079273383047805254042145862880691904810357177594446790669361757163690152358993747872741115966268457720353290963699310646522593758971651171055838548631767945741335167745811794668793933147358115968852226416325259407114135134162301863003595921856077137163007911586803965756708570561029361776317056238483621571810638204374586788708318869523208211720001041545322804202011388258043359881825925343694142314364978131601518980623684565440447371242965907680345363013581378274594936353034543870506450657965537334424432572444706488572330383746104961081078488283455595563742111424314420701032605920481710683108793437181108561429209337737519335971249144015420815561156910926961394434829649506942892229438149067982765843162342048035708302332132664838811821237379617935898006108977594764943297677801294771615429630648893029853550883873077568568403785094217289839720906622534879561039482028098398610035752796658923839880083837111410960039834528779411060656118190668437240664322579308542336149093715314214203163005893781519176062974375446389516876951746996890060567755787415538379013939096233153245560914034437192963724863437248664946320712778720809503086662640872838527225984063866231729187289579895726719497563777689952455894645706608766991141343715840570569862105173955649697134870507854913261338719837160249347832017738381715879636344511825697304674072475613309391037431226277171153375461127677044375927518476889992596601931977342448070249055487447853895881072013069174253686732878376152609872070008501151598988658635014947965778741867514463852579487530534437744476470706600554389998991270454749929092170835557156942055561697738501209907744998377205690840398336108699092761504290231509965397902692990420858083550531765343802486954299559236064097556462885379118507938945671270066234420785056467971745853089491016760407221018503244439152749142111779971563154758424430770404720303999046771746982145091906176628388661687033508461902570927858906033639491831370290094276131326958029460992310533168295956082068991955888891062836469378958932828868470655651376490960356517414596441451490108547830562984326051627409855056160679905067454)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [203120790380200595991828996,10304583310648117730904779124873734,3783299521305122741461758974475,295010370147117773816502797,191033303629931729860303375,2218579583702166693220635777552,1109328481019049873395005069844,28042221911050895464982,10705642750403578650400452227840187322659117591,3852657999701982128428621634072,3852658010328423739553097849370,103688871290144790111308341024348051996,849415245194553544443146553105021904558621,268409573870058940658457119,295009779797226828402891297,19797493857452180357076884233919015,295005647258153567938288173,227304768017763045266856503,2476177510334664025948669975096,18093989320935847619412965905242681,28558900526089675608296524681812539,25962752079892577376419072032873020,10750255137812723085256547275288498711611447871,32765309057824266590785,270822407724497255390911047,290169057761098659410778697,1355847134452254599956523939087792321993298,191033302783254999914650195,2466273990020326920764349258324,1355839818587011521550787280887155052649048,1822460534305670535827316447833,2466271563903627561578576091738,2466271563903627561579649997403,31732093114755835894456,2416724952245188803124070226618,3549170796561996476,302264220284781517737892541,11463960660574070126196870591924442084406074046,3070215825937757376390993779392,26861594019615182002882,31879288760580645821126,26861305789239030291143,31436620943808122165961,257528946742000473761553098,2416677798529620899475105618636,1176138163172606514515561674210208541186765,81122975795697821952871423324209090400547175799502,1001911597629351625514011511204796125027026,31436566948994058132182,696981374102753636903678039636835883293400,28558900509164714169720502517013218,2297839180797813474023931681507,11107039803834819688936400511570831315003382502,696981374102753636903678039636835883817739,308312833789489383155112757,90989450153756107446436385776394191910521155754806,183777977266366529196006199,304676020545159097721559864,90989450131978035963426976500586191541349297036089,1822452069758609631605758139194,270820635972375050818722621,33059303885337755949887,3763492480381408787072150281025,257527913670236370182445890,16949807849846022768095921605087410016044849990,1034566075889628501795970673167860230921035,1018245151160466645008904729610899029891916,2248670961509874850176664857702510758206293,2074446389646354356883417058697445433940824,1339498958034477301999706242413053505903449,20203142049525213603399820840278875,18499667235662476670417514005666652,20203617472900190184652652403366751,1355801935913749249982271224376230893460321,417989495990380429117905330012802837698463936364033134108882115507,162180745131963487867132470525824998329,422944693063666845654731458938062029629865125206860681947485445066,1328582670035711827268359645636050702703563,3464762925577558799603560111626048665004287834417746248049941237603301,3464762925577558799603560111615156970401128520447442905215959449869307,304676167740719142908238845,188614860271737044275698686,20609305291152742067477156274772991]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 6978744805485550518177852988168927626115110009417974031007227141585217050033116861534588853863944191543717834515224820584745164868475061108149639199796553599668141497980584193054785648151909575052557270126835391676007245949442863533514126215272521666255541365294911630699113988287915507688558893329814603143607411440447952830488928327454558493998313031875286842920937797359219589341493718084006369093331037338956224221726759901340897441709855267982558468603253490756615177523849694867961288585230403545398816501005377247880273859662240636451718004750009546349057931701920233122457402448791415368233933201833389455541945533416406135448331232061745891620569579082735952221217913670422485181355214214235895344706000866704257388588502092658978368167087978310316087131145547464716056136838305119613709316544608896432446692330405159712703316630008270070083286970411357157578038472756849222678346023732965731145339877969823584081234154040622946876211157465716195612651001323059342190689762282677825107067290690235287058706339380975936865878611839392901881717738185373910349747764589064949300861162945678674727300310235804759074640197396041059308529043511020903434443214151314078188316140628987293817060318687958209072152988783814678814640214624589852331995172160376058914355517074440176910763565798257601874926085102386150866175913240771212990597773054467194980270812777064493220730685281448111066379276400305438837198781440972162716446703397611287964658682970629181634251823759728371132928883564197769308805011413890245575869765472259996422505934551886969215363953460714208132963825811304209503460447002198376731900273009158233025673627706650349034654939523933578282732151510262677017591000297988358949230556793585279264763437742185812202405494863866067664863315781773421712619895211592965623246865539335527819082085412721910230921652547242726046353508474695178598589373844448502257916369783847296605926004385342648411510969007051416620006754745475853294795637242826203884685605741365254832130423267603021733193848374289825785733536950821980590138117502512965790201363692326547022136792412963256773064690952220234317164284616223755351008346552268925180502622019535564288848822714623415556004154280290654355736478540536409239094489160250193857104711261212551481658475165787324576492100729408239128205216001596769853502821540651693900971454961094573533464884992589165185259951215143437303092700503653873799871611249220916632233892872571691932002601619662249566475716429178243419582008163059063928172871893405849190100943447900572173491601325140986030885947389284561903128407531100775043007217034066687801638455737785763031394536028268995284099653034049009849836656449026667563037699524236351878316517090344491480805476437264296049529366010834672210725132600993559041845723504192417182644525948365714184485072997040835259998146612804559001248912795067325490556525780849928833399725296722806949683857543926871076576293007400233915836272514506522609574813999389546367590677489104805938287163566182223748219232094365799928415907919689058894074272651463670307939028650257442870743717012243870842454268720797436737273898151873710489548412649598090521235721133939856572774651902032267090138241089524921849995120890105230390033310566081)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [299518190697216251018219099344149211664335948458463509058526518286,11330134404665263943788418934530526247193025554,19960307762851802840660115499064340,162180501713343728914594683305178569751,30992789678531565876379096182627352,1252388663348007665213530046465288491113498,252571494337888312805841401709893786652,4107749086650342432,16949949407313177134980525199586973067267415073,33059159596418252708901,257528356446190115055901736,19797810808792586675075819711536171,3773394782471596190024020073519,2248670961509706490331322045985120718822453,31436512846421143690294,264782796915679820830809143,2515714210007740720829415955512,11463960660571555107406017784791872625246608442,11463960660574475774388943625332921029431794747,11463960660573502218727968345152571561370065980,11463960660573988996558455985242746295400930365,37339525052583531093056,27747164064665387048001,272037974534283957713116226,308310325320560923475385411,295004613916182279050861636,1257880076069948437562737531973,2169098254481609867387779128390,162184477422205975480544065952685104199,3169263123504034425896656477256,165502922576560973547777325766571596874,15416433952269241792575318232865867,10385802025136883935279261779663948,10385831768339709429784969992772685,10304702158946406058651975116921934,10142413171556249846133802480868431,1355827191489117505794929107887029696207952,85080895838114635157125884663571356753,8118320681469101571987377024493221618966731858,83086648671663730686843616574586756179,83086648671663730686843616574586231892,696982702518977619131554366400334152899669,2466261898843615266239899638871,153549960592523462425418841,14686207776951201360234200389524571,10142324030199653918879105344379999,2466237717670549623838492695649,297428516934256595875503202,295005499630151183516179556,31879811224315297176702,3763488853160777663870545042563,90989360999756699705573059000629271403855879216260,769331914790119169174381879739657483242609060573224097,20203072711582468278980293652520102,3138931044100571780500984018766552178211934074235711265969,2074446389646354356883417058697445433941170,2268149173217337386396398951606,37192960029470453767352,57003604401506774526936707316375065249389517937849,297428074212398826846362817,15603942082168942729729018070098022416103957196912031537074618127757919161772449602781,28383405301008574915120367350205965369430409185790926230173660096699964659,718420867595856666042280543168457779468319930977623311,220047523444798024571559283,220049294332229100688907636,51629113479063984731323213813935784400603070618867659640282562,51628990855475472634185031734324440076644800125695086167989700,5443992924620544485572687458511435176779374250410280295884,116930836563863163521875233320965544457784815525325,2476177510334555939558418128334,20284608451157443080735869310475727,48213953221407130803283924911881382499792536737075920613809624,3464762921157400271098648003311321965499130453276041441057682981002727,51628990708807206526015882307493965153189804140411330365365736,1047163324379262855092723502286389800405513980195117703786352258426956287463424625954842877439]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 208299289238388673944181573985067193023431349910719764959018259245098491970688828621254057277691484105305269123283062880581512034745811867518642905609915890824055813404093025069714993868343278289283829150965673332280479175463823437003284060155024072443736805683777856482115308336375908325460695436522778800499722056292077834503646840879557686243340709530191126613510094564421688802390410251173756484866122860130192248096009027728127568452329635863970493158641380460856269817890027868775964916784025195713433576822059618229919847477468181251437862242874778812186271791574938940715685004221459080774539367862230522098546719971611321280552777181545694589356255402064200275512121086550085083827077937814163665238806406617423473639573177193777545365770832343309014892192267647324656466928751796270360419612583474701975660632445310015447530317518658835784103104855749319035060369920797762812465843101805935647804738421635406049766651934594722261339996699613498332861400735431123957643597236341283861180530441126527164969829305678942246362910252258278842771651004744503260571012476692881504362837890929895641922765000759961411705056605887191444687627110526817738096192182341962321210722048074372701997692168282437071883593242472231562890499983484499159067247853509577882455707105438947317423981700981543169284312359367094013526919220281953808269542048496517455697269503424756639852899805094996618673965633506495250414229471410810395672766067666884900451197480534565010916986277908201994090627024742398312239600446455460320451226661544805971705738748160053901745867654618037522180311730490708165877289214809736695374075131443663053692583852537466592066898704025376677796500170244959751906344038610057614481041079752076541640602017402613694768312836592216329351785884147513638167758050922432079500025257740712558042679120775066247106830862701066661675412469591154798965581844964408828004976500134922170511101532928405178613175503786762974664625668836831131780978650408866264554977982558949746214853851617647637570412997574439789046980768001855737749197341372798939676255486877749283225432267543754362490994563112869610896693106624791837753264672552486599316426032924998096162746752342939477556676382566023295137482669233858542678542981471113173698289545872392860260367487997093558471511125373516968150215583918472795502460447633110126466649644577770014928334249031955329425639505162853501224388076236243857212880464124291115727677788910611236046327465810013267921215524146435770399064390493845518587404319631342873970081257195301037904194997887998150393143926418183997173839284374685934507177727685824115706727308976519376700414816905848265313829914228283370845777793489660116740720268585807623480812903091893213172391146273273062992124324279309615541331209664767642030820051850990617075910954009663579648848664572789811587137945038327479460770024085309769919271520611122153369458984561333985218719853584899127256691650869408993101110381812484117218146468597108908775872350171371805739895203237559357857001082922362388561369489669223958454264417896869261337730011288165574633010616596937822288053997709950125161484139520572868183360314190557084635381269157261377198135445853429077183786806661881791710)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [270826244791447953365311091,2377064922360935000284109250166,1742405240761719575972997608223696420347673,6958447802918307437370203529830940570388995866,3654553748068741149434301128479,2357267556681259363555492339535,36749859820935689576274,11463938844615208295877524010504197138912517983,20852783346543937684947298684772193,308310325320560923475484514,93912587281905719690060119205151979521188440186737,1355839158841326757920278179044420945321842,154206675261193696308501428277889605503,51629113488064279776607595369403583144416305692453949007601544,51628990852498759620371669020662588039283650536420028384681878,1372178030014690700431265479841058195185564,422945295886124789724525259638689910961723116310792511569450114983,3525793483662492838916586086319,336095397918854265183117233,20447016290455841378974566117941171,295005647204103772118818755,295005056854223827994550213,51026388942210085172693096357405328706511184648613463975665614,232516856225855663686436764509449800678058921754735303236561987564015140610047]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2825445707481674043754066692180566405840544856893929491957891695015583713430924883378050872291399157276475362759248787213079527804179759324874467310257896115638223605875021447684040723371874816098294452072799085540418656602274804916399179110186310044977182861470783987121252595022215195632922439870358413814494949685627944397364682863356688920858938322678625948995314144576133699158129787929324368109795472864212615197006146928860063835294467835024686551400630986090639524595589283060520260623722569705854760239266537509523584496989408221019521214793221535288659934584483942136181641974477881756318478941712910495381562912633826173631371144130097601964093856664804834153849297710779566964069576760971625864828303297705064519415506554418768000572108097441461555138347155937426721589086342139774923556464919870122848007555391900831802866161836324971837930511261780976529839948734770487903016200824749060803425947269845144809048051502303712158928491445843126237586169469313882898129953496635671760749488758354706279607813242741290897041620538307910875842379745401127785914257177304856297431334450701542961689132116266382462803395068511171082782362461042333518838190386045165850350736138584309120951507145985216814163855023952579153891579218144275050593625366603589472802876537919259859180354803505588528661634984201596953477571064532336228982247522817570779602347157391391944833056724866467254708378551806502245034514175706838927452782225209215240396694226073989874392896700491393186841235546564305075377639585742789342125100239557323861536156083139542769110748807921141862925850007147039054603449130337715287999943955228641536099048120446885841009738941032635567569254713787038921774769025572574606667388968769689506493153525811587187064298156077531547760249052855802062472844289485508612598033683902607439999674316577749228390953832111782713610813912166189047276499648279709180843688098764699128251864319801987317210222767317185659813280485835346532712498492851122286395730300084718291357785273462113947975120988145771421138615693268892293969376002279192271434101259748967711554041355123725931228899480774204071560231184914831557334358689349465607572664654733049539428937911861239458858267942277907627217584361471238277404382029442871528973771092313030535880672980572890687343900292168462724647827968181369077410059130436745836212671993305267946525698725280420482221668312006153806009614897022314800052611246103464975330911035507087733640226763960164326503901785853661848392977741085837496301913299795530044179859506320772050795146936095599831797220067338034835313186700410966309730680112702738032699412572083237030546843420966586406322382893401056477866725397396080290760058992116346362454117076151104715103952854046566524374111185108036613529942653167737456656597242455531349810989693549954770048186934212817209034501024776329273713477138195719294880772556825400679946008073273444356518816815116480802556784914468108)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2297839181240535336194228264989,287752387290192793134276638,30911660040108546434440618560200735,92085487222346917742787921269103287144374472679459,3464767863899134277423310748548737657610054364716007145358795467530285,28383378341061908867907295852906590890824700817319168928985506662625189978,93912587281905716039196683613686057049788632670329,422944693088162829065759651158382596997786743093781564753886191756,224887063646023873126506657,769331914834720659571442987369813166493059324635390268,167502768866715606147261295601824964925,10214906550054618854015876314643568905031655743,422945295886136763443848643683869918544069094859380168175771328836,1361294975150035880075801749568467485204807,10348711021245802533441550739368024030883750218,718443523547847454392939032523293209455977810549940564,3070244840157410102094338924885,20203617472901961162155721067733334,264781025523790604961161560,252573927672395255930773308916311662937,20203132142376645977870483814490467,51628990708808668161506696361681813129950237372222615826866538,11106996247692827453605735308348815906540757360,422945697694222579927962326977026271416461211979235426291870998929,232516856225860600200231336752869804227167959315737811386013552924339838263705,15603942082168943322930126604314513374918142219743079307940702800931569833020452905414,422945697620492162918999778449474373871683090892561556175739298262,418008179391679282285618944176772365326922097952154462062516249052,139584736450467345087189571759532775771173993456097,10036511498106285177656150115571835994674962916,1047162827238336940297021757955393277824546322605645531304531819796418577642929556211054289407]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 488831550271259477492150619072710238687277863056047930885230609986696334549536019062833017441204121597206046673691175500037263830665799245970382860495835554705336653378067878743460101982914091557731346130921839446847485870866516444551497937229915530430133445762442846163417668226189823011686746322865306287574449039276137892946819074111577038094611973354674318798835097716654048875112902486559742152875221488946156711470845598890999346227525709884400797654911820614233495315368012188767944408732844909061644552062199264295540102028992526169326623450601510640670293622698688257508796830354651673007468317669459567550307541088145109458239526760341326926349401761536745790484363805384745646912229603802237407108898775948349175039835475073073191982518662820428640251566516736359489417326527888356070305750758745713859240160594792037141305633599106773038499477004127464828179943044575089130003032933223300614019454743649508590517741115625732548934845135949209800130984301561272117303294374413804397457482719072044614298770785059260066564824644708028140868847904570546515642817693119433534503027552812012462950089716349379151463193599646237130621564635449720961359239288295972941035774661470245222192421508150422687930836910686248134416200192483024879193268342659948152724146558956691893885928150194650711311380437674097191604786204327800206400833725757822695596535197111694160629206926093115325678222930927019276249738818511943994225953067560834983335142492208182812127691185593863905025176859205361935489732890238190011116774787813413665635302652767042616027256822233376047283707880108976080227387819197869446156020337515246290698067496862179065749757207616469661683573040697179984340387204505943469403660500313372655602790469541135679897428220153662505740026688414157079401029520963642687587219136832900598624219827048804835063813889169057500344674195422707838034184156348512420794071660069190633170890139662174371066066527787509696509745412783156157854742973497762050082653925614732664824650355619437947846659749913981244086044898374061402281336997238969536854829706716620782125083240923617186507667614754477686048860897309788553337190832192651832868412433124390602991026180900697783075200160403242345450023261372479147210312133481672431217612527145744030857291445908537866211183939475628606535838668105126533661691202434562329837408581108532619527649236741585169421756565722859327974658566657552099737465003644574957832831514989540291168400631365748996521526663824936084160218120102367949175379235993607032003276733525843261423157958411999655192041415919353560895739559431912253157821724513274386492279436527132404462316586995805253559096127104455630302544649330042345913998516592099444259405118552785511165933200596500498473359754455124120393053886532669180185147701284084650796215105923262639612199802111564851494410321585720334997825540144726895983763668141240987258438749503228479805)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [232516856225860609038513179820585590811183617083569134577404605362261038342713,232516303978293324231764362548588945261845734026145135181555366802621213844042,14273789204754343097091482047198771219476128333,273244834823031467629716071,1372180684819442497272825006425504413000306,169496772604629925786207571935115485836,28383418780979297216124330500954536274267832951704856070116732571394908840,1822459324789465032247671530228,1312271049172284393308785020851666335703800,11107028934738715258731196637523852561698661118,51628990852498395895271926831305528000024313884804783360844551,51629113479080063345663798087398018861385532002232706681152266,19797731541939723078021076520542987,257528946796050267701945101,51629113479081525159713015577183319985724793051955515236426513,2525695110135119783458046681874,257528356446190116398080787,256321348637542010306765588,1881894954818214500703236727576,2416730996874286876269943759641,2416739461273719729719708132123,422945496753236632372226224965280320563313014782938240600570209098,305894243776030252389770061,11240931392630226583014617804532694479972213584,20527650699663326245305792701801349,11106773020465798546465841885160424555548648334,3464771154908248895890152321666018660139106967270064457220347877270423,51026168358634633334956347769672242029285930727897529817375665,19311132028017264673595917295100865,29856974723800339592255804840256451,3783299521305122776650426033096,6302367029883692202884127766882986411152967196895762850767,11463938844615208295860598604668406704888488914,304676020473101509591966676,2387028896198043255503705383894,6253327191578092208843138645562324255540262077664829776863,1355847134452323934271311249106709118854113,3222097074687801117539147170217249267320576085751047383547413233804263,232516966694256885622337579077392411854864521866133511336132134783549533201385,760353545035100951766245146826224755362999401534333936,301056326834233094724363250,232516856266315339384704873587857640806973967266583222679732770626516823188479]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 49853676841865832450696677700116801874590451199330459743642485436986872000220383043455203414532977992972970206517725092776140170241573561586397832688578420600866344439289832420612060701590952036060083255556389157310327501709468930709544050414117463650152280131786746758977176201018881856022776556665318552636209887616413235357312203054985385883305575452263783325032191689159430780566242001986180704914857519499921985571393077025820382441385536398578243574076766904106759556553601829939068810097110155594050768682378363987720586201183721145429370860023871907198028728446167844916736101320988167461540515383214503171092020719255960479498378795742644437954421197382174919069874331164476008130115180198950746284715422397796485147124850614290472120038338856465094924176646306218307936331766555749743268518515589132917107168610021010583823584244784071359225570897148612887219201169291183039988517998761362822117384619275914767038083134344671808941480237377034447523692320325864054378440520507767966658217745410717079833465697065028478573299378199233975262190386988524416230921062917689941521129609105394348163562612805537779204579078528265800705363422711051039558137101348318047356542350243414061272470129795953566018502765751126498373471401737103362832255182369792049787410359891236940020450702017494042018168138980014621162610267521182958682287940556900914720256602180732909938032939695892108745742774780945998682414023634916756986650707205383687232658144705925649892344167646485941097810642166481203956083881650323808549328869042403793473454347665785542205787525393031730969803516877280038533924331877257188818971690336319188962238191539364112018312411456247154839352762907768861693608928592423317167510328122911273204854523213385934952300416746433984228166388900188114798311175003166658473724234705828612951859572549882535147294471843924153370214292209003599676847675590208642841172995137260924857911904968259458953071994854262547244862625536623218058178271693543955224563873077533289027424830743321188518661460357184265336009331973900689943178271757957210370826283211285698591257769118990659827618652011505085929195070364042700386528172184308520050177287729405517119565030008638692283078875569945117134978363471020717533855620271064800888675910079791471161529563076246571068268449675984692982721266729386988545722957974619921320609789864920425271750406605278881946200346837315248388524046253556536597594374699825660247365065409257765857879380449308237710855567663247492853132663094461650694565931374733909355402779827485667235284246140788347920613861384999073929225478540030534062001726579736041095772963100692453971513475492287900945126251878194568659058609087641374348156824292470558654041289642471063107403386335672479440376320332757351645594214867683079051948377361032655574603156374576543987767524937269761788029313278080363311284999370385141136368721849783142596546591521315724429482727835027863038229112120468880682272057088479224848135385204917968)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2069085615492261936584895036714422184584308,261154690966963866065609899,18421635229617928817938947511187146009670984880,2416677797201221114773438866624,6302367047422157871207438952512405281145080344224981722322,37339579102378276299988,2387025266911773189790659454176,20203716511732324155258355450127587,2139382854588404916955612620004,3060849019024059376371295059774826224162395156902553165368812450341246894758175979,25152703707364657795374641096369390,84416119897888222538150001747999335665,6302367029883870614294220755264390513156653470959474189554,93912587015087786359690023782430239680524364686579,301049243176385011509765365,167502525319324692124102191981284435202,83315585216069169057698629762692324073808698680580,92815524330035781249422473053043758935558740387077,680645825918269281786622906979010084644103,191033303774046917936162056,85080734143383199721626390246577939722,29856974723799454148540266781779212,2069065681615862216261681366424210197325071,1219710258334838891068355997659837873005842,2466271569954772120498770584854,769331912381578782083731710633201448366023846877078811,301050276248127125394171164,25962752021863400147115329056646431,31584104822205691110688,1355837161104743995511616365411849447810340,11107034389229203456468123961053301732621034792,18824057038719933631408865756587305,1383067065187886822435926114110423945848107,257528799168006098885649708,257527913670269359289574701,11106952691549455984723550106884958793809929519,85080734143383199721572292067951682864,1388518230497209830032462206716756895016241,11463960660573502218727965834756021093019821362,122303256102468868907311967960690468147,93912587015087786359789062612794836115222147507509,93912587015087786359789062612794836115222147507511,11463938844615208295860598604668378117586167096,11463960660574070126196868081527891616055829817,93912765731386893236541272195528364937917974324539,286549217377104904187684156,218840516320954349440083261,218839925862963826614215998,304677644146914148392281407,30107896884559181423936,37192960029470448067905,304684728561435147316405570,19148456740461411283093137723893059,275659882268902548737271108,34535439787401395217733,34535655960183509001542,290170534095339424681731399,19148337890964084968898972359730504,286543313914598158865671497,214004812880342056900109642,204332816153739643618993483,291386101679529702525379916,291377246161510411371685197,214005698558268964837664078,291386101247184138297812303,291386101787616093582271824,286550103253166006473729361,305886127100489819698898258,11463960660571555107406015274395322156896363859,211587256515142956725708116,247852817170000828301190485,188613828623330326076073302,11463960660573988996558453474846195827050685783,1753127427113978704673181803864,2466202654098675638393698657625,167502525477800362327216208232658150746,470295165979245865286640988,20203726411625418275619882931201373,37192960029468032148830,35421856179289668887905,37192905966481294402914,92816505388583994403276536028924425113750935053668,2387032524451079467081889883494,165508682969075851136628270221006611815,20446461617153553024876869512471912,154205377038411748858817700849389544809,19797483953931865911878680916665706,20203072701909733502237846671336811,34978161645170424456556,2495990595001978371716375029101,20447115340175244891023090726118766,270825063190952745406735728,11463960660570094763984435671738178518752568704,2466273990020272877568820815233,493264757777030476095956354,484802277039728071873013124,470295167276418912981230981,12657273489155673152846862868161926,103688952370260766705426626351935137159,304676167236186241732945288,304676167236186241733862793,210377886208024209373013386,30830530399284500837718460707808651,1693697842749344786864759776652,3464762923166857494071228447565177136166925006476807066182191860819372,422945697694222574081955777652085370447464920338453593111156106751]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 463467181035222990901923688412736920760861114151054610014678536194783574961546267646923867748938803803778562287132783685476711985965460006213897250262404602756189339515002481394043825529851486245595697330050996978919203809704996311208063075874960790418632588341094678485825370431949817600410918291572355297415685340770208073082664393544120818848251522056092073893624644763347211633677700448769438431395152296259959557924077366273044304610731856997386356153828609882699190606071438596981068720151722977255538195407402610789423397218911161158257388370825313815665057359643847102583088973684395043507386669452728481950678617143966845883772115742081226475685625258070427587171794771977443327821599336042153801784860913222714082912978262283495176758794665674837780347954282975154265236628423046665022750753433113613882530318324871023370430028615065058320405917070739512500129321668790802237193070030733783114541354382074950634277983370767391329094926047305993905882192777950397139233329826696920702779785817879977460092837867189081730596594366448588473852233546353374337056548927411613510277339976185178850134725388167955803869030134212009940043076181051094661616684031442543920120607273986400979076472103392085925990314304271146308745691615702361460280181016056551466186952248305247792647650354357608366090722738708282148286321076106812569774468494482837620777915564414068130186479551693441447089213974724320451599418434899734253753727577787546232472281839758815438069864510255601394031464594576791376281085532787633455982542172915309896994476914780487683304275567046080445382761904425662515515480392945809733747279972595766321695326591077646874973268287899398274705232541367787481664503716682914102711359597141102547991537079716109814413043731816532956196917845349502088331116018513044302270827003740092790708058846897003245268264762925342427517531924494993614355823779781994122613951845487292615461528993111804492886239904552852473101646821900747792894494921878651122766905223207563355082008503108228216847923202546639918429022201640828085532797201007552962044575052175986771975646207443536613550713234406762016460269584930110874067497880449434830750990390624637079254182231063938724369191468122573353337900560401092841767707722923685718781989178837634734901231225329931368333679119743676150195190304116639998860908606792559776990088327123131778570465384887481564069637625354586437747824511448992089985808945982060375366930863445869165839082878794095783561169881215360550199463609520914811094856998130473884003788668088835415816776981375119497457364661460726363959656940348233145152716349799967418465894422139234304076417120753432742460421577242120669389156224434950514511703741525384123056072239649889355654490874522730918957051319371563315835337548758032922120069526469186326911761675513216579439357612804374041501627242251344775798842579389967275236761915036513596748163786503864225844399161856330366873013753086552900365453587857974747892623543186499972125466023051395836811775775534559283636436095331340258246663815259589263162974478524591228327493560217995915467423325783282632979045185541720378145462161658349834498501330896041139776109542765233091149894953213268577184952481349488859082122791309390211054916173594018594666753539339536597578460978095467323491224214495911627015154121596827598370613572603741904)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [424355986058996613137704448,103688059845194539375270491754937067009,103688059746131524444506284448096855555,3109834742898240070094595466757,3070233960267827496788071065095,10304424798714567733427097402385933,310730685608737273411413518,4576211425201858065,270822703088575216857523732,270826244899466171747706390,270826244899602522196092441,6302367049981971264011819355498888151175384121217140008587,3783299521305050683868794791568,2317687322395056865618732918500,273841414019218018169861493623111296918,92084595040054586729189921534781527564351666399138,6302367047788692973736332569528850259060417767103966095317,1355848464410912370701051789584815920916449,15603942084883703905348817762522582375443404942638526284938900311869732495654688532479]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 27035336983435987736595820607501354735045087949834457664980266957810535222701332398416304293348369514446327750122459734346670389717231159196402345148022814892954876168249869041135743086151622129982062430307485897413122402750366226142307424778881553211934758601175667435234031544256801576405587132199960659828350301309788267189875679820091553342177153008462268419204203385324172856886777644963742375559332530088645996538568837325361712945064602916063231717790353260462434053090364074057094732802113940799933742746169068582802086958673265161810900723564443374709052227920673861085982366162087851666939420429987020257053376135495862541907887668919484966340432697213361085929067883346431023402251695372436826535553135287724073248855946076546648518014866784062874688097162869186028306051137720628202049543351587380206785177257812948294479518357499303267894462283610817976672199759328207275204266575427411421908022493772829409918080634908046482191605013356372045740231847961633762157098276456848627049268307758411171473910701696685683922320047448399867126714197941136172487665520288160324920693239056798797126818582072060648663012407887855390742783382082773948448424729035520205517900833029016776605436588661041129058835370131398761408635257849372743601837225242464087803099876483422471869942271523827228944316882083041954895840443786957024855075672348117679740694440926559401035081953115695872907800202509912509506696281856870162537951201258466685198561339893978566353598307094045093599369531466151843353845703092767223804170646204505826556451642978971237782043034017636266527342184839214847991909752386545878810412549923152182260871894567915600529853399201373543883961660398944369372673189836808003853421664690307013985414154651779392572737044959275516292262581490548854626623715060240792854405274657131439365127035464963679209679691101445815426610481026524034483022789484615539095198339901105363256572304484993671596820923877430198647766624472414434304481557987274192549043114169132767389849881044943418073911082912436797679707219662738489827984383606628877223236925741802278814711003353674092346087952488580767309711823044262154659985300205099656888413072376941932706793010968966692354592104024698320625205959602931696860055826089366110428886878482984696660351964671382079258658608977669582441741824281782263781904896985188183221735522697041465373579151207331241560516561815864101429232359131629842237591967529710348115280158770142410385772849272600682411109479471391731351301356212238535958556067494173329580638591463268547668671057976957207295178567630477809675402197448225539064472152613163569775542876620835715076680494906795950195254557407816636082537362831482106253660801807892985009684951732511876112427920870786112316201331123491472996718816739760040485364839980196294792633392041614452833460583342361094842125822778407739679239279615675694)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [36749175161640532420663,2436561008569273250905637693497,769331915013126621159688130958428074264403424918251579,37339579102378276825152,31879811257309774587969,20203142045897993512770161129433154,302267762221753456221333571,308310325320554326405621828,93912721129903142396651195743443125944779587594310,301058836402119036642306121,1257864355311836881521593854028,10385237513598046985390305850468429,422945697645182705082055829575806675152210968056639368045272115278,25962752021863399948954746429089871,291380788206617160766236752,17688390627120834570481607237314642,29856974740725743986933940524132436,84415065212564653396971846764115830870,2387036148129485328607315798103,85080896313528341826275293399736100966,6958524020185835614669589439034304839029762175,301058541290275639657801857,696981372966463275720961035451447728973957,691536851607124102752367858209905695303817,14929656102436279525083733486217356,769331912827620924596462464718523695847145550065313935,3783299521305122719464814520467,4314014411435988927755570681223439755701527646226449746909614345955479,2109677132153243793020435703964,270822407868786166303959199,33945864616753132087458,298638475717465376837380266,37192960009647294949548,276870726549887653323352242,36750364191107796838718,28383337807336295833347659324639133886184232426750690828755552218339223894,12750672033317321428065768659547865597539563669155083520679066298068084953253367479674948660636020,218840516320954376820500890,20203726362059459671420114148665758,422944691886548635860497643420017521292840266235247343003092429221,11463938881169789486260048303015808419264080373,301056327482821820817910262,34536232493501968689655,2466254643222392008638748043768,19797493853823631704524158703380988,45610204622507980113793835934621486427819737813183459186098185673676564989,15254194488525876371110852637370879]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 48887371716204723792720920988016249642233367867384101312927059414129431609550595795847786583447634092437699654088195129767376124335475154588473524672680875140674596932070452885816141030238374498614409719263998219867437616815596618663429527734771727413136801845336777690945865671669129079507057297448507414920933403123607593802205862262128882132168996322678091074972041367487702529419320575175197257654439683536415138521804281731627853647947447980377616114103031484401676205974521099378060365298918877815509812212100069206006097079683411860865025213197585349509108964081053502280126968873513917771420703340883634316292734558257518450079427898235082172796980960827508536460253232948331452562506698962465547545684115876423851575790462319811498809237551695282944081939715632291399334615670018321540281219300088189501791737069894294462555475232725627310299843998830800595552680393484966910754496885763019507974525866610386361277119660676222825330553011261259312956817355573770348105076207096451888843661731106230535794338122561809216028661924257154999533897611681718228998483166265247841758484167592739340051294771102031112836707529171386552463476243490436906975325438227793381309625913492993598043450227385314732742210306776355160811858905400925649611854894258386381612521751613355793792521566361295581780005915445978336785630073114646489980632880816552914179001030834825412272213203306239631029505422244946331282699501592647536326542873209599908440078155608605219454131664825907429241384181276127754854115938465339531913722128376935810304211496956207238259114716873891786027868677438388969365999778434931131730259748928127474601658850929048033977244063788031006476329657112124075466228988071918912643769113678071985937012538341771343499291560518034598176185739389238719337128411717948489945936518902055787537004750601113930911725169184058571475106057624819805025496207181690885470442381203995142689123649250101890760602534605501379572171644611867161226385655417850402780147412356848024432692521934967668303844101535886119108104925385932404139474148939490160660538019534981585989431969934223751961384719144341617233417301772457545955465438084324236306700455772121825042728794364835335640521070595107089177841589076246170406304126980875642641514365530379938376437923252140988575259616394066543116328479353678541570135154753569617453499711359376389741934415592714229279901791453133106212184699097796256371403324248872478788688840686824414212485950403513043793467732623944952112520849973026776162140521515082806665504388568695523119504376695501795837997868646332687737511250519394159184897274911034014731093764997239637277789712993182986128019864456926369504963390843116326914647179712157185365185661384611454599437930516249317527239514838983390057956188461693989837686389629383769737538266601430345786048958873762042228176608799636596498550075895109044060327419548648175418399737320453415871400087797963021257312317183417973425047733892312447901176277866560753793503755280271538303801512194965115132818866897800757710585330687017740)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [19797493857452180284992900574358016,291386101481371318921079298,1219719562930948034764309080835206035483141,91354825628434349632812491823056163709152664922633,2525695108216388159634749991435,11463960660572609792705405161257367413963237901,3356918203197478154872934906616280093588218307211891365318928284658219,1355848463680844658961299961996841650629188,167502200899823163720375942702526016069,308310325320554326405720646,11151712104870540692479533172918420406547655247,1792736673555257954053372389969,51628990708807206525939653737795117444526660663459332850854487,301056475002605855333821016,301056917670449016942242394,32174923050122514115166,2416686261453080042056167860832,17526121473371511968435389931465316,301056475146855184633571942,301058541308287835116972648,17282405734701847131815417668840042,6302367043403028368547455521774358472735443951165461375868,1012801296524317653968017120722227262466943,26861594224124881775490,11151712112845665367448994356736367393067903878,84416120086082913803378940003683937160,224883521871146326923389834,33650680702579786296203,257527913382010391804914572,156867727846895942080065479104049064849,122303174972826827523027319693155117970,20528264714295591505127467922631571,3464762926983752283761359801394710610833044295803495924883058737425315,160190797390661129779300719246875437989,92084595040049269817206781868190444967569830751166,10385851615280202795499763614624703,11240795292974764084876422234882564359558310853,93912587015087786359660203195070255781111644597191,51628990855484607866906563101210261575148272451264432556616698,104453505296935497381970806975358543891386259173682202382441636692606774888739659829407520220947295231]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 70653648698678821777257641394562215114140071426590305178287200489060108380248644134457564246782231579614459481873095789929972667527204624595590597365452117518670479175244491832252900482215553564616631724351727506791661802814537689595078917019306344847405430970802437397090321285472287723402115770515278084114995137479224728118086938854263022013193689355209403149119439222782448070116554863454724129760622999326210707781715590296530160104117723971122271255722341622980308425024069010237019189143680120075076063652424580756697601443107053923546944830233821511598777312927004059130713864843969501801974471872663866542683567054986352473076438484742139175234430511692793881998671313978487654070454513844689938323167908650019227838690245919913360700144899973857831788939639310717590164718038731801502017236093337736377324442650234986457576566759879613297620498851470764960999476770046283191679437840669542497127107430864134868539083947604253750808242391343405552566543237167081100812642941448988274354886300433036670734956728243186225284255938968469621444913400064065264139169266642214328867256604477305255514137136587357263728755690596573265650238677100034344194839076340225836706971757498817121872899985381616723782111105459020219845009751956513851234895954986404328946753011861250140675761018706366986996312127414392036802856222443339610440466577680298241174315317410997245005127286920327211149100259608253178978086179968548769166759158677592614239002822797951330665996589883588288485092452310730207631914567550870821383366323478201004945394720972002093763486223061599750138449736887042301507742715199467434024242875099693016357777822291363400272221510389986612122510658145014390665444606619150466622523631292589305179136293645922469237019409314132808665854939873004020935889251898644096449775070094981874211344138276645643718690750502226757879186309437047721516153432911930433649988787160060136517736361372609821844605649697948584444183462337352514433758089945432504866077898857596195129368283018920387729484754494853289320378129221682464743626962441169624879396391096169293968093803375181712706031960468151846847747578765872569877528039581359318466562065800706222125326726481754158747694624058448360378099203516588234232145956514763517962790255928222817161250860826217511519616286284676843216111568951375822279916982100907755234873041578350520807864597409641075948360785498381106343668253620719153797136167586471858178435413025478274625131108295313269797059109369891395117407760232403800233323130071264777457621719539053881605205993695275997946344466820847103189489602714553383685504774707154639726720277719966272476201860517443253553725768081387609567313766371897277620246234681350091514660361154917820549390508877974687586250702764529255026716537227794359508361051828221486758259052572334072391998359140518600696626981213595089117237370727924048684009118322938738830782150736496004313223423576092971647842011599751440928665714197679706835107755687138879095492866295466697)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [11240795257080253216622001382371385573181795354,28383378341058493021136522328097088203395834299337275089049474484723919905,67967944304120624215723279227134630221280915008598,6179692565038097802496374396955354436107986799756770585712,6302367039018924924414165019060507921585468642651007757476,368630386612573168976912804960066610398295913791752856445794430230,51628990804595120453576664071511706655448792490384505197964661,409778847352921060812154760101243018438815451165831023674017066365,49017495827258330658353515279634293648523462703357173164813698,15603942082167949323125467033247847409519588485607281172417759111118757847030945426943]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 27369155290640364065702089610586595246452224104445855528520715959770741234887626294873010541006299526762277656085109274805858266058503859560384024584486895614273802151123782633141912586705382938442258584323885444202807712011179382853704150993237233923613945905516023364561570577523639403269508771746280529833454912684985016417427443590642172029231389016211023831394317883482561450487393307524814427882433400998324749784823311797196425225856570443914010894711127154482938211884267378084288739565085408239803605070741966156281567804339704877201861903700705515240094241380612437908997299023277829353414627402562370695154114835400805190843747103303327062050746873254614987862640513650876432251675062719697965017829432255230740371512723383118010550766703647550674065577145742323662976333691901036637763880378931507792971610822643161119241916444820364345692711837812178928643840231015099388528182913103678369441460056668151316617916466606855259134084864375015429303896329960142142048232990164104069459341846284228856949653578960010985008692800240211402425792342161799158882120756048659870194498193795137753648180067151707226151608144065577889880773090663830179373099881779773257749467700235247006843581661115208527849596120062803986954360540367147980721625799361629031452304413235564949529355507576495063171152342976644038221371584855904766236937686906018654189774544604878817202138337645647173899879261819695607545171080838677432668788034528562900138409801995193728684917048122683015993429807098753850755687257566120512027664553936988835914885866622855298807689461934454106152024014284964435887433138213587920173345367770296411364684177734407852256163409068441439914316192076654641724739462141221208973637606122777651152254219755439212271425316238379144038927782502725259842859194052404639821982988165252252471152852604019812987381706105943047944469647844207086997387672613586012323957559987987829125569329726183271010813841588673444369747124374525432910724026279556169370750870576154140407151222970434723723169360074572868285389786270255419244221686316367411237981278615647404231793703016171645751130495668334229254185764693587504274250102728464341064854883446271211363977267671341725885256675486346868480091997389938076422364045027442818932285825404185667658521847158879670036346184243765632088035394528332449440574028752423552134987308958740914793660030918633188859550940149590500087765023472770624479056304437050315487208463430364937201332412186782350832653814056788730806191050282705279899186194356469724310334384107134569066968033787283198118680341433508348142194651822314760160406306549449739688652755630548222197470921243323293265744412150348656570051308298331669824274264625044686384395943746546771472263790684112178948922012631329146885376866930359985253319683930235554621127268218846829513798100312)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [769331913229067005277238220214443856471572278280072721,769331912827599145859391971169925351255120720576786269,769331912827620924596462593574308443601588321424125935,51628990804591831628872313075039860807464619563864857024278524,73925256228562313835406948506047361459599544957052624726536191]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 325848967736551049477429513543422150653166621170468365055972345985615670443919784223468952982343702888288103686152193291588862353315336464975757479178851326204616371266387249850343024302934356833282449861974747543489192505286604546657814589139196013300276399791573327658535719631025221165176592683987124186980957725067815864551300848911993169269412557358528649980793169848285161739074962211016781877320599228256547039849956558031721025557360724599346397729698822256577696547059675150979906968714846937111904892025665736499615935751869919901059997363446654065259728358030599814313690119791455816325776179770369688166612242067719858468006663711658121781741030483850783894760760500980710437261689128347031824603108909710012290662096449525964996188286383879582875856834580023616588967676094042886037901339325093097185726224669545178605405847706141105282699993501472164272438907933446418612030683184717649195444571702628675590038947275931123892663161800900654371003359697707651802655732347415853530130626171614418297958639441081930775444134199238758939928305813187226960538491449506408378174002389037981464623025550545620965161493538510649150561243563859231549939688468196356734858457967750377498391273340505469875042415605673821540081134219544046351972351462732713820623257838651527310320382730455767057250720126653066409067432192423590203359930651704194951905044700430001415029312445915057745180905464337994139276629076723368913792495177414717374230136200972254075775680462909865194445622857148441547301169514056431750777961330540857566334805439880642803738274375184566734651076271080544852145975202008666705168806754171288846457981633570451094919488514489928202503054290491684129511682054618724220589012489489727481221014282618186347620758330816056654733917842077466590198391601757276685500871740795575887224178181608357018861483524211778352553698736129240085085514431216644852244845750699663849568209600622974566024054560676819530070623578951966874479707694742412046197145051861356178644816452115982944178274265091553758138982545251705595050587379220024282387016777630940876182106145175342187609315394932227812189954429516148795650754764545568781630917610591056811861854429343407065724228196522801208151335629791290232180450507372707701079043038858870725696956377849598467191313613635339598044641215802248020036088724579641629221170901660967350000065103967700644984886009879086219181576409732997047388884918116943597776011002639144408314485105935552310412438579563078656348929645559897759195398770447161680190814967982630496377519326148472375239744084545439563663997284952045371320129674357768718111014087563330837974008674747786345881436354994172885933772063028407748638411941193378707245061936392461791162301202660742653031575327929044775777895563470060845957448575119233277899640619340498016541296265330935465207711446485)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [769331912827599145859391971209822707856067213023654022,526613087333590525321219010734750271434842911798799491054774923487,769331914611713207586136854989658389375770691650859404,769333742246985207964825796407913705999589552769872327,422945898561478094763281074170403963735987205518554555680134410751]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 257757070327422343481388132259403248593380299064088357582321801743167056806065692552633466922866125385691112784581576080040848499845007580009303225625062343254891790533081378238386002123884218902361097974297020067050525344703671312918721745153799480038468886012835449147151645223981859615992512162314587532835394299402471616138393339622942126823544992437322250609284180792416307641533072585757600794874961747151966458144747776887804627427836268035696737414515625337653341267952537726504905012887949753001076770583280077543070021466832940033237031455799787273068969820655469468047670551042436745740513163626812492648265357044752637217640618573079358595726049424878761314051978609957759005992251889793617365907894791514088146643404323358497785691961034413980728414119885126005927358797551172844940443061235677567644552120838662826996263353674857415021188674897306200051583000276563254320787878668116343714091535630066285946711448349342965388705995856975603825295707439641586639984076377677147966248174279187147909337982429069869932284687294691048927623644668249509109781787235434333843363399938411836323942137534331721562815051601439020182917124622542932668005014895900659945826285297073734453767778184583200116859478181967947221652676824357952928545629298148546860737586790219793333704204298559155960590391807315234554986494726335203707510086839100774794388682411164570101141247490059686568090319286596063803808781080094154696481168656682563635685335681904940512080796545128256500101914694431610099902354982535394480318153327139085801702691495895787664841444312111639153696459381720660812777654127913648154407687851872252590966095740106863496886002803463025117370763872005467110498632212685643838338662142165608485090521465754916211496544192387222036863171765517755203968641015547016682793698357885240581648445826130138353277265244713872989161166836916820846677185587158783512567707640602504548365036870051742126434184950540358820528086446250899969481652539663504386079618537184892683048256987928349293714407967743861343344264833117725843705379277146532684340897364558314151606466222925056936338067064327038537339257311067005515311652572612466123697958344159208952033208484085850742978506383285848436980540790501630594435490385957719294593679618544531876377106930500183210731619833265652867924463455580619026525234743136735069850642147013833650127017078859735308836417887757037988469599313853524795502944272234766131558593246337972315233828713675274783399852315094792288974750719044570486177403419983705364919319871687836967370566837621281430612188819615442775995620028569787949886352459952829061510559851877263555677519204948202365004331505909770887393885304066968746507877857386876622944047302551668740841520128990465863319036355870941339321402892291071909377192579028906239480511858964)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1399406597243067418927852357732816430969840]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 497 s17 12800 (Replay.Compact.unpack 497 12800 672506359276768408999738987917864219271390365102205783930620398965618104283709896061831066605798137189836062558303941804550533547754608769206607696592813673385896327977427160349275867699089253802901281716742001473928699651116116967832633680541450825139599881461432808336892152238230098609867134321175439653741517340094551135938306429123144444801711606920291583747718256608732915572010574971756651960065877610990620290617506075007193340418694838865075151291873599750413688927853541312512378757317417741916762280591241276856709514824465169561311350384775171236557912167588871177173815843310203996827572278761216723381502750549172390515346972380146731727096301966594770342311022712195020568004693112090201890052180423725752117003135228051923286561357495474391248324232370886045385670023393524580432562900489697730913547560579437117088070637716158591854940151183781937505081587582190291558890408575737085640289840135928924216995588579079177864669941055947423022959319426373963925821126460668784750578314723917329285495315841067235109344410887966904522636723996960471596969977759798116623259898653786512568689119908888911272322009196102116659087185832708237115632828238682643046441184971914654868855109241273120218348244346338660879975573427160239681572965041344287190827409764059625866308239302584110514960034656270612285031966797963018858662665351548300725018327107194678877574421281798298028998853841830057852529109037325420287987089100503949463186267191775461462689504254751307239989237945531420241611329527164897093781274763859157064465500548575082324244123836939649665165099717770959720599600737427503814450844570891610132754992455537059999035431396954784077027375418072511425369760166838396366705056931156869774627121711750475315706951347256258370113549310946442875095015008336266576475912415445408998387837642031994606880046312389471084268101072036659786743916014214910692500408954423906922978922383556535147109183310780248150546716362213602781780761759871983407924011482233127185698891987494780360865439893770351481172556583601639488459299046377643576560118381654153307475725093275365354354550278872060395168099835632033461824808160868893690452777393980753841552583792474311134069612270902739634281175896872777999256703226914792288694148355164200811879137170415431042898209183581862404035843652635353198541843006599199822817534700922688300128805258572160211364019708922617219234214475162025054828258329303425157933483974170767354571941030321228983187551966689718215000470649857682234663758843164225177666253487843375691331199169524087813895612681078818159054588503060623534637955392956812188565535981990511991042675360851157316037826318100047760833907067547159109437708)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 232488804171798923630174915046479409935964091252235528474632063255121192026112 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))) 13296
  rw [show get s18 13296 = 232488804171798923630174915046479409935964091252235528474632063255121192026112 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have bit5 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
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
  have choices : ∀ i : Nat, (232488804171798923630174915046479409935964091252235528474632063255121192026112 : Nat).testBit i → i=28 ∨ i=40 ∨ i=65 ∨ i=120 ∨ i=156 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=249 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (232488804171798923630174915046479409935964091252235528474632063255121192026112 : Nat) < 2^k := lt_of_lt_of_le (show (232488804171798923630174915046479409935964091252235528474632063255121192026112 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (232488804171798923630174915046479409935964091252235528474632063255121192026112 : Nat).testBit i.val → i.val=28 ∨ i.val=40 ∨ i.val=65 ∨ i.val=120 ∨ i.val=156 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=249 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
