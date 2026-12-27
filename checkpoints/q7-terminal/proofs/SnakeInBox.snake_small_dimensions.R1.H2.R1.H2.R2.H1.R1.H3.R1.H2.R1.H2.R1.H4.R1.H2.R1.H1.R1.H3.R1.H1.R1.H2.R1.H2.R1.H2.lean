import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 11545744547843)) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (.fork (leaf 20342374440963) (leaf 37935634227203)) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (.fork (leaf 39033266823171) (leaf 39033669476355)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 40133852274697)))) (.fork (.fork (.fork (leaf 79791760605864921497911300) (leaf 84122371432581)) (.fork (leaf 110511187370117) (leaf 110511187435657))) (.fork (.fork (leaf 6198790635083801870468) (leaf 7379454313395251101828)) (.fork (leaf 7379454317793767399558) (leaf 41232558546947))))) (.fork (.fork (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085)))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 24740957888517) (leaf 42334217805837))) (.fork (.fork (leaf 81000834017446539126980612) (leaf 7526974222789667537028)) (.fork (leaf 7527046286980976582794) (.fork (leaf 7527046286980775231620) (leaf 25840603766799)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))) (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849055752)) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)))) (.fork (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (leaf 1204243))) (.fork (.fork (leaf 14844816416771) (leaf 83023128322179)) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (.fork (leaf 116008611373187) (leaf 98416693764227)) (.fork (leaf 1220629) (leaf 29138736029715))) (.fork (.fork (leaf 29139004465171) (leaf 46731190509587)) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 29139004465157) (leaf 46731190509573))) (.fork (.fork (leaf 46732801187861) (leaf 83418980840614172431630340)) (.fork (leaf 99516071190675) (.fork (leaf 117108257235091) (leaf 117110136283283)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (leaf 117110136283269))) (.fork (.fork (leaf 6641530511650192507012) (leaf 7822122132367603810436)) (.fork (leaf 7822230220957885309074) (leaf 7822230220957683957892)))) (.fork (.fork (.fork (leaf 7822230220957885309060) (leaf 1237015)) (.fork (leaf 47830836387863) (leaf 84023517546408279781031942))) (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 100615985504407) (leaf 118209782161559))))) (.fork (.fork (.fork (.fork (leaf 100615985488019) (leaf 118209782145171)) (.fork (leaf 118209782210711) (leaf 7895918115861830975622))) (.fork (.fork (leaf 1253401) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107194376)))) (.fork (.fork (.fork (leaf 88520954929301) (leaf 84122774184073)) (.fork (leaf 119307280507029) (leaf 6789122479188201341064))) (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1269787) (leaf 32437673631771)) (.fork (leaf 50029859676187) (leaf 32437539397651))) (.fork (.fork (leaf 50029725442067) (leaf 50031738724379)) (.fork (leaf 32437673615379) (leaf 50031738740763)))) (.fork (.fork (.fork (leaf 120407194820755) (leaf 8043618171440365453450)) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084))) (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)) (.fork (leaf 85837127663781805736230924) (leaf 1302559))))) (.fork (.fork (.fork (.fork (leaf 18144022454287) (leaf 52228882915343)) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358))) (.fork (.fork (leaf 86441664369572614550798350) (leaf 88521357615255)) (.fork (leaf 122606352326807) (leaf 7010483411371519295630)))) (.fork (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934))) (.fork (.fork (leaf 1318945) (leaf 18144022470681)) (.fork (leaf 18144022470673) (.fork (leaf 53328528793629) (leaf 53328528793625)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53328528793617) (leaf 18143888220177)) (.fork (leaf 53328528777241) (leaf 53328528777233))) (.fork (.fork (leaf 53328528744465) (leaf 106113677910169)) (.fork (leaf 123705863954585) (leaf 106113677910161)))) (.fork (.fork (.fork (leaf 123705863954577) (leaf 123708011454623)) (.fork (leaf 106113677861009) (leaf 123705863905425))) (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 23641983311875) (leaf 54428308889603))))) (.fork (.fork (.fork (.fork (leaf 87650737709102135901454371) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 124805644050563))) (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 29140078338083) (leaf 55528894275619)))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 55528894275589) (leaf 88255274378863047984037892))) (.fork (.fork (leaf 88255274414891845003001860) (leaf 99517413499043)) (.fork (leaf 125905692565667) (.fork (leaf 125906229436579) (leaf 99517413499013)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (leaf 6641602578041397330052))) (.fork (.fork (leaf 8412526040113757855906) (leaf 8412490009117514285188)) (.fork (leaf 8412526037914533249156) (leaf 8412526040113757855876)))) (.fork (.fork (.fork (leaf 1368103) (leaf 88858040197222780681601030)) (.fork (leaf 100617059360931) (leaf 127005875298467))) (.fork (.fork (leaf 127005875364007) (leaf 8486285992611741450374)) (.fork (leaf 1400875) (leaf 32438747504683))))) (.fork (.fork (.fork (.fork (leaf 32438613270563) (leaf 58827831877675)) (.fork (leaf 32438747488291) (leaf 58827831894059))) (.fork (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)) (.fork (leaf 129204361732267) (leaf 8633913990596238000266)))) (.fork (.fork (.fork (leaf 8633913991695749628042) (leaf 1417261)) (.fork (leaf 26941055131685) (leaf 26941055131661))) (.fork (.fork (leaf 26941055082509) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130304007577765) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540))) (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (leaf 91276186993368266130636814)))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 97318524477583) (leaf 131403519221927))) (.fork (.fork (leaf 105015240155279) (leaf 131403519221903)) (.fork (leaf 96218744414351) (leaf 131404458746027))))) (.fork (.fork (.fork (.fork (leaf 131403384938639) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 1450033) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 62125695688721)))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 91880723694654925561987088)) (.fork (leaf 106114751783085) (leaf 106114751783057))) (.fork (.fork (leaf 132504104607919) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 132504104607889) (leaf 8855234388183685070992)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63225878454323) (leaf 63225475784739)) (.fork (leaf 63225475784723) (leaf 63225878470707))) (.fork (.fork (leaf 63225878437923) (leaf 63225878437907)) (.fork (leaf 133602945179827) (leaf 133602810945699)))) (.fork (.fork (.fork (leaf 133602810945683) (leaf 133602945163427)) (.fork (leaf 133602945163411) (leaf 1482805))) (.fork (.fork (leaf 31339638579221) (leaf 31339638464533)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))) (.fork (.fork (leaf 101716973625493) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)))) (.fork (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (leaf 1499191))) (.fork (.fork (leaf 101717107957911) (leaf 101717107859607)) (.fork (leaf 135801968320663) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))) (.fork (.fork (leaf 1515577) (leaf 66524279136281)) (.fork (leaf 66524279119897) (leaf 66524816023577)))) (.fork (.fork (.fork (leaf 94298575369917379513745432) (leaf 106115288719541)) (.fork (leaf 101717107974297) (leaf 136901614297269))) (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 136901614297241) (leaf 106115288703129))))) (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 136901614280857)) (.fork (leaf 136902151184537) (leaf 94902964506261946789871642))) (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)))) (.fork (.fork (.fork (leaf 33539064504365) (leaf 33539064504349)) (.fork (leaf 68723570860085) (leaf 33539064438813))) (.fork (.fork (leaf 68723570860077) (leaf 68723570860061)) (.fork (leaf 33538661785629) (.fork (leaf 68723570810925) (leaf 68723570810909)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68723570745373) (leaf 1564735)) (.fork (leaf 34638576148511) (leaf 34638576082975))) (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 69823216607263) (leaf 96114251527134608588390430)))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 105015642808479) (leaf 140200551833775))))) (.fork (.fork (.fork (.fork (leaf 140200551833759) (leaf 1581121)) (.fork (leaf 7121298999747529801888) (leaf 9445602264933595545776))) (.fork (.fork (leaf 9445602264933595545760) (leaf 9445602264933595480224)) (.fork (leaf 9445602264933327044768) (leaf 9445602263833815416992)))) (.fork (.fork (.fork (leaf 1613893) (leaf 55530505183301)) (.fork (leaf 42336097181701) (leaf 55531042054213))) (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 55531042021381) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (.fork (leaf 125908377247941) (leaf 125908377182341)) (.fork (leaf 8412670172896167502018) (leaf 7822338331541218279556)))) (.fork (.fork (.fork (leaf 8412634141899923931268) (leaf 8412670172895966150788)) (.fork (leaf 70) (leaf 198))) (.fork (.fork (leaf 4899528711) (leaf 5839052807)) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134))))) (.fork (.fork (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 15503909063) (leaf 15503777927))) (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 48933166964805) (leaf 48933703852103)))) (.fork (.fork (.fork (leaf 57729259986953) (leaf 99135754527527676485861384)) (.fork (leaf 114912455614661) (leaf 119310502125765))) (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 119311039013063) (.fork (leaf 128107132035271) (leaf 114912455614601)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (leaf 8560262142083443753096))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)))) (.fork (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (leaf 44535388921925))))) (.fork (.fork (.fork (.fork (leaf 44535388921869) (leaf 42336231399437)) (.fork (leaf 59929625469003) (leaf 51132458688525))) (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 130306155323595) (leaf 121509793849541)))) (.fork (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (leaf 121509793849485))) (.fork (.fork (leaf 130305886871693) (leaf 44535523139655)) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 62127843418185)) (.fork (leaf 62128917192781) (leaf 62128917192777))) (.fork (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)) (.fork (leaf 123709085556937) (leaf 123709085524113)))) (.fork (.fork (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)) (.fork (leaf 8855378520966094717072) (leaf 8855446076609906966672))) (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (leaf 102157552558725185994768402))))) (.fork (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605361344659))) (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 117112149942421) (leaf 121510599237781))) (.fork (.fork (leaf 9003002018649834406084) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 52232775721031)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 65427317907527) (leaf 122610110881991)) (.fork (leaf 119311441649815) (leaf 122609976631495))) (.fork (.fork (leaf 118211661586583) (leaf 122609976533143)) (.fork (leaf 9076798002144061571222) (leaf 1777753)))) (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526963769431) (leaf 53332287348761))) (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737))))) (.fork (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 123709622509781)) (.fork (leaf 136903762043093) (leaf 119311441764505)))) (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (leaf 123709622493385))) (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352)) (.fork (leaf 9150593986187843240088) (leaf 9150593986187843141784)))) (.fork (.fork (.fork (leaf 9150593986187708924056) (leaf 1794139)) (.fork (leaf 51133398212635) (leaf 104576584825608357357961242))) (.fork (.fork (leaf 122610379350219) (leaf 121510733373595)) (.fork (leaf 122610245066955) (leaf 122610245001371))))) (.fork (.fork (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (leaf 53332555816989))) (.fork (.fork (leaf 68725718605909) (leaf 51133398294557)) (.fork (leaf 68725718605853) (leaf 68725987057749)))) (.fork (.fork (.fork (leaf 53332555767837) (leaf 53332555702301)) (.fork (leaf 68725987057693) (leaf 51132995575837))) (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 123709890978005) (.fork (leaf 139103322218715) (leaf 139103053766869)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (leaf 139103053717709))) (.fork (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028)) (.fork (leaf 9298167940976811278492) (leaf 9298167940976408625308)))) (.fork (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 53332690034719) (leaf 69825498701911))) (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 105784551419033653416149022))))) (.fork (.fork (.fork (.fork (leaf 140202833862875) (leaf 123710025195679)) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (.fork (leaf 140202833862815) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371954918371161194702)))) (.fork (.fork (.fork (leaf 8265145767599913156766) (leaf 9371950412022486253726)) (.fork (leaf 1843297) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929469984315408416)) (.fork (leaf 123710025212121) (.fork (leaf 123710025179345) (leaf 123710025113761)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709890896033) (leaf 9445746397716005191888)) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304))) (.fork (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)) (.fork (leaf 63228831637603) (leaf 63229100073059)))) (.fork (.fork (.fork (leaf 63228697403427) (leaf 63229100089443)) (.fork (leaf 133606166798563) (leaf 133606435234019))) (.fork (.fork (leaf 133606032564387) (leaf 1876069)) (.fork (leaf 57731139018789) (leaf 107598678076773038304280612))))) (.fork (.fork (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678076773038304034852)) (.fork (leaf 130307497681061) (leaf 128108474179749))) (.fork (.fork (leaf 134706081079461) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))) (.fork (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 61029942616135))) (.fork (.fork (leaf 108203214782563847118798886) (leaf 131407277777095)) (.fork (leaf 135805324288199) (.fork (leaf 128108608413863) (leaf 131407143526599)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407143297191) (leaf 135805189808295)) (.fork (leaf 1908841) (leaf 62129454243941))) (.fork (.fork (leaf 66527500755045) (leaf 66528037642343)) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (.fork (leaf 66527500738633) (leaf 66528037642313)) (.fork (leaf 136904835916005) (leaf 136905372803303))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136904835899593) (leaf 136905372803273))))) (.fork (.fork (.fork (.fork (leaf 9150666052579048063144) (leaf 8855486620552901755048)) (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040))) (.fork (.fork (leaf 59930564976683) (leaf 61030076604459)) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)))) (.fork (.fork (.fork (leaf 138004616011979) (leaf 130307900137643)) (.fork (leaf 138004750229707) (leaf 131407411765419))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712165) (.fork (leaf 68727060930667) (leaf 62129722712109)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68726792478765) (leaf 68727060930661)) (.fork (leaf 62129722662989) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792429613)))) (.fork (.fork (.fork (leaf 68726792233005) (leaf 132507057873125)) (.fork (leaf 139104396091627) (leaf 132507057873069))) (.fork (.fork (leaf 139104127639781) (leaf 130307900350637)) (.fork (leaf 139104127639725) (leaf 139104396091621))))) (.fork (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)) (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476))) (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 69826572574827) (.fork (leaf 62129856929839) (leaf 69826572574823)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 69826438324327)) (.fork (leaf 69826438324271) (leaf 69826438291503))) (.fork (.fork (leaf 140203907735727) (leaf 140203773485287)) (.fork (leaf 140203773485231) (leaf 140203773452463)))) (.fork (.fork (.fork (leaf 8855513644349823500462) (leaf 9372026984762097385646)) (.fork (leaf 1974385) (leaf 62129856913457))) (.fork (.fork (leaf 70926084186217) (leaf 70926084153393)) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))))) (.fork (.fork (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (.fork (leaf 132507192107241) (leaf 132507192107185)) (.fork (leaf 9445818464107209818288) (leaf 114)))) (.fork (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679267))) (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896979)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403))) (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (leaf 916112505662633731795905560626)))) (.fork (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547))) (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))))) (.fork (.fork (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699))) (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642)))) (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701))) (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (.fork (leaf 68727329415221) (leaf 64329148571733)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104933028083) (leaf 136905641320677))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576229) (leaf 139104664576213)))) (.fork (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (leaf 134706483601589))) (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (leaf 66528440377431))))) (.fork (.fork (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 140204444672243) (leaf 136905775538407))) (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204310421735) (leaf 140204310421719)))) (.fork (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (.fork (leaf 70926621024313) (leaf 66527500640313)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 9445854497302812360888))) (.fork (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)))) (.fork (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (leaf 68727732068443))) (.fork (.fork (leaf 68727732068411) (leaf 69827243696235)) (.fork (leaf 69827243696219) (leaf 69827243696187))))) (.fork (.fork (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (.fork (leaf 139105067229403) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 2072701)))) (.fork (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 9445872513900345131228) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445872513899808129212) (leaf 9445872510601273245884)) (.fork (leaf 2089087) (leaf 69826975096895))) (.fork (.fork (leaf 69826438225983) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)))) (.fork (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 140204578824415) (leaf 9445881521099734106334))) (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766))))) (.fork (.fork (.fork (.fork (leaf 9408965512754617893054) (leaf 70927023841401)) (.fork (leaf 70927023841393) (leaf 70927023841377))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023743073) (leaf 70926889590897)))) (.fork (.fork (.fork (leaf 70926889590881) (leaf 70926889525345)) (.fork (leaf 70926621089889) (leaf 70926621089857))) (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (.fork (leaf 3227907) (leaf 3252619)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3260675) (leaf 3285391)) (.fork (leaf 3326211) (leaf 3350935))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795)))) (.fork (.fork (.fork (leaf 3547567) (leaf 3178761)) (.fork (leaf 3326217) (leaf 3244301))) (.fork (.fork (leaf 3211535) (leaf 3408145)) (.fork (leaf 3457297) (leaf 3277077))))) (.fork (.fork (.fork (.fork (leaf 3326231) (leaf 3424537)) (.fork (leaf 3490073) (leaf 3522841))) (.fork (.fork (leaf 3375389) (leaf 3391773)) (.fork (leaf 3440925) (leaf 3490077)))) (.fork (.fork (.fork (leaf 3522845) (leaf 3408159)) (.fork (leaf 3490079) (leaf 3522847))) (.fork (.fork (leaf 3359011) (leaf 3178789)) (.fork (leaf 3195173) (.fork (leaf 3326245) (leaf 3211559)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3244331) (leaf 3326251)) (.fork (leaf 3375405) (leaf 3391789))) (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3408175) (leaf 3457327)))) (.fork (.fork (.fork (leaf 3522863) (leaf 3244337)) (.fork (leaf 3375413) (leaf 3391797))) (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (leaf 3522869))))) (.fork (.fork (.fork (.fork (leaf 3178809) (leaf 3326265)) (.fork (leaf 3359035) (leaf 3391803))) (.fork (.fork (leaf 3440955) (leaf 3473723)) (.fork (leaf 3506491) (leaf 3522875)))) (.fork (.fork (.fork (leaf 3211583) (leaf 3244351)) (.fork (leaf 3350935) (leaf 3547567))) (.fork (.fork (leaf 3178821) (leaf 3342661)) (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3260743) (leaf 3342663)) (.fork (leaf 3490121) (leaf 3162443))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (leaf 3342667)))) (.fork (.fork (.fork (leaf 3244369) (leaf 3277139)) (.fork (leaf 3342675) (leaf 3391829))) (.fork (.fork (leaf 3424597) (leaf 3490133)) (.fork (leaf 3359067) (leaf 3211615))))) (.fork (.fork (.fork (.fork (leaf 3244383) (leaf 3277151)) (.fork (leaf 3375457) (leaf 3408225))) (.fork (.fork (leaf 3440993) (leaf 3473761)) (.fork (leaf 3490145) (leaf 3514795)))) (.fork (.fork (.fork (leaf 3539297) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381))) (.fork (.fork (leaf 3506533) (leaf 3359079)) (.fork (leaf 3408231) (.fork (leaf 3359083) (leaf 3457387)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3285391) (leaf 3375473)) (.fork (leaf 3408241) (leaf 3441009))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3506545) (leaf 3424627)))) (.fork (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (leaf 3424633))) (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3506553) (leaf 3539321))))) (.fork (.fork (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (leaf 3391869))) (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (leaf 3506557)))) (.fork (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255))) (.fork (.fork (leaf 3441023) (leaf 3473791)) (.fork (leaf 3506559) (.fork (leaf 3539327) (leaf 67)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 195) (leaf 90119)) (.fork (leaf 1138823) (leaf 9664782352))) (.fork (.fork (leaf 10201653272) (leaf 10604306462)) (.fork (leaf 11274616839) (leaf 11275395112)))) (.fork (.fork (.fork (leaf 12080021511) (leaf 12080701492)) (.fork (leaf 14228185172) (leaf 15033171975))) (.fork (.fork (leaf 15033491552) (leaf 15301640199)) (.fork (leaf 15301927012) (leaf 16644104312))))) (.fork (.fork (.fork (.fork (leaf 16912539772) (leaf 17046757502)) (.fork (leaf 9664815120) (leaf 10201686040))) (.fork (.fork (leaf 10604339230) (leaf 11274616843)) (.fork (leaf 11275427880) (leaf 12080734260)))) (.fork (.fork (.fork (leaf 12483387450) (leaf 14228217940)) (.fork (leaf 15033524320) (leaf 15301959780))) (.fork (.fork (leaf 16644137080) (leaf 16912572540)) (.fork (leaf 83572547584016) (.fork (leaf 92368640737296) (leaf 95667175669776)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 98965710602256) (leaf 102264245534736)) (.fork (leaf 123154966773776) (leaf 136349106503696))) (.fork (.fork (leaf 138548129792016) (leaf 92369177608216)) (.fork (leaf 98966247473176) (leaf 102264782405656)))) (.fork (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (leaf 136349643374616))) (.fork (.fork (leaf 139648178307096) (leaf 92369580261406)) (.fork (leaf 95668115193886) (leaf 138549069316126))))) (.fork (.fork (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (leaf 102265856147496))) (.fork (.fork (leaf 11274936360) (leaf 13892911144)) (.fork (leaf 116559507521576) (leaf 123156577386536)))) (.fork (.fork (.fork (leaf 125355600674856) (leaf 136350717116456)) (.fork (leaf 138549740404776) (leaf 139649252048936))) (.fork (.fork (leaf 102266124582956) (leaf 125355869110316)) (.fork (leaf 138550008840236) (.fork (leaf 98967723868206) (leaf 102266258800686)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (.fork (leaf 102266661453876) (leaf 12080242740)) (.fork (leaf 116560312827956) (leaf 123157382692916)))) (.fork (.fork (.fork (leaf 125356405981236) (leaf 136351522422836)) (.fork (leaf 138550545711156) (leaf 139650057355316))) (.fork (.fork (leaf 116560715481146) (leaf 123157785346106)) (.fork (leaf 125356808634426) (leaf 136351925076026))))) (.fork (.fork (.fork (.fork (leaf 138550948364346) (leaf 139650460008506)) (.fork (leaf 15033172047) (leaf 15301640271))) (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 136353669906516) (leaf 139652204838996)))) (.fork (.fork (.fork (leaf 125359358771296) (leaf 136354475212896)) (.fork (leaf 138553498501216) (leaf 139653010145376))) (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [7, 11, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [7, 13, 37] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)),⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩,⟨⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 9, 15] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 8, 44] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 0 [15, 12, 6] (by decide)),(m.upC 14 0 [12, 6, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 10] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 7] (by decide)),⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)),(m.upC 15 1 [7, 31, 47] (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [17, 0, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩⟩,⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 23, 17] (by decide)),(m.upC 21 0 [20, 23, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [23, 17, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 6] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 30, 6] (by decide)),(m.upC 22 1 [23, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 31, 55] (by decide)),⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩,⟨⟨(m.upC 25 0 [24, 27, 9] (by decide)),(m.upC 25 0 [27, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩,⟨⟨(m.upC 26 1 [27, 24, 10] (by decide)),(m.upC 26 1 [27, 18, 10] (by decide))⟩,⟨(m.upC 26 1 [18, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide)),(m.upC 27 1 [26, 25, 31] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)),(m.upC 27 1 [26, 31, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 31, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [25, 31, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 21, 13] (by decide)),⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 26, 22] (by decide)),(m.upC 30 1 [31, 26, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 0 [35, 37, 1] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [35, 37, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 43] (by decide)),⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩,⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [43, 45, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 42 0 [46, 34, 58] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 43] (by decide)),⟨(m.upC 47 1 [46, 43, 39] (by decide)),(m.upC 47 1 [46, 39, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 47 1 [45, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 0 [50, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.upC 49 0 [51, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 49] (by decide)),⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [53, 51, 63] (by decide)),(m.upC 55 0 [51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 53, 51] (by decide)),(m.upC 55 1 [54, 53, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.upC 59 0 [63, 51, 27] (by decide)),(m.upC 59 0 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.upC 62 0 [58, 46, 30] (by decide))⟩⟩,⟨⟨(m.upC 62 0 [54, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 62 1 [60, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩,⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 3 0 (by decide))⟩,⟨(m.bitC 3 5 (by decide)),(m.bitC 5 2 (by decide))⟩⟩,⟨⟨(m.bitC 6 1 (by decide)),(m.bitC 7 1 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 9 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 10 5 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩,⟨⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 14 1 (by decide))⟩,⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩⟩,⟨⟨(m.bitC 16 0 (by decide)),(m.bitC 17 0 (by decide))⟩,⟨(m.bitC 17 1 (by decide)),⟨(m.bitC 17 5 (by decide)),(m.bitC 18 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 22 5 (by decide)),(m.bitC 23 2 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩,⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 27 0 (by decide)),(m.bitC 27 5 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩,⟨⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩,⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 30 1 (by decide)),(m.bitC 30 2 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 33 0 (by decide)),(m.bitC 33 5 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 34 3 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 35 4 (by decide)),(m.bitC 36 0 (by decide))⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 39 2 (by decide)),(m.bitC 40 3 (by decide))⟩,⟨(m.bitC 40 5 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 44 0 (by decide)),(m.bitC 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩,⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩⟩,⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 3 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 5 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩,⟨⟨(m.bitC 49 4 (by decide)),(m.bitC 50 0 (by decide))⟩,⟨(m.bitC 50 1 (by decide)),⟨(m.bitC 52 0 (by decide)),(m.bitC 52 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 55 4 (by decide)),(m.bitC 56 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩,⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩,⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩,⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩,⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩,⟨(m.pairC 19 0 25 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩,⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩,⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 61 0 (by decide)),⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩,⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩,⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩,⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,46182978195469,81367350284302,151736094461967,81369497767952,151742536912913,327691245096978,362875617185811,433244361363476,327692318838805,362876690927638,362878838411287,433247582588952,433251877556249,59379265671196,332092513292317,340888606314526,340889143185439,464034445496352,393666775060513,94567933251618,217713235562531,367281180872740,376077273894949,499222576205862,19596021799,23354118184,27649085481,57720213547,62015180844,62015639597,62013018158,195732667797552,195734815412273,230917037920306,459649822396467,477242008440884,512426380529717,442056560644150,477244156055607,512428528144440,459649820430393,512430675628090,477242006474811,512426378563644,398961164933269543421546558,58794086463,63089053760,55033827393,63089512514,63086891075,34536232497912903700549,178141555494982,178141553659975,169343313154120,239718501879881,204529832726602,459650896138315,486040249208908,521224621297741,486039175204942,521223547293775,450852653797456,521227842523217,486039173369938,521223545458771,21745864789,25503961175,29798928473,21206896731,408630210234900743977504860,32174977212080062009437,208931102888030,261709271634015,490440443531360,477245765029985,490439906529378,472846644777059,490439904563300,204533591281765,490441517404262,486042931925095,490440980271208,490440978436201,244119770468458,525629111111787,543221297156204,512434432610413,525628574109806,525628572143727,543220758188144,239722258862193,244120305373298,525630184984691,552018464051316,521231599505525,552019000922230,525629646016631,31947657336,33021399161,31410196602,31409672315,31408623740,33021464701,31947067518,31946543231,31945494656,33020809345,33020285058,33019236483,26577834116,26576785541,22281818246,66311590024,67385331849,65774129290,65773605003,65772556428,67385397389,66311000206,66310475919,66309427344,67384742033,67384217746,67383169171,60941766804,60940718229,56645750934,302267762492004626020765847,274910391472280,266113224183961,266113223659674,266113222611099,274909317206172,274909316681885,274909315633310,257312835670175,257312834621600,257308539654305,556419732115618,547622564827299,547622564303012,547622563254437,556418657849510,556418657325223,556418656276648,538822176313513,538822175264938,538817880297643,279308438048940,266113761120429,266113760596142,279307900653743,279307900129456,560817778692273,547623101763762,547623101239475,547623100190900,560817241297077,560817240772790,560817239724215,543220758712504,543216463745209,279309511921850,274910928015547,274910927491260,274910926442685,279308974526654,279308974002367,279308972953792,270508584964289,270504289996994,560818852565187,556420268658884,556420268134597,560818315169990,560818314645703,30507002302834934255472677865918666,379611858025047785011482828,3723878398533908715133967536334,275659881476161254932615375,295012731564574974149791953,309522645737434884140306642,295005647204103767823323349,30506011840789485172599468301488342,311907879299243541086212312,23909610725211147210969,2416152795,4026765533,6174249182,10469216479,36780085473,38390698211,40538181861,44833149159,3490025705,4026896619,7248122093,11543089391,37853958385,38390829299,41612054773,45907022071,129756600832248,116561923903737,116561923379450,129757137703163,129756063437052,129756062912765,402469848453374,398071264547071,398071264022784,402469311058177,402469310533890,391706724319651455163306243,33650680691584670011652,33650680691583862575367,394124871286943072905269512,33945864629959086248201,191337842970890,200133935993099,186939257491724,472847183614221,481643276636430,468448598135055,481642737668368,226526510551313,235322603573522,222127925072147,235323140444436,508035851194645,516831944216854,503637265715479,101210296601,696978715159895089184689961613275071385883,2525699946428766109927489311005,110874169630,37635807919851809476896,305892768649057683332469026,257527913381994995692802340,111947714853,110337102118,111947911463,102821105960,110876397865,3060334074553449714211733901610,114094936363,29856974723800339790458176694391084,25475964284228668315065503156441391,461828554846805744978694449,473913975381508598435877170,2476177510334555939557612818739,494455678061052546466844981,24339961177120204072243441976840503,24339961177119318538449310005236025,22068380863841420033864592079065402,113021456699,82956423484,116241895741,1911609144309572047241520648510,102822875455,1911606725867492890238977347905,301056917940763964056211782,24989077512599129068293972283920711,3733767402735228284338795319624,85080409585215455019622469322819801422,5709682305685905030576451060872606052309700943,2416735832577565334771339530576,36750364204313750999378,85080409585223917500413821525277938003,278084965896596592349352277,33650536567599694778710,31288614639056880046424,102823137626,85080896402689045516132031130746425695,102286266721,113023684962,102284235107,2436495720376259463441191375204,297423793991242605182685541,309521760167592166357209446,28042366043830084112744,229723062631056051436032361,2535609505025548435034754519403,83086161844304760700203810415336296814,478750269027835068952154479,484784271504135513069195633,102285480308,3819501137640591734,3773396000105323967912179667321,37783490022612003590524,113022505342,27747218134252147839360,2535609513438380717716632736129,37783417958417406103939,309521760131528172886528388,3783299521305122794240196153733,2535592580064073812629827588489,470287788290532664729211277,105505984910,20771653705709708188292620749050257,470277161668759962972721555,67797605706495997883648211980384342423,309522645683378482124132760,309522645683378482929439129,84567036315,309522645683343298557350301,2139382857244862184151906390430,2416744297419774144189433156000,309522645683402684265075105,20771653687573164220604610439745955,309521760131563359674536356,233350725533615477018628518,696981374102704108421036125896660724355496,102823268777,3763492480381354750471275680174,10304702164991478401066422056653231,111948763568,94768894385,301056475002715806500065715,4120019211105230444883934450101,20771653687573016646671820025696699,3050424501049752422387882791357,37783526058004213338559,102286004673,3773395998924588214412358717890,37192671763905632932292,2535534550886862543083012657605,111950074310,4129922732009881355041239863751,3793203041324257920268678074824,102284038601,3773381483992414502928971338186,309522645737421677652578764,2535534550296548722723844035021,284130628156466261864092110,159526589476767630189809071028414845391,25475964356764217491936660864537041,3525797111177821447951515521490,301050276302176920407773651,4169529558678970041954773570005,114095002070,102820712920,295012731672674566863458777,3723878399419406515654096589274,10385831768338971542009828030419420,1881880445346907620353327534557,101211345375,34536232493505190302179,2535609513438380695726400180708,2436495720376259463441191571941,2466273982050450724810612576742,308303240906033336071000551,37634654943360616010217,2535609513438380711117683921386,309522645683349892941976043,309521760131528172617109997,3763492480381408740881655828974,3050406367162458202950262493680,309522645611314291016176113,691534197451538212190534726467527252087285,2535609513438380717717438042614,309522645593277903078920696,33650104160455031427578,3525793483219698919142050632187,36602664210315653419517,23204007592449161808782309384983039]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 198680897388694179999891526481591987945602336546888747034882075502953474843833255248517644904327473134295090570168426376447953024256291270745788223662376250936049864033168270886003849590958120491107016332757159225514167950552835649254439901146190493705827740370837318572366098396702981393581569475493755170407775258449842967184745427331076089740952345665499181595449552590499371479677214558901416485531420988789471990333606245544940837312862803993187502802321607083012884004837194629047974531613604717923244335073909513771796207963814588813753292511937230498337819953300872740525633259074108282162705043500886535657006105808518449268403016356725850386523286985833748177563552467310846499714468648439857988475925552613125389710601471427840339818933297038318554234456397369811508219062179576278291891757219141745030478546111727859929862687398604231202766512519181131901967591710909904241668213739361539567653377591340083306990378936359658290455346614635336307799522024119122613775892586202265543493165163813907952419047450702464821589544868704910649253504680997788971758887382296107162795046511483916508701973420986981630622591052595914615383977368751701458416743632291866407581537188323346883971444417441328987203982877063928511606685227578941084827799857916144629789890144115065036085311110856072837401462395611417815199622660876787312116200404427397195810702991624685469126295650173767275221321768789033459484505977859761254739519087097976470120383915681570538479925528867814611280564678587321870908814884653201365775409594868240719211011677433170086403913021388851281456697228640557404696139929215687199231064477880012742345523608921349424362123832949075119465169606933561122771776011018483452631633788986507371350068081076092187296372080604144752456559819431188775641625569204036317596694737581817785381965635952717860569300803859959118098046952867874547385623760152639757942051781760715175776717647709578538312930664223922474689159741658648978189608710041154676729295574482824701727920325808900126328054105006085522871190405121606509694746956602658836625274840334957906550395233774167096156914918484116373068469142829421868207010838006701284980505985887225492506813007601682121082963738761581457121023715065277703871460957604104264630481890099375809274645026752249807456007845198130285530892392960312525362388426814368615983715963066354938420364297749230446670310644121954476363355913533515045259351736519389998758552840101081847015967721236612912301994096816615421591273493323253547432100755727934554611535672791149996841003743825576738524408623521544529963746100488483014238702309888631690570772899499527135369844804066143505498086115002364698175014734844878338735862296499798361238789052011070220434100469611333270923696938720886978916056463246168013963532145767289412311120667013555847165953359907853232246545929270820593876556086942546911143555264831966972711957997136169024289935027621325289227811220581196925829994534261505706230422764547908743274200509602956029728072180254368554168137154322301974653080601647140614429419501128409646906671439221556619725939515129605282527389424348235968021943358625053110781615927040948466623615894275167914667887499482981258201129215412579289338077228912191991526309347546333403721302896390854128115589242270767386908313790607636466390746007321146231004981761090728412889148030131579073480816314053916123391584749565419241013663985345341412922358631016259587171374796039859575522834836975930997074485909587945639021030501747542547764721963643143103412161464631948506723200554572906016203053016044383793320655036819172160625580072192508539600769061241747948548112032362201513610954945570966458545187158666768021781521542315125831344899319474374038164953137272310638589292212748270654068137553019751336649067903077833892392191060242249223240241928816323119060277328762088814301114320104027955290578830740943676628960976148093411308380906502386800163893759105685606204268976805369934878689978045137420141273944796206672638956975535638382354522151538462273287141847754932556789044487226666125854257952650047864000100097820663253011922116008845768452844320222877114833040482176690173046542460554806539028116644702352303614741954263953396788492607150943503208660745486308916449464628044995992697174971626079899555055367828758252394075460950560326350690410707629972988071605425264637940755592723650127274135960932375855106)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3654553756333927461526159757825,696982703330798953933988280747377105998342,3109780340941191454815375233544,5397395638355251557166957296275062692178432522,301058836456188620449813004,70456386216624323759461067773664432656,23041728506159402222755218484400657,111946928658,372358007887384040822149652,115170382357,461828554846790351815905815,3367340786149004507199608328728,3050356800613450082208637424154,30992789678531565930422283925426716,30992789678531565876414272769593886,30830530399284500837729454481379871,479948568225676996370371108,70452816175774495827795735522111001127,479958604479581744309408297,70457359891139638563532955323616924204,115168023085,696982703006230821012279327862065770959406,116242682415,3773381483992360453135567295024,1938453072505124126963317885607733932200499,84567102007,73112570400034631188710815710216786489,461828407164757958756635199,3783299521304960605267365433922,2416735828444972180940004954691,19797899912666431536179420566295108,2535607095586705494845100036677,114097164871,115168154185,3119720129029576518541408604747,2436488466673677722497690833485,2535607095586705468456820970062,27585315141253940271372237661835857,2535573237251068093547833954899,2535573237251068093547833954900,3723878398533908688737902826071,116242879064,295006385145928715806052954,2535534550886808506484554240603,1911609144309554043844301951581,3733780710070000138483015848542,29856974740725743914825768682164832,459410555597551108461859430,309522055369566930322854503,3763492480676610742045980365416,3060299007143878265344639767147,170161711725250023999448101722733056624,84566512242,28558900509164714133691705498047092,102283252341,3773352469772257303688145932918,2436495720376259463445486867063,115169989240,3119749143249625618192473395835,379621450313938518376616572,2535602251470702804849449210493,28558900509164714133691707108659838,23041728506161468258095874416710271,85080734083956028483959120700346536578,3367345621852282965716307153542,3763492480381408725488492253833,2292419178002394448254877134422637060821647,3109780340941191465814249509520,3763492480381300654490599133841,111947453074,3723985993964926174641589588627,3763492480381408776077034001044,36749337333016075899543,27747218134218052375194,295010370093037178250171035,305885979580639835958940316,114094019229,113020539550,295005647186089369313841823,461828554846790343225610912,30506011840789780320504639868670625,2416716485041508486718147039906,249922448552422044946299815446302036646,309522645737434884140307118,116241765039,30506011840787714231125196656087728,5397335743342004957008384139956039195459457713,23041728506159402222755220095013554,105504740019,309522350535497500080345780,2505873560773080458285393646263,34831632655246777520825,3050424501049698372594478256828,696981373615926283982748220930853237166782,111949288127,2466271563903663596975080739520,3733767407458171298338078069441,658865096222756303902391921652823510094534,9317956058027188911068416241286539404453251273538647954126,2228553225847625515833628431056,454574999821002989960434387,379620269776376397172642516,37192743713720954688217,3783299521304906568672933286618,3654553756924295329479976162011,696981374102783361978372380764608531010268,116241961693,29938104371886057809117016161915620,114096771813,2436495720376259463439580762854,19959772940113096557003625862894312,23909826915584906826474,297423793991242611088888555,33649779844097590301421,36601258895891119215343,23909718829193849737969,33059484033738884518644,23041728536384761322409794609124093,16772098722737419833344466591986353492928369406,4540129834176254720,23909772878986988360449,32321614270791040504579,3783299521305050712447506158340,696981373615698460698393135481845781009158,3763492480381300700669818606343,256314707179050564649095944,4090308651047825020622488965897,37191554706249824998155,3793203037191682791817545257742,3773395996563116707419159270159,32026394321216353145617,470287197922664710911759123,459410703171527897864082197,295012731564574974148907799,33060384698677232177945,1911609144309572045044376441626,2466254643221563339705142219547,28558900523671824005096054224491292,2515763782460643896209788113694,2377097571032919162774279688991,2515784337298918592861938389792,2377133843235266624495679705889,301058983453581488350827298,278084522940468074709783332,2377115705658155273129506902821,2218658173032152630233998299942,2466258271770738309985568297767,2515764992124405432539136922408,2218641246004390487587191788329,2377115705658155202754320274218,2278072040624234737382498505515,170161387008599358048277781373330395948,170161387008598150450893989014234469165,170161387157173929478096797224603489070,2466254643222374020623417742128,3763492480381408751883483222834,188758245818256041771140290495912907572,30108185147923100734261,32174472685761461818166,34535655966782998516535,33945143970446965805880,34535655962384952005433,31583672463447323906874,29517817271175069602619,24795162540335207420732,29517817253581004346173,30107896891158669955902,30108185147923906335551,309522645737445879256585024,31436639013189729227585,355432160788891122726409026,360275537912893099765470019,336094070185633119124132676,319167042423459685991584581,423138205676134613663028038,406213243949297436000260935,324003336069786156507730760,372364058473490014717514569,379621450313938522672108362,301051014243997462827766603,297423793973223807016080205,2971186666981249111185874326350,1257898213499540007081870234447,1267801729533547841065361478480,3723878398533908715125376586577,3763492480381408787059264885586,3723878398533908730530352501587,3109856503562975099229216084820,35049271596843900279592537636475733,84415795567524424396280674722102874966,454574852247050402700890968,10385831787687244639828752843969375,493256788495342665231176544,493257378863210619048629089,493255017607924786206937954,483583611051007752809288547,4120007120223468589941995541348,4090272371908672979719595070310,4090301392622498481251604566888,4090296559280619463344416559978,4090301394983969988251246465900,4209143638755366494641562391406,115168220015,4248735956100614165207198208881,113023030130,475112864947218479671546740,475123491568991181428036470,484794307758040261008233336,484794898125908214825685882,109799248763,109798790012,109799707517,109800362878,282920816586794549789332351,282920816586794547641848704,282920816586794543883752321,282920816586794551936816002,282920816586794546031235971,282920816586794546568106884,282920816586801150348759941,282920816586794544420623238,2317687329479345239639475884937,2317687329479237153246808380298,2317694585100622522853365126027,2495970040015913428738102268812,2317687329479020945277100757901,30255578934535570723726,34682797512225863111567,4863988760683451282,25680894517037350785941,25680894486251025208216,24795342688717003559838,278084522940468083568153506,2099749430075310915933848212388,2060145022143449308805405610917,2476148492572930182314990343078,2416735833167861145145346495399,2525695107773648276458404778924,2416739461273719756116578145198,3733781919733761615448401384367,20447046011897116604632826269275057,308312981777792936201655218,30831778316589461103425851427263413,1274152776638947469095169823401965896864694,37192960029468036305848,167502525477800362327216208234809529275,155537688445777277236064237862169875389,295011698492852656843920319,460619628919076135833965504,696981374102832883205835612903788915725251,32174472685761461916612,99064255429,696973397598874853089400212353379520746438,664272391165903886098524722651838063973320,4169536812676645655884195435465,3723878398533872701730917553098,279812878904908069674180437794372588493,85080896313483610685307660605618066383,2416739461273719753907621893074,268409573888093161519682516,229723062631075843718976469,3733809719270985422684650345432,156867889997223168094090578797234754522,308313128739137215874208732,169496610900009478621567531819612771293,26714110365535969743839,2436525944407211570107343934432,11151717557364347468128461730913900002324780002,94767059939,411048357058066173695497189,218840368692951995351569383,257527913490109977001726953,696982703574217583366856799374141487027180,277154422952952319775224271699651990512,373576969906822835255120881,37191878778482661954547,2535592580064181918812093322228,2535573237251068093547565323254,3060342538067312729345789694967,77103986340849304360926145442464535544,10304612958346393861710747389563899,84415389364680805606876328701983331325,3763492480676610673863373526014,2270600564091858905284521193830586434851839]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 184880468298453482201129265745483735826930818817011136810399382420623180105385339022193078114843656994207643180739158350755483765014035409345335048017341354055315428609737548447459485014994111245805451172041102644529244579137015050348132496402322214217538648953668280920400600572668491599847046474738464293967019929134660952121026534898691028091135918763278080445513273042593266317900696247711393152600406229118259078525234397361656013525427536270656544646116850841087209878796391902800154599123712422789472105211124430549774455831954443929603923381317849438185033027868400052239224741252817196049086480777917723934877593697952400293263422165298659683967768478736672890060741229076306837105376227240721877764719629434558779357148030520284845590179839872550076315318263636265882993293138310451958949747042089782756880876463610178572827807680852727649921604547149866646871698326184868411939602542972033342365714665572864273748970013020458789179212803527076284339964966175253903396535024593187506127630059323276857354983450910200883637004913010002610127816705498008239117590272761044518012778101805893749294844668996948779875910918564856841725035820563179434007164253240568219378938392401009069034200044394860148029833286483251005427308324676177258779401206992789663563159512810922127281584648353001540190887893502402062457907010442392851166822611048066520190192761064677299930144585373326513559663176537949238133352445582639559727046536166271332355460904535955129254375611599739677134963518994289162623590362482195515395713204291232249632769355997152518930555733249887870097253483626713512105439014716636942931358887042133700477086248450240445440913502289381736781825154208946542781568400938024822883298256004820196195745924521075843343333487366261794860095620114345835116377422245055614797669708604593643655166971836691496450803194361323623823612852120714532575150653975172736699273107096743182016214206676855337130172256281585073967540270597425959711051836436419378879762652051916754373737007258314441687760603418110514633198259811734292218729658548849047884082610741364861157555572071810740124245776500191387361246096982392942526770680687838934011301667018486831345937545413405761276682595178433021640926298234768642062150478537364785374836046283230533820369004351610353116799520788793228148962531140426665816534221168468351153056463378741578751447180264930248460874186850355263551966817288075652323647834149502797128567655481861337925820280431997764785621941812348369914415665450517460859767001285170856874925129452309777656925739650184618831740563344738536961620579880066970406473672583333978623338176874093317619182937859505065005822511567107553820291395913600159991564030374282155460297534629945625671207707252690065250928218698329652277753733836278818702782040628840920284904115024489174021267528980088653065260009166269834368760583393640408937939852844777203155054678557633438231802287068677504655625402315792510678437395734678241783302796503833982743462028411841785270899742448459347331977799009219278776533798835591181654474734757734915573646260609496965739205098537352317439775427658585162318283379504846662834656175559058041814363378487592349098948219303468390438116665105472587694821694940053881495144688555910669433096292434930929856923510855192162833370357078124273514698165794951601540915698527087909113404340140004842351852728909123401621356986414831893659707260326394122068995825442203520139750695445678938132225338428820176588072714674830485366676938444397863163120676920953000162923630979151430237293627076841213221893821933373960320017076589796436435633363148375147677770829580730041203736520688079928852016478284661542800143638115938269600812435659717704553260525482243191554941676118483247287453300605799376423844210887881641021399213618520022900978450118438031163272167242933349847120690426809836384406578054584275737725151940900433832771059908925550462971193788623073474106428391214351056816347759005619018323212830961568299286183998330159165920102778170278739306989842495061882205585211429282769395974336209888239796818778735517084355805556794199070)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [13381498030712307042785047651804324161397888004,84416120135610193865603353880189965317,766337662730959671435039281304093029578288854157497353,2377107243177417900350097331210,304682365432396758633714699,203121971115918910366684174,10385831797359241744817104956593171,2535534550296548722721964987412,279289906678997778231399447,299846662153940440689710104,2218658173474874488003027538969,1812561850580091578490465555487,36601637270827585770529,163513705180270131314024230653755331618,82955899940,3060299007143878265346250642469,36306615475246240863275,275660472618516384740185135,27585225980556892053241344731943984,37783490024808610927666,10304672454428764718536550725424179,2535573237251068082550569997364,4090308651047897095818109195317,2535534551181992440460926030902,658865095573719212305854200108931993080890,309522350535433726526886971,309522645737421678457885756,3060328028448395935792596390974,2535534550886862565077272663104,170156843342767539266425800511485908033,2228553227175809090344280790082,3109858921414632362678089487427,1285051119897362037172151371831228910277702,1285053114875170652350454271282865402811465,3050424501049698372588841571403,22717170333585195676965467746669644,31560479239759029987970100188419150,1125473186273193690495435806302118689965776031868654674,85080896432399607344587011642351162457,2218658173031323945910450525274,45677323562231731524274072920384882694458347557979,37045314008291889779805,32911838036754411623518,295010370201160965587342431,1328615238961551985237876870321291205547106,309522645467177112707241059,309522645467177110828192868,299849025210844260129281125,1350402617231220314772453588674158735266918,164178806342230369147496859491783414888,20122596786517113258000764537803885,1285060426603059688525387742198205064156274,298634195532335740548813940,34831632655242214118518,20690504250582622634824543488971896,276876482834883922386097283,696981374102832883206426034821534257517700,696981374102832883207163850541287111136390,3109856503562993133419739550856,10225193418219527299371861103900852836386578946086748230812,295009779833293012843762849,3763492480381156550297638573218,33101942368427631102561061720888483,10385811996363685016678019982038181,31731534681601819612326,85080734113695610434880810926968804521,85080734133492979066594167933251490991,2535573237251032055952574289072,10259567930148826023601895396076186027450176691,58490900147502390790198005455315539124,2416720116099134423836301366453,2139403405589468602703200556214,259947093583189105867265208,2476177510334664067738701993145,309518217906306064357266619,30992789678531565876414268742538430,3050424501049752422387882267840,696981373615817302942164531988236096935106,2228552018249989541686609056965,2693894148418124077380078539976,380830377250577804051322058,16771554335425936397353465943846618130168943819,20690514167402745472228194331530444,4209143638755366494642367698125,34481304692310739782954165007094990,29856964820279730287453196325000400,301058541308287839143498962,1393962083753946968706122509052152420504790,36602375944750834128088,34093618750726335108314,1782836780018253565551082476763,2535602259293131190786664994014,309522645232919560387007712,3892234614885201898028365321442,2535573237251068093545686471907,461828407020607583086941412,3763492480676610735434146157797,3050424501049698372593137063143,2218658173032098587038469854440,4050661917871631396599383659754,3050424501049698372587767829739,85080734083981415483268999769270228209,3423140386208716021,37193104124854432077048,73112408130840983329384587631895942394,309521759915285021760066812,188758245887610907264672341348112569599,3763488853161210035830299432193,85080571794990405781694210867874370822,2278081712621087464774601807111,73112570400034631188710815706995168521,2466267943767591037377671599371,309521759573011450078991628,17525824341162468728607610947966223,309521759789204022328333585,261155133526676654541411603,222466703393909317098968341,31288920883831541241111,233349840089919731243095320,298631686324746573507532057,1393966071437894677935985379602509270881567,2535609513438380730910772794656,2535609505025620494827547694369,696982703330798934589699265315005591983394,170161387176977338606549291504319599911,2227012519653604516969650643044061765899560,2822654423304230979103673423145,30506011840789780536712617361970475,2377133843235320667691208152364,299847253152285948957168941,295009779797257610433041711,24989127097901136677734560738088240,577178715886279451109385750502753301632306,3773352469772257303688146195763,83086161844304760256977487909752542519,28485195987994196284728,309522645683402684265076025,3050435381382074904257051628858,308309291618259886177228094,696981374102783336583550101968689448752447,36749391391605303514432,305893801954896804196717890,32617194543530491057475,2515764992124333273786539578692,309522350427382521722148165,1663987281658921707677504771399,2535609513438380704522493203784,2416735833167915194939288622409,20528215254729396253992505972135242,2535609513438380717724418381131,1355848464654430051047490749235955831674188,3050387024349290319090063152462,23041778062448813709110373809427791,23041728506159402168703226862933329,549962108707949380422198944963818795701592,20528116214689959200684293831791964,302264220284781517201020253,10225109599637741990550980380364518357369782053277582628204,238184952586128548187149677,20203587744205802834995450542724464,2099763938661282206735015777650,2505877189469289026185352975731,2535573241236087292592080786804,2228552017807249618943145874805,31288416254140858668406,29856974740725743968868964479964536,35049241881443712377145271124759929,209168962189961583211582843,170161387176995477069626962895728022911,30830500685096632955841576960923008,1252388662049933446952602922602210836878722,295005647204103770776638851,30994037593426349195068616033834374,17687925161664587275744380991051144,696981373615926269470767868599715203159435,36749301299813494134157,170161387157173927707209366148486534544,309521760131528181208061329,257528356446190115056555410,33797732162838648165783,3723878398533872664338930374041,37783490022612004640156,658863766021046400477284489219673850254750,67797524626382444011397843746247808416,3367337155682124784364033807778,459410703171492704633394596,3060342537476944929570284115365,34978125583382422361510,27585225986602111447124855753577896,34387757689040325973417,33507541039267740267925912943695276,478752777568851908727477678,2416692306082340262380816700847,33832128924828120125821589575046576,270830671523630291931272625,33060384707474399073714,252571494337839955330118649648293778868,1355847134777367443422545482879348780570037,13630789516704225927292148277974455,19797899940475415060339222150616508,2505894110002662237794240566717,299838398426777032959727038,2047364698541441415172483304642159219185088,469077976774987722344502721,4090301392622498481252409873858,30506011840789780536712614140745155,83086161844304760256959469112122807750,3208861485036234814373688153557,34156845574283226997105035301393881,10385831803404314033131170755810786,25475914801685945668672159140976099,8337122987065711436386981301919025555720156362678714111463,62082439488370686063495192393699869756564967133229562093618878347163109951439278854769193140037556053249926698492,12750329796348196197500427136413996754025784402458970367165999163842266031461669926810644283725311]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 320169653999926973592205549027057445632189726311354954533265213739142063132910499717788592484684630220116925978470094616433772356863554982850316640516050196562347227378951529173357317456587568426398743566053121281571317609731933195164110090421959226878767573153472955247400073953466454257327474827254470957458487039522309265253522351575833238183486025923126250531654006198718089074552759293178233019062121367295706300147406471863698752089616589181554424528565268416971241704449103527052353881122330330220002517915234227622816189372931093656687591074698950368215159097104540900994228984917724527082875229674347384530748876020882584624524653606444909106544881949946882205540233200774199418753533823671560903994587873273152379950003555176594576993739743850707957320822096633939844110708379672885081446878321696200700927227613604552070106974902992896280546380824811945023704265194760869944647851718519025738160163774375456333711655461540636428461496027586136233573438200291503279113684932406311939032397244196213173177076642816397626379544800209096110089419228208235205356426331971582207908513339054481574504491123971766064294270321475981085031049505042851327861358672004919319548397962610344610796957837862553271753046977158271386019785643783907501141299037480939010691610654269329436603440574053355434972265509910737936002884426409646384822928355461988973185725826891985499491500704436448531706668024375698649484522983487927214165567001496036064174053240925507625915585348798989833202040834229229360516961816203458814465540294155839147967773709428031756088621417887291449019379902181897040508153450396340868007543585891676462027080264566215969933002645994950399361417839849278588969347914493035461667008686733990027494028408720002231421745178491595513002956407723227764136758682317450676208071413068333247578518062050342273425995728194103926426867547808355120248688029623492595363505360440685566212769463676194380806109519427989147551328482232143846147405004340522909795959399577207664362612121106417894909852961205087418165447204726735008361900488872721122766475239035138825300384342781232212300543778125672811897364356740114554367118423183399654104414963381138022613983701517149431333972820005306288295968319129343453274186147027908270189348455258228602967107629909697754345986803207802146805131338094392926102540100381454073900575613401330166783034493855133584679024480049455021731367060041840127453471253700480909466879917546252252623812030106143436755655346447566784872382386352551851726473371507341070834529811428453796974312538523028617414738890242456044388127681320552301462536387408062354533680288626172687095049091740173956920243252085402611251003610359962268112496292601507247967138197655572391851865538758136409141565256025985924993449946405802713276837190353818580672744162485314694871408435826367166671632572751939120844610093723824626891835336430631576647741880740643174610400472254359657213025814789268495024187543295290420408881791974610850194551037333434167239135593634047549610139050495618274334402670261157832498736201960292399818698842982827715347269154509650832222627035213584785223870473507479100787831546996926771166315561651546556873410205624621287814844183905682348975517179898353766567020909983590754093677776444661116358120697055401888697186042463681563665566095591424818676185785470341868255682275351207730021879763949018757662955499156495520307142353834238902793579551979488079452055162118882140534367911260316867784249954566523783726948813268902097061735132553886419155311595022154619501072642271824635128435024234909278899388256979846726867484239184802923782092681427280717105673969263655507263396137628375390258954318444543749377395443673165643664124)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [233348511491954676949620338,3783299521305122776650427078261,411053226980487224038823544,34156845574283226654767691946825342,85080734133492976262689068722957358721,3723878398533818590357076350595,37634835091749663348366,1372183344898026820887675790785040673052313,3644784427818549221708359276186,3644784435049943125576337594011,5575845161403293275908102450942037030537991863,33797822254624552359609,276871759909884328860096186,85080734083975374691255843334925358779,227305210955813386277000892,5709682301696517132684382637595283649372755650,37192960029470452225732,35422018535405181605574,2297888753102746234897924626120,39881383658228796870685496806610441930,326708294928299440483630191592222973531851,680645826161727554313344410589044968658639,221259843753699925671810768,3927605124642084561,281713661888798176281106131,33649959941898096776916,1792740300332662745931827123927,37783417916627104863960,37783417958408547636953,37635411574486292731610,31436639006588096059101,2188930684470669074485440943839,309522645467177113512548064,1663987280330666062377869645537,276876482798848542256010978,302264220284781502705276643,20041358196073042928672510986950372,459410555597586292834473701,272040041290279719398938342,372357417537512892522469095,2535609513881102575493447620328,276872497851709278186280682,459410703171527889005483757,20771653702080126085675614175762162,251485055405562098671163123,2971186666095715317053902722804,2436495720228649453464509322997,1267801730861713414372449490678,2446459694656197445091262076663,4209143639198070324804252407544,2525696320241621097392370751225,170161873895369779399574727617863227130,3050430545678742395942117086971,3723869935610413561351290263292,20203587744205210467511671060600573,4090276000014495575089557378814,2268167311384726566704895465215,3763488853161210071018967537409,10304672454429650288379272804374274,10304612958345950833597208045688579,23041778053986333224013949181925124,10304702164991035805239073043879685,10304702164991478743359784409110278,23041778062452503310179474363815687,10385831800987052239343518724265736,10385792185695245956060604315506442,11419370053230332051832299592329028817499985675,19960169089388443691848181800867596,83086648750910034172654521025814075150,85080734083947566003203784101304637199,85080734143412215417198796830121137936,80427868112026271033429461185101338385,85080734083962073113039159651401111314,70456386216586847059251190246918002451,80427705813114802182217774076443367188,249922448552422045979533735536020297493,1023691663359497750948041213714282748483350,1248192555934793988723529972610682611881254232887858970,1248182324174529051580930222212465619796093981994129179,1017711554404873293105251045721857102048736365873600284,10884048715314325628355752232313456145353414434,2337514925536680037839022495525,2228535088418015971499210839847,28485195987986680092459,281713808976379604833343289,2080014525801965732132583763304575209903930,2139382856949714265776266057532,2047290268589032566674952227794537021708093,2505874764828293120124231489344,10036386254920884336812475330580567327205234497,309521759915322405422929730,430393531643407235837728580,156867889997223168094144632988953220934,372367009952535204732901192,4090296559280673508740310439753,309521760131528175302448971,1328615239042711351138387875717699641546574,2535607095586795531661597349711,1822466577016127052733388953424,2525695107773648283055474546514,308304569071606643158718291,2535609505025620492624228816726,680641838234351290371258073467804696745815,1238086333625308026694462642018,3783299521305050719057461843812,37340209683300512241510,2052752064314461085071299255503300124776299,2535609513438380704520614156140,730416145005474574574114663943723623212258854901978992,285340734711847580704872305,308309291618191715114620788,299849025319003227543574389,1306833179064121069555352740368888683042680,3763488852275622205095306237817,30911541116865416832086569659438970,23041778062448813961316353404704635,3763488851832612035582506211197,309522645611292308568741758,2228535090779325313723062818687,4169484819863274087598871451520,696981374102545613409348063619647491839874,309522350535486500937537412,309522350535400734466938757,276871169560024181851690886,18199259295180862886298241711057086235334219657,305885979580635433348994954,165508034357877941549331317120837097355,3367308141019678070733075486606,631635859755516942799583328910709858899855,309522645737434879845341072,11419337375486687477512401919047351423740778395,37488251812312496773021,307100217071619417765320606,3819448340680710048,275666374730075200696227745,20203696714369596246749858442811301,308312981777786339131889574,291385954105731089848113065,17663899846303076964073697593491385225784399787,2139381647728746745968543930285,2535592580064181927614629779374,2535609513438380717723344639925,84416120086088964778120943507185506231,37549733305516216919355087254947757763032488670834185838087652401700083652,165508845664166816708965218421824559046,10385851605610567035968202602878920,275666523384999464892766154,1911606725720009005243801573325,2535602259293131206179828701134,276871759909884336914470863,301050276284162521898817488,1393966071762502398335646880875913449576407,1393966071762502398335646880875913449576409,10304702135967960400221123665074139,279811905220486822755186775288039217117,2535573237251068093545686472670,309522350535453511024809951,83086161844296297776240185505529599968,380830377106427428381628385,30830500685095895032000235791357922,2535609505025620492630135150564,3763488853161210035821708482533,20040902579736923990031048924272614,309522350535444721643165671,2535602259293131190792571590632,309522350283243142510417897,459410260377623521054332907,1339506268869336162189759503726113184815084,165507790830266260795410344107178203119,126290777820636013886199177167057983472,2505894110002770324186908071922,31073909396492041102154636983474163,3367314186239072009213235206132,1792746345847420716211414243317,301050571432061099081242614,85080409377227021309897257387905947644,2505873560773170629253314910205,29856974723799454220641849069541375]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 4658193517538790556211869709909274703853748606654846779326216804200129095602794952162838181714234298146572621785385376984339773427727057812971190939116174694100323261774660735253590356084173645580130007333849670354020309667244242421567137827653387055040400471395963109895238185155467747444950533843483737272968858713971434844298550092115023522771588687488966903503686185730543582824165967161500020864369741729241379390273031937289688485197423895124482948734786421432087232388150145958223108445251724315070256477959476486509778593422982906354481433552681275436158533632829543383866603772765975394119094498322809797418207409292665717480318063484759078373867193344551136786337124458287019081323419928365706034062235716572152885124179228176054206956120950032404265899971275157907830942264649442161879566812677663257839500903471560858313602039725471166169181988351825898044958024037411224930920173619233555721045683217891244728678282764115649768931527256399856847511005253143230732872769525166693500858479160478516222711103698944291627149990540806192998208900416283020467361310375631251277152225225570093014000078830776518498367664032338608485406531106645188337924977926992129260731932710423449198840900252815630408363511886685824336734798580730261985832065204769517322875186457090373885407628020056245353457043199397039363953820901299251926043541042725969134799128749771928545668135332893038078630340883895073510326184154490365696314111510044905395809474841979493836117229373413699315682791921411690838146266828477910058548459473371488117532591132911502564833078959412183971043788207338683174520779502126553666844640997635133999763785895919043543779773000990263004132190729813606500057317845291934724470763598611213663117900841415548968269656915285556996777220785838768443339284757883920105410423349445206574143209626303914014949744373771083691709876231089055878118816462184220732108627072853605238171159270644921244445558979571155106800584118968273437767686060049848583967786236447995202283891461939441979099476013546489459236346556551301268388370760316007426823450004945676671169210527550898401541283281143637800052180132656927854007196330170514113563017191607220094835285360902545511921700704674588387844338346716144390902555501491745132291940041903465006450312200825448598438669978054834278782013625747439730678753284039203683980436418512353921063449983252624419752589153381542810854281810167187995975786612542935959384926670461358596510456413213490560956029565959046298093382194103607889748867797557107613935488744889155293437252441160694345875439926910651922862740121351329923071658208306496156604757221719126670723945516915300216010718395220199699215791855840872569665240135226093577465439234961457992675364591764002082265564020626499173563108441835476028404873973012031007155267273766170715236803186460382986494168184425898834164968110548393441419636391713801006623181722896325446822902147660225297871893779932630123108391366154115729131854557505754324428436760591953267220198815862455733502999910616107345972700204654860176692188040674853347146546162841344436282459061512531901964101713941802812839517048094461678742199713707818339622517688968409843709295293276799723022793176529043051566488654028455906671392674666728768707971471906765498643120308271501420526779426330838251128989217833972202939682233308488987475434011094997760740047762387288246435146332487930090859563140234203965888427928922019069801528055077814960794501021441622554575427056617262986568256490732906498110950293987151623658984996082872768497)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [85080409446566170472139975737039689729,3723878398533872686337485445123,914749455099658364286264472475621459630084,1328619227943643237374851486834436095612935,3109815400085126236027799640073,3050387024349236269293706844175,285341177433676756256200720,11419370059878419647158365545643897614970918929,3783299521305122741461758973972,3119711666549271614484414109717,295010370147117773816502300,4209143639198070324807473797149,9219996070721983798225603072662782355120187185826428491806,2198841455831238706829390714912,305892768649057673128712225,23204007592449162097017086804531234,2080014525801965701904715870424972638722085,4120007120223468589942800848934,1257893375287558382342231791656,305892768721132859352684586,696978715322154330954464206320450073663640,233349692191672781339007131,1339503611224640976504080513083081382500509,3783299521305104727055732283551,2436499347153718307328715692192,463037331867347931431344289,1257864358263297914518566246576,297423793991242610278897932,2535573237251032053753551034639,20365847024664450276893813787335009,2822606057120726298712267987298,6277859089928259661060336898129235251931831472405150079386,2436495720228649482054496197019,284124281611710407660214685,6277859089930132950880932295562612049972500550337984108960,914746799889189085788320324952079732971937,3892286588954501474704605452706,3852672507697369305907833477539,3971514751468765812298149403044,4040839403409636916887861598629,3921997159638240410497545673126,3971514761209655621493510642087,3892286598695391283899966691752,4050742913983030149891693353385,3931900670211633643501377427882,10225313145530185088350671089631660221757669095337778944427,61388644613059327805219347211500925995791365118381,18243686595566799392792119281109381603924318638,31885611839484597423848291916749231,914749458669699214114196137807873013062064,33183686025096262285889276093864369,10225313135298424823413528489881269258615703613010203515314,914749459643373729428114477731924622383539,8337278631144080628224158321598397676839615586908135102900,914746799808108972233562450759506815228341,7493731031867593488504720590343246193558231479,149088332429243204588492250869879925261754891377080,144702667878493523829621409628265713039268536818105,84415795567524424396280674721834375610,295009779797226828402891196,28558900526089675608294316799990206,19797493857452180357076884233918916,165508845783010271029999256279255357894,7493741914255329007830958923515170754182453704,15659902110183866727165924483832272,295006385145924310243318225,155533306890635626388850283329918343634,299840317266700586930936276,421299992196059115692206609676987518450562543557963010992925219305,93547390278533914670869082280597304623772581763574,6277859091757054599034958004563501162304399621630911748599,175078422148428932559518800476207589439310279433717275626049407745079763098664836251916799]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2612590652149835291515823092824053520741690541756446523914742916270250196351389112532472368343735244504678971634796586732202069521838810985373347012146675388645972190033362367315265198374205840481629978008090249746170710871303263697546525409740924392744130968779664747204479732991267747191922618210909957122006079879933235859461269839399468361464244580049540043114032692885792157152643417643697459419911363288245487740618711324834728416734647327101053009085796151780140223856865233759579488427234141863658755277918817521905402763138133501408796162285353845935867153876041424358268770105246774106866026216881321138191596634004336927513377106677969496292643220939929648860545899323113473306807694411660154798545372979111731457806488101198542328462462967274605605602327464752795125332667052839296545647155062293054319477707678361970772084213213012102218792451231181310303485244079750789986090736455626597680171080224163671753104292872093660223264997392433546635484148396773205275738281940369493433743090419944214984506773572854353363063739778955898247463820323206313502592660583574528606910881250520669116245596540255261283714665563530094302116089211426283345296015257016060670615323621247834868219787893770422044970783380838352329400074549627293202738786740865842210505925241716976103601714609707389547626929778448601981731544131231043858336859622948583462071600155723550929667682890770159593453951441163366389325793262901209771613044267378636924919664956812476156544490417062096173641783380707242907523856671561902352515907939367680898088281304324194707142439665030950211897064881256307446078740448458160514954070555397374897905986459076405294072523789726971114925472221540282070239434533211235977036084718061752063376675082739243463858635357530706935554495683854239518510314733057962282240903553638252459615114129045981299532458078598718114406152899289990001889011105765721998374790220935771517334070542986027420062903699081194288568992714081128372679755945795585264280155677627845418641139626360998114562159368001134524582868987429998966181568688978392334405970338663493758528209150785740191454966876166769776142537401276320740219512905709979574197819650460015042655190305080376181822084444818288158855142590335723095044572039955850213933973960407641244290994804233489941278168771834749524165195154920861841983884689466140271886154512263909124592994776480460084272152022001188963927141644223647986144123482778082839226537102847779236723717311090425188695112684817497072619901724235921316015318977339250821238194088661836912880432663862445379866462485378934425236032304383175988264006088111169659445025254053620242809884187629269720763240846696604558655294103725567269010507147726100661583673225210237596713806511269682745552215779070887042580148233165500298770031231663145966086187283131682445870796189107319475839220199793258479993385201247500190013726202739912887583680753675780598414199111031624779222470591584075361697521883973762625551313564279818120440652434286600046462196545283835757420706415402926275053090748601840469571157498989906056980025340087882099114590883782)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [218841106670827722264287783,305886717522460378378934824,3367337155829698736953710189149,766340220938508259406779406501453193766002184218909282,33102090922442304257551995165153891,61151384419650298246720495578549459557,29856974723799011426682504463522407,631625222361400860412625312357990850501224,5174273821584839267129660755574919706605918825,271840755917627272618200858013544421996,271840755442217187708635586353485257333,5709682301696517112872505862614483629014391415,10385851610443909113157687534590584,37487819466750417214074,3723877189608089100496201882235,297429254335577019732662911,664292329748109851069134687919590429301377,344562750344136128907025031,411052931922660649335397000,2416724952245188803124070226569,111663265045577650314176588846922341003,4040782583748739252703300098701,10385792160306032874743317551553167,3367314185206000234111855008400,28558900518836120564490359022721682,32210130306090624194549959415241364,64474454409112587928980013229250779799,170161711735153546822488282946143001241,270826392851934456319056538,309522645737393088470424219,2535607091896906265157354625692,307607415238856311677320831851106488802559155741318902447072289667455239002794,1393966072005891241042884443167234886736556,513810151120622790387407533,27156904261108635736751,29856974723800339790458168908749489,1017734208349350511941552503373588402169571861363628726,2218658173474928531198555986615,61871234369296347493409324442591555992468920134531827483482810,299847252377682208361978555,2047364698541441400664340361511087087983292,309522645611279106643565245,37192671561571064388286,37193104116044648716992,2535573241531253187990619429574,5068746443904024305452243389311394684105402917953753566513707304032979,25475914764209097524507889281866452,156867484299476013837019420812998089432,7493731031867593726221853705652942959599098585,3763492480381300654490329717471,1916611200999409928014089363216950677478115,83313979409967709533715750783880761845693100595940,2456330566888990515666221800168,10385831759876343176705040727317227,28558900509164714169729298610035437,165508034338052760244997070594711493359,10142324030199653918863712181590775,10393312517625525645028862441986194550702742268,83086648671658897935008112876353788689,90989450219105611668418170603328744805164268133139,2535573241531253212182023936788,2535609513438434760912161184533,579274657343784501690655370805927760746330578144090486994442525464,4119722199558414024416683267374632794217448120691477125913,1393966071681323180664251965608642059967263,766334007638658292076918291850356071805533622014745376,90624074787994814455689503248164587532471642135333,3763488853161210035821440047915,11419370059213399812906948604405713355138145072,2535609509748077047486421441379,1393966071599688450619782887212039346592615,89527145450019997063893385914856695398487108098922,1897368297006331097720720117446265761721010779324052308833984390276751835899108220,11062411117429394513642695354778761347480722302,11419370053230332051832299592509175001618062209,28272990837785144447388752705167270590052416594439705672381936387436092317,37635645818847963880362,28272990837787555124174356382977049847452392726541178393748300056805284790,73925427900986868637834923496443363528582004792965009168276411,20771713065169145133757124698577853,6277865077700467805767598774353227601672737938513327299522,1838043842337636181925849172654952310749936032292085582651007723001468155637406671,1897368297006331097720720117446265761721010779324052308852126246618489498899487742,1393966069733706773132148591962064432372735]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 4169017827434080980549831694140453952560426090366184452008557615992354832537015172184410874300925027273680179532707424462968160075824163408544772325456001004826635451038623052648955102816992084225310681417302603050361737503302963602554418620080917084846933507571876603491215777900277914172905401909640746823411575174419603752456765235162978828394009026673824892450586868979717234129012631713523030923258704205504249356097384848232997285877112510613857242870202986324473896333348488139750818796783390230310970306819396633122500314069103726412546240708072721010574424456378756683599084961894733165902496835904293737783972152515597379440356947186921907406068955872550594326086441445186578917359047654000514924599918426387599600470998568317688462054400348136941826944541568956002441534477941134310822631153872428761417639483097194416782344364958299880673590344044806634812035321597794078330170201806252757927070132451234856469789450330556919966688462632013555250453111917617674858899558380353289014552567629092941118231625459555924453865632979803979832804150696192958956086083409348328958819657891806268906177636305916717671477158399976714714410886154488128762038379107723270276503021220520167282449475367316865731492697104575114236120139412546706326076314840418708088203415189585906653019884470204927762195632894623803378193647979826325359031609055827388321200388931697982982202686340466511277098780858553251920968069064303088032633005053844252470772527436742714591854627094468664353477328792084613516861754039583953392691058882218477186114809526750768885252436737207181412597317298726892183630509635008049676890489901898756345855016642691463151600315951240683360427496975114337953049088692131818540968520384698125851487979738623320754042645403071821856224796070254721342524536758791940293707818038645369713826268743800684373237878772772973814798126462824566479432342326777009208374776367700513546469624918591443578001185486456898076573634516257533283413232822414701361823066361609932234872396259810453684889941137292573385660880196840217361955027314679398578558604883091469799802397457478568278097718513190336801655471088182150256540790943416072457633974477836065211211702712365857250217845971282065097604315141301950660676276583543170665931912418842741819791944228279413305770332685842081366799663034662342823299075255298371318975838885648561031161177534021499952513000495403310760868894980622037204605069605756374789852902903590584872893810097288124142858830284043961361991418010937124715900801039819443707045057684511262276983594641450927155938506508009867235648859690257476467080168252119748276049958349851474629144681173406594572234669311907346759295041819440587748024018211603149164014096919705647987204103601450830704613560132162861887483922573130496323788438283539277517260242014339904177875918866909892254878743650978753095737829797786227729603397021322201569646659762706979125463116005800315240026068371408569246473255992516703880207688056341478678073790931253380374067793313259050071288537924216940958768572043248729576320835335978960078888468176336217429123346256329343314806090722985551301583337791256189515835007876527703341146123012392)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [46773628212513748399704158986458145880950144900119,745385575838063110063635502578074215646398613531401445,3763492480381408787072150281446,111665293900631236632661919431603952873,3931900673015845035858402090219,299838398426777032959728881,299840169602647393511415026,1034570063735885040519894489866705799748858,170161873984513550158314809981844856155,1393966071680818090246858010155910054550910,1393966070950968268045935008829224999198079,51428270716537943630484154264007923794089013372434425605692814,914749458669778451954463431784942933712271,29856974723800339790466972788235665,25561261494821294781079159620871798665919998812712496751412625354660552470481386741153,2535573237251068093547833957794,4119731184140978553899396773884080788617564937750646562215,18553619825763923132956177985899067248008806405006040819824982900131175877,696981374102832879579648575971041341119944,766334007638658292076918291850356071805533622014746057,760329427313929249603814194607978714879245322615037389,68302419521928249811921694091566620708886461621737137882996174,231611567839718433709845712243825648766916178509866281876779862163808876142074,61388733837823511052871129437575912030899389898239]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 459119253068928313674220287489407531799254291863041764264806899135114441013355763205522140365938696334377259301016630396921312694186302655291307811829084397977818791681112905072016598699648082777147586059319348280083280910547998609658993177788692093403953137641858936674598556237118798116954914884060071079085053472079313103796381156463520884472755048746567897343617904005529612709250337044786053669066160263838178261266553040360358831852523047465176401410804866509813571635614704671977417984344230892207065406044784592222789457455916505952078882952784015060199843509863199905827109174715327980485759154318944312461839427939356846667040418901197590117154494114293945443496618022265930636930442966801982348095087528232414584137830865954337793635005918320101448324079165722401659451764624803551674800956826604180718140586713338794957386120523646723855956471264934765515171088585234848590830665010710514636492371081423070731704683159269751899868874810084268341828403806930790668237199477739687849461266161063451812328651891148132304046517162648147820415177639484944686692091639289007003805607678073694670529764078820087465831510448108975352985892369051232900124609615542991580114519962582528237352131961695459462400590681260965355343116465839010366322393202320711741920681963722497498347586107273446658840015130625962200896372749891162437897418270950207692351706511266946879261662273648653002709984211027297733281130682929385400552686418634535026316466888633466408601626893211657694334181613993128848632765879572231795240373673796319848706800426152508757022696220263277196744176176310673771948364238237700143146383992434274092416256295731988005609260391672080321690403379338695816611430479359792996934200265364631221044686644811766153648221222655016532135366613958824681435214579575851368857165594451229722110919467739726284643424491642466176541662959175038376627497304719186837185386540382286856080788112962201173868335256196548919522927992829601076285085526144388637791607046397229222853133699227112722339978714709943933020279351187270994015034323439234031395203739889036254274537743023360961682897935543334976426519170186912240437007382743025038172968601562628631463242835876882082698271352486093019131484508768438805367888193691616119676330119332581959389176693917553736628253803039786440655509369822249102963317669108222798741217247996273824853506208127178648602582873850871675568546217864078225102175148497215878227123569333060034053414407138279543722744020074889167237387611099586288688556797867757668879288148939838390140892903383345079316188610425430855172378757737842884564496282108050564613833930011689971121093247070054748117700653301023787624738110619270607438093356562230132209353962866688247528759826026172114217429397348618812297071671283645816109405384891913084351379675460311483887290481268961676667788323475741737200555841621729617617362403630998034425205885256)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [7493741923561791108538737716542493435429002791,18661698726688610635425005127278121,502931884887518183662231096,70709393678579713102296774985930329185429363935642438273736254,30830530399284500387288126004829942,20203191565916973827344874234715905,36749301304219057397506,36749301304219057397507,3050424501049752415786249101128,252571818856393613757007678943158771569,2307781390870665064049204207474,301050276284162521898295155,297422908529473087269969780,31436548934595548847991,4107749086650343298,2228535091960331296396007841667,1257898209957026416042617642884,4107678717906165638,309521760167611957566513031,3723878399124258614872790278028,257528356446190115055902619,297423793973223808626892700,162183666145628870042725544627421126562,37783526016212301488037,170161873984474864384387088469011472294,2535602251027890870691969638311,84045845298562189888819130682570909738448865992619,93546855033417257203232485104320643388398434459565,766334007638658292076918291850356515103852143347408814,233350430385732287898361777,63076437902490955397069167150305618729782293691278746078879667,155536227617059017223513458184738316212,459410260377588336681721781,2535609509748077058486101319606,4119731183410093930754780304719981262356803111045466103735,766340219555862057097880771726238660861803770848124858,766340221161515711392085637916810376492485799278714811,766340220626297826627350682519953137948925123135184828,766340220893906769009718160218381757220705461206949821,309522350517430324744298430,305885979580635435764916159,28485069849815329578944,27451998048305802026945,272037974534283957713117122,308307963849053923833487299,309521760167592156693438404,19148862829525880595339284495736773,454574852247034997724979142,170161873984536521077053061236541104071,309513494891216874286915528,18661936446234411703247100628443081,1257898213499882300444222693322,2812717047605735539791866273739,162184477422205975480760238734799282124,1257893374253856096694876151757,1267801728500530172937626361806,1881891329073755308344841183183,10385831759876785952599403114962896,10385831787685474004658636735684561,10385792168770284481455795869622226,20203696703488673520364641367891923,71786750255154611560057517348058439636,253908023169185266345754480522927448021,249922448552422045979533720134267871190,1393962081968589779969775624883709890109399,124235132778921410630245824107710448027714759892952,766340219020616948414320657510895115810180188821430233,1257898212762012445133373874139,154872425163154432493524769242571087837,155537363788557406201129184746605387743,10142324030199653918879105344380897,76534544008192395266816490459978585876363383144698889441058786,4583707678897027845342767400986860312918868455303188785626427817140196,170161387157184809810473328887175847912,85080734004689179900673186410368114667,28272977267301024572880065359153329234702946069693157536980667231116369907,20771574454571847228485156129972214,11330128924918307288122403808780751333120450556,24990384907858770155785816642592766,34158034048709325187409974223871999]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2800998595141313701253504490890432068502609134829125915342483518791025265342744538032849610929242054471508159963504083611107982350361648496052317310112079917528425642378848750015741045454269600141066725353989867380437890906813312615079509678316714825735871002607766915570206652124011945511301036923949836874501418974579661490312580609017239710169459601891333191572170931160027609363415912695705300598725326004414351831902767379042283729317821912067045606319769522501879277567267117006975767607898691034012466189160371667438701538624654229550203472406945850856354927591416975804348520491087925722268482689175047209780567306258650900491606018901251270257559392818642972524155334822891753790514014195600833411777795005549219244141532573082930612695389453822850346815727326531875189957883270630163308011340399469475929232737154222050517042515653280503413499573972109772623935743326823053667508286208078458117059550693901765750060866600217003103935815520299489130946519825203248940273912245483344455600379064126509264065467336108228196242517098775154628004695922796762588062476442140715500611101001322511749102890637048178742890488420507996628567106371829626551820730689555932603909776523452964133571134216474710992373000687634538545713125198685656642250390913563580568656745234350006673648744085559267991348456318907768382791131285816809156192401817801173701031854911999827129980116163080751427632533617277544155019137047896620333354358693802764911432836088594136025008186827543510699646588255867510485504372414110526678436283894949238234607623489923639228430916145359081463322205246099199924338929880441051928582062212054660129203524519917547133579339045932526859967868976996689072763255901727392646853753211151045866384553949553115061940912993304361726141696842170575084412141647655066626150385555871839708902242442549363487028878545455347384580358555138225577993483838394727588541832089996377278304666896546560998955667031168796800352657475952240547774304944171493302949085919008782082797143428719336278479267659414404390785588001727139353586535273131581405997220442924623576538136569103794226388539061467584605683915922894410017494374626738008854025859266216060039450653909073343063727864125610584288549909252884774287524236762113997849036560816909903521767522858972786073824009540535351635010916740889050716890672512072339092032436627639518173173219742908224666151048687685049762535665724742332819526194191001715322987521499885071994029121046617770490440085518154703807370903090327032872402478547087039254398159835894019871223717172486223144757017019008437795084996957128112401442449746370620304389146459455495608101431601197665039109393812339366808629902851374395873210274734127883867433758103185762495908528833327212893762357154546224571107075773399503598238311156021648874792375669666423270071485601471399921817353429760579385419459623565198972126182270837871906992831978558776938667883017574982401923406702351230228487385277380579030341949678281433386455579860424695736529124358898638017036175243499008774825154703092426057454955559570829999828436825393443626513869882505969405119274030980193206960)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [309519988901836724865343496,1393956100524025627040793494126047630991370,2535592580064181927614629716135,10884026937243897532069148304969246812118622427,421298986486509786858479550378206380885740013546254536893556236543,93547479476068864290937742145630604192422403776773,155536227834943719758981676160710353160,2535602256193159370712932131176,2069085621009592331834049298292674751537521,28272977267301024572874077952008356200145556733226318232926606066369602035,37487819466751490957812,1393966071680818095082561144479445589172734,1301397302636108138934989918767534231003647]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 12833052134143961034746046694282482544790794459478213842285636555511616679461420902054862412079956957353815516486083205629082940898969344789017043033468286829987001989171785172532523769703196521606649543189123320804553110539891982761439836760569464711411553160568375740904360290917701752331112426346887734144767831263127848017968413249497161350244846013252411870955336463631027858596514443306416719837540993769540116756013700179664851437553101138367181824550427301154746321700560266052091685333577168642361015520193700107208697554462538474628322130717324104610800605664628414709098914864370123905841212912641747247662654748270976360753949499537145932364961101491440173087298298707455350451324876465121409324244628577410290225688332443691292409498991417236313848356943554525949297696273396128317196219774036698109233432170384948061265604823481284625023967239038548065551717564272783878705615801903178594775198462191233363376927577054202928901830637465806985843149600986669316766823447422413055279284069298496420030654591952997054040047525871796107246730932157764719122550335149815384145029388855251359128740777122442757985708036945521147301698209170215779353789496910510639988841951983836152854432290227407818509962778562648867141580625256378213569998573154467595910610700502550990516882388681309781850918027287311039163940016517776450723507988486731859296188445538002473999682272756217718894004979564396714439496881143084683316664235910853924712713671914453498226947939923492825971316283722915311652975633042629891011575385362740283921315180679750372999745060591058434398618571331326476248101170577118657139387608599466438501077091100354322483666847733704309697320716563990434768532017961776267700898216294942865992703898442413371723416743144472290028876531486976722532578098892277736700033758822514119045091749008777562306000818452392148767916780297817246982177165421400216540110624773483068088587267706810356151448416995166463128077188579691806410496963234860194494866191886252419287859897185700976312906155745081066870132610833272166520490479516693561135511081850469597914397491925178730853707736059394959423321923224237462622277806400025211789653845919785241141074792485992811224123814412102255128314071545298569562459687965516197777384955009220351470801431054911282777471947321921692191597464406501882858711565318470229613986630785807504878510777765895752530191720624089801038225025684508416665593470141584697493999759556874632107134576709153072978326798459140840970129655291187685589732813644783297684546262334716910139813995952509946226583827860291917578705992124771194718639608478052506835058954034582200009038414669383728764411985822671403231683556542727553709435931811609725141346797490089252121399246650167547789891767698511013251285563625095501748683155704549846013777776514445890787813724990180841054696285039056526274134498919042705740199201153354397)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [170161873865671311404612835625621791236,2377133843677988482264708948533,4468072241212072505,301058835699517911549026874,2476177510334555939558418129467,37488251812315718525518,1267801731894731082500184089189,169491985906422890026094479427348210306,301051014171944261736047253,36602375751213432480407,7493665687683042392767060768374501249753752216,29856974740725743986942751649833625,85080409585223917352839868929964548763,309522350535431527503635131,309522350427358332196889278,233957758542908038501125959753068192450,22717170368644487167647482842391253,3109852884902137712962876285654,64474454409112587928980013229250323193,20771653644047259471552534679921423,20771653687570064482984909050487575,93544713900517412335796699365504709580861918323480,151545622566535788097112253236117775131,164844231250270890557362369942523749150,3723878398533872721526152504096,286547594045645037872882465,180784176036588914836150370941794525990,276871759909884330202276648,34978125583383227966253,304684285605361614123311921,1990845768713845480738013848370,276875449258699078823486262,10884026937243897532080031589239174628882162489,259947093583189105867465551,276870726603950640061490002,251482546468226288100483924,70455412472758985807693058785398694743,162184396411408589521477348556355543896,309521760131525973862294362,421299791034423743630854029125721074500782386417060185057732240219,92815345869614391653378078182225040659342951719775,309522645665350890280362848,2515764992124387316982068028258,10527198656584770488347143800972667014855533422,127329563061021381470258116200123379163394243067603461959655280240506067674333089310352242,24340010752750362258767647353643895,203120790380165410546000760,1851340784626054464984206805778353072546681,1677063050133865967326420369519246767170429,15416473547005324375427447540622209,83085918475215905487503445102160290691,7493540445160713799436724301084631473301103495,24340010752750362510993420037792649,1393966071680818090246857992141511545070485,1911609144309572045044108010403,165507384894864844945265952432606913467,2535592580064181918811824890850,51427510458053834214801379060468484908196319220417875376251899,1257898212318335824243342091260,2416730996874286876269943759869,2535573237251032055954453537791]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 668688480921534254512945571029646978004133552677454416034182529592620874851580785474883435333671267678184261769797503615613343112495700353617853194686094240045293411986387873525226244368268859159510032578642531286188167469078707480761933446474348676069479751823445511166373056046233435844006230395877785397715934320742135134270834946919635027198548666254771472997555718827757078772735165323562192827419128051603013280345092393106422327259975013421248548678523756624358654722797163727111982082463437551806424436100821276593332704709393088182868658010353309854355894475042523651650618995710385485424968645535361610965258251911951155510459635225958910485868146724505978623375614536337241345736513768543041774888857751531871031355592813040755891493998342843028577828660698045518739951367218949474028803339871476948804823078057685476111727497663891167889037028204493275562171170341905993319207712202093973036151148860127380150183891027782393965306462896836536387943894797282120866713126970304645799591310915470723019571815625406042074068723629967568388976887507655567695373460787422371077706430082833879461014702690541969715569717197691637747936366750149687030005470006804455114728498766320778257219339513955102694688465706689791387686334831048043913903183991714149516024338647003847434087844640322098444980164753778642101910621211107737359835657832454169397209587291541541771262441461047260262702426040322513810990081440992494708902803832361187679191903777787687703947295893087454828256528575778130176866056269960095170553941420707715005293397923859979042706019041305707198618326798235641363661762572427993477345370411096708395427462637900758539569052147064390451465615543130942757376847427068088648591904865298308820040758668896359534517864742450215488238268018532620031746243268191009810852452555312757282081811377508028840174737503318719344277589369104707265398258341326757682967520253930740332193704951715046726735497176801481798344998555344114572608773013976101839343358050117620598137222325097181858848457208106228519430125414174273878412366281711399938301723806467597686787643829687215599158978514376451039147492946067687582199685463158845725796029817745514942504048936570778995003017943680195462505045973298349942529173297457156763007566439168488247427685141739049641545096769502967637335706599193168687643545657131486604799268833428670702745495342900663006479345329120225248758298666959742743280478086572148588393488110401330125947428936116100885616145564902267867717830127357870295349141040567269482172769494667063716678235111970649803459752653383038694222689977992158544506285384495866442193415960016484090532796760379340202173352041608306365990992336919014371214752445053048369839299065183437718016551646057262320708599162095301479259881972682421793448277860616778671531665391764547703613906296348343037537531635734397988469117208541375758417552523977193418577241476836855713826941362199233384979925528902137330125583223942127053667575033137986137848564346355373497838788519522220093836897996276097734236052663245410912320473502800687515476822050081247279712779388815820173799972958396061613719696913862052128589130235286488771394545865370767304448313938033814700064)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [914763418403538965773321436478345732596739,25070019022813980751505098938033159,1257883703437594990024479646731,29856974723800339592255804840256524,2535534550296548722723575604264,3783299521305122776650426033264,309522645683363088960824441,170161874024088945641483228468768187546,90623807119134153457314200213413605681586739881154,51426750325299057127637549833635856959207752427208693817189707,84415389364680805607074517873792263556,1663987280330720101150654735749,37634672962157171811719,162183016791570212783332261956053378440,93544713900517412335747170883157421238153141724632,20447154954256502023191889649477082,2297888753102746234881818404315,2139403409131369572242070611421,37488324078818039473630,421300394004129966766758171191834051841626248580763339739980801503,3763492480676610742041685403104,20771693327044077426245814973638115,93547390327539896232956552925213566859041695475174,37191986864873718851048,1328614575402259205255085142789941920671209,167502525319324692124102191981284435436,297423793991242609478182381,309522645683385077314594287,31731822944967077963249,379619974628471217819821554,1393966067137508820218091434446491894425076,169495149962336777640959191223735952890,51227182793603499079202024672065237693130369201916177707967999]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 3584851871757620903509034324543386869320449357775027475375543721259745383778420748719639713136402785345687079136846278732314058090646080202522514980252305204785124680851546463989423125911903976948002473689606309890268490173167552950613068342776853318706633535967107754464906383665971379446100903073408128768628817892189497564048536250704006142174979150950181161942762766996612714605281202949561094985069824301860287939766697854642173638741650371253164902366327965777305725878705685891082532741943208966038829681463255930851429754064387455716606313621906951526841915906517709814013525954622808239970543283103098811667336959393915531537931323731932405422213149466079252717556642241107246447954025260914625553598958144946839196006656784619483587289181254253497650581312920042717405442956394112647615967507449398389563455283589669526752505541902590835249608651207222639400935381773335239547276139533061069404106318779677562940698187321695221901087678943127096779646302640516877463734109630751118277882356555179622183575655496683468194090587617167785012166136723023211915801964338774908090817164585615376567171808294316965581525131186221847430138879894939032777678816819854795157709538313017693570569766909158282264454816336412828539717111057704883653130046131632527790515665593945088714487831416832521936694583055204459344968157058960346765939063354310232394254892585739180129405672704238906018649100319160308089708115100772445889928785390187971887462495975094106948599200037852909473386258605801786417898973115958338740408212206881179886093344977929442734994563824721130161674911234254881539695162157905473648339364555391968064780360230960496207364479494428319646129776473303129044054928038364653548036253845245876259261250146768695485014909534756041954549572582418622375643151881394657755762482326026139484272543397617754695242455372251389471528304067705061194080063654363349757698582167226060330202794798890187649965218463666133755279830895979728576644978057200976338239098995304400560096495386949121765895221546801101862879483019836449584513858503798376893370830020133863713509352843156993630135827801783717930543811469732972467235913956550455692876844237393120113928029348118178785599254035144431505309072720658161710439059681067856923430682531617840528874961171329242772095425952294487404366775678173264913117163428754370127108224008647432876628946811168194201390585646909654123770164027382165261078664124875374199248763914552116420062923489260137987082757535041047884491329097807221953439229660242502893313564417707462054198484847686224542824500684045685946855699653438890991084842608724082769953130529440150259458530861139796316849916717166236876028514941888269772899721141539157462510397102081394189650001491035524620854714924240049585868522183064324788029334125906479075189147837037739643812874414434271973053904974613621996739168959987149454962926612313717989856329309632210062553673857364868585486387139170313989181202580031165039247944)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [93547479220145948958225077952873320293045550098054,1355848463680686174829059066782514700101259,20446986576275353113463674966910605,22717259500327315715027275579336334,175075022477889246010534039168206047715990475490832717805637463790889044882674076047156882,2476177509301538271429877999254,23285474029140240721545706242746010,2971186667128732985183248459420,598938176717083698697919056325898242926238,309522645737386494085801631,279289906697023172663289511,3723878399419406447471489754792,4103816290599479792122311665905450514641462960,309521760167556972321351348,1393966070950968268045787398847838303823541,2505867516734332337680407635638,37783417923224175552184,259947536305046874896705209,1257893368645937763517066946234,80427868191254431186042182980697106109,2535573241531253205581731505855,309522350283232149005575872,279290349400862145136535234,3773396000990821726650061563587,27585225986601521151314490605479644,1393962079453471945449130792832869212628705,301058541002038669656860386,93547479546820344434604454976288498408165731116781,696981373615817339209939120385329359103727,1267801728500530170732697528049,295012731564574960190138099,33832327020622881016240913838122740,19960000754931576289883107172820728,2292222449743672630152914331697530260072187,2228553227175809090344280401660,34156647478486546852604745595627261,281709381649680333206660862,421299990822787448727401802216138783579568235295505012277220648835,766340220626297826627350682513906737188650032632342404,3109858921119466405711731140485,276871021986040802896422792,696981374102832873534429055931778861934473,93544713900517412335747170883157421209565839402890,277154422952923298767151708064971564941,10385831774383895787981550281205647,459410260233473144847771536,369446644590486,2535609513289851920640214312856,766340220938508259406779406495406793005727093716068249,286549217377131292467144602,290177175950145438522714011,218840368746951182229186460,30107896884559181424541,290168320431994189867558814,275659882268902548737271711,217631442927400348351375264,34535655960183509002145,218840368747017152926853026,276868808088453382615082915,233348806801969623220889508,233348806928120990322141093,286550103253192394753189798,766340219555862057097880771720192260101528680345282471,766340220893906769009718160212335356460430370704107432,276868808088519353312749481,170156843342767537052582273907644704683,484804046810152076696496047,494475453367069110094145456,37192960029468032149425,275659880251032605258065845,1248207169836233498951846739487459626295862257447479222,1372183344898026816049610626374013700450231,35422018535405177448377,766340219020616948414320607978780088645321960748656570,170156843342767539266461829307968006075,20527660603183640402255968357066684,111663751843220015171663143612746704829,2327604149305485279923935651775,19148862829525142455316354115577792,13630769658883990516867259380672449,3931900672130203148748774352834,18580598803670650117329899989772227,479968343874004520978753476,34977837320018503051206,2495990595001978371716375029704,1677063049808832362910771954400180547758025,93547390327539896232956552925213566859037396871116,1355848463355920025909220346241205811980237,36602159508052907960271,249912064354854254770968840865172989913,3109777922941762106782305298394,295009336624980509334480861,13630789516704225927292148277979102,493266528664461552213305311,479968344648700631291537376,470296938091783597893887969,493266528736527943417997282,478759418901152393321523171,111665294049197341892448867941690386404,13630829135621776633729820454430693,13630829150130953333196330930284518,13630789515496923997629956281739240,137388647656470295760417030341101967759536422004714,1851247739477774659249869348140098597300204,111665456209411159274407334344532436974,4040839405623516472290869258223,111663751971966987740332351678644135920,111662454066129125075743457971095611377,111664320344970261942849468713617598450,4119731184140978537567837571590087963604757648789274765300,152215023827184312238058231641702213621,2495977296375096620244014639094,309522350283243140362938359,309522645737382094697048056,696982702843813119293798148591810379393017,297424236713100378507421690,3109777922941762106782305396731,153830541076442953590297571661733607580554721273853,10884005129261133516379188413935085013144348671]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 17885618088108799711979776586429773027636466290744110659151630179711573912466824431096704587735037558829379529438811176800875283455985374912184466550904123056878272969410676418012182884800817186521619893758561397713810656522596604882878109645929036940433486358610434951621500469604761726614560450646519112051091230958036933648802868164645946789669538843458972179578401009204485978286041163316625338046981466948594790776250601618056315994798815785438323809635678859183243452899013617813428124024371941921246502138335775630034757602585013442158798963049721821840575910263188904990181632815052571227436478107310949393211354463088677560060518496244191613266135225960876400608538776725395254006439666321333505373808507207788825966601326403207036326197839269972029744488713626867233704962440106877574386373281149232954601753544944360526484706073749244952716922213467574573902650987486058596430820862882822352049124480609906735926118571205919915064837654947842508106128525330332251187373100618576725427840770739053199765144205436834604655287461743262022113189012917730279861115888385490942940631572090155927062462509452650766577278595284565714567044810626765218808588287141388573263104995179170949986356168643197605371154700206020088934520414474533054250839326887701098032754173321495014355381152920155188456461348094217338363559700454709367273128586178392563988973257691565214793679726863147460031309961465930866300634293404373303862777706963304228177062939117333313848110073991719353016461986204200238891029272716291202499201365788017319566119071028283698985018197825159453374643346701831006946776879036979134847379370143168445567673581351168986761124641519696597782381007377191320829902271563917361106163231927274201682757271492607193309576432098873271063887754201144395206379618023210272145665779656209321593805100467140656953030536047312384380775494882404769073562904110153363360535132371140856941036398024873459384708623167720860797819045721737139757306261416754736835964338871667280543177812781505131566961348283895949897149951727900643412848448099217581333484834827685542040980104166783453485499566552842685334787359147041599301440571479387415275025884628465305555270605185374393946887622917199568671774170271664669493390804844655529943368723191704891938222887472383239246914541992396374600638158161241329120904147167455072080736045917663560128407362297253579775012188690539733986257355607078654259817350642575016488077568949531884963850359196649306739649996192305569452445723874910534017676258433788099384749201002123512118626363805445401703705044793743707378593042305501926198934085592143653150339238656428780439789700748320483305007898243961609165050583004185101156401223399135607316893602798392229118960272175089568155724932371072553189867853504017324956036161669316001423822822357305703742790527940403359655097097306122491124613830204531001035256572900511528316184500534883320542729212803064947701340537134990349668894064426344434665958095491513129981527058969897457878958763024691262131917477645393995174712146151256439083694437793823258178867019359762833368378029487417352963882449754578125561142065440980188209714503920470188773621806323142203901562962524077812731702736417028043618705000722531330417952374764714776509073582838866409827003693420949083420845846005151456514776099280665307168336277990457764294719902388076005386381037705169)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2535573237251032053754893412356,309513494891214673652787207,170159439540719244102417565291371571208,245252951054120384636087392799660189706,46493614582774780122341623710305392197835909931121867012872861534642808844,421287938664849875624097523643860909783460179441185061930265389119,1328616569487780441114256151419234424531009,7699760491989922024850794885890482004863099836956261820483,276877220668611490638080068,299838398012595416929151045,24340129601038763005572956227250246,664272391165903889725302217531119676827719,75110144357079076757814538012160075850,75533640721094802847192556043067568333264573338774775142459468,111663752140343758044618678271417133134,111663752279019638812612762310902163535,25477222159454571458507925149886544,37783454024602115385427,270824178864266266725853269,19797889998264751588655474400471126,19797493857452180266993867310770263,914749459562244089803253162246284224112728,309513494981304259997116507,36749391376205698672735,34093060229597429737569,37783489987423336540258,302267762221753456221333603,170161873984474864384369074070501992548,276876482852898336198142053,379611415068972046080714855,6277679483068732554080220509348285728313668574507388807272,165507709661013764783986484940566177897,10385831787681637027841506108287082,10385792185696278973728732050401387,10304612958345951031786379854620780,9817854989305323973027599137679469,7493731032532856681983790146978093553681344625,279812310759717196690323006113727817842,165507384894864844945265943631678056563,1677052415984955215267060047235450716203125,696981374102783355931824569079836967970935,18499667229615485884592015654791292,10884048715315380482054882604492439297197516936,3050430545678850488929169844362,153552027870888401300793483,111665537477726665197657719152327567528,128285918066809520946887028202214566058,73112570400034631041100810131044083883,34387865828215995050157,20771713132870466843808247122765998,309521759789248006552529072,7870416797987819178001300456384689,463037037692317032371890354,1257849847316485728441354594485,20771713137714434443760168842045625,170156843342766330045494309499440474306,128285918037106216363040850162427177156,320390136459569580230322373,30831758495039508588119950992779462,3783299521305122719464814520520,309522645683327904588474569,93547390273082088399223794743211567857553582074059,85080896194686101006411829217623582926,341072159986766847996292813501497557495430883585527301714637835776348784470228,64474454428924465145944010310200109270,166173459632324530463520941146046212314,9991746640932511461941638107644976434477181148,36602375933722696132830,18499657307960841639601579058702560,280504588423245939216591074,33945864616756353706213,276870726603950640061491434,36750364191111018457325,36454369571818324633839,309521759915375186545486067,17526111584358160090940129687120116,3424321361478174766717011132762293912556234240475982561900556874328542,34536232493505190308319,2466254643222392035027027503584,218840368746979769531509218,2119595159429554066603258423779,766340221563206829940380081576651560413579825017792998,16771401851035093624068205463343127789002598888,20771713114738202863038706224474601,2278081712621916259056560122346,305895277352188710889990636,170161711675732423608714572436237199854,305893211515041625350089199,309522645683363088961087984,5174301065441922004403806398920305781714233841,85080896392775852466333774888106895862,18599736241046093388669523465835583956941974011,2505873561363520493802665290236,2317700629729882789376825764349,170161711675730006347497254326159813119]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 16420045439822256840712786516056623310249482736949631697044983316227467413818889449279365022498726384904707857067323551608932947354380333449380323299684619668937870061362003317530887918795753523152171515101556088820000543926905629209164182722704625613701611179281022981456956323641686118468184800185610984756698078596403922577937333730803985488125696270837208786962464685041330431097777504366505149172018438091889137492917381780191539486159923475186660151146697863806070167662246105365050409234011932087984543300698048443853708884291332866459663206407640465298922594527186005928076400412786314119769629219317131319149886061363817259721719235842872503402276502240089775622942161977338836138985584667879509401984007529958175241713712646437679184063467036814610382666101936076845675412631518567303136097312426952306539550498381341479749049576683370847963733858416200871598495280547265079708248616981234536484031368552097210501032703319240323101795631116707492202992318544808549487111406611934246664004506635544247836711716530684398541066803604772326741450521199768838127980858162623465387474723421549479168215713362873322707120297886747613748279017424013030010921306276665799505428520169448022515745020673050083127977678875659441786943032974448434991311428349851737141829521357015116852959390865477523941854220878309940872632278579252183506223576503019011460830261371650075776352169523507137742507162106409960843256270491727481727472111630354784707958445346875817464334685833656211561860970590761998316005452007531701907006125427902371287448149580015278077267314989340972553873893382058335965472052270147273766466408276182656479654524068149862428250661466781541938228866668231552679288975576787601962617627414331124439994852570778087511676312766011749825605992904718387711897204636379749662800509177473777252072200565062202697263867107828476709765723124634074388793971656681207088940720417119503424867049164215475586143801040087526731525485536864121233613386526923042003912241067955837773342846870036565764336078657564643131457016023451854285919315672854345876948714819701840637759017333484081041594150477547725844939921993540624334600869132815129272365188278207937678302935873742071838742622415908667312785252499979597565147078758507096940936550310476836033812171670950686161165291710615547071856479208167585836769702273112314267298693078762133157669195190355761134816220534060287008465776485539408316006932801155306405408915234995853776481068435528446467236969085505801875530905728703817120526894762702953418669299613546215086734798985346837819085580060578111436829809733540796733856744955315434894157618635823945234454324635967802726638942271930946622020840703369237474236822181009719283838420334860022673938799313750946859291561692153985496368612905739805815824846785496910211480240684459632342767328677627625861166785529209031697641305206404087912587193346354978801239430610823390452684927502990065439555900831300383172840659301305600952591601673936304556669282470854392507110030280984678211025729350802069939781269876102180507025427935631789193698102194497064229616020887364338660894846128978346892409138077312946210243385555259983365357718448814288159864421561320688336287412425592422403752708956811935179858389479223115590034696716332)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [20771693319790522598564061775145472,282921554762881441159457281,20771653705709708188244237939386883,766340220135681432259676973400120935190386079500773893,10304583293725074771731227631069702,766340219912673980274370741984763752463902464440969736,6277859092852690210638767519507144954638853347329226746377,301056475002731203686312459,85080896432399606901702925328810682893,272037975092747905303882257,696981374102783342633197795423546388785683,4209129131350365186308995197462,5675490061373874526653030238074388696024930969139786012086774375819802,6277679483068732554071579229182588207459749296499973859946,111663427819896780467389772789094820462,301056917940763953852590785,210377887072715337828149960,6277679483068732554071579229182589416385568911129148566278,301056475002632243613281031,270832296386511996796021513,20771653708128592628968841909906189,20771653687574787299893721257224976,28558900526093807769041019041917713,138255371245836179046029733032197630742,20771653709336484908462598176123671,20771653708127116889442945145776922,297423793991242603572079390,301056475146855187855190815,170161873994417072833907209801005542177,6277679483068732554076232257364326767218505292666620521262,418007978696066255702760104482806007964010555859119010659779390255,278086146560290300984830768,257525994920620128942172978,111663752387969249243561177032017128243,914762087633971090494766516111665257163572,27009258270715322575670,142243623358560248810873894585479998263,30586745259802043801457001245649721,276876482798848541182438202,20528284579370858365524940661467967,631625222361430574600788342190643834661696,696981371668339543485387276937086462896962,9655496677275328908412272786713417,309522350517445710927604554,10348787271748412348677206288112620597795892048,34075567362503164062262327970933585,85080734083962072817891212690069269330,17282524589036943210197275907468119,277157668168210337643746101874524072815,34388838684908397439863,15165421494429920576221807894634995146973391740,265995560126506518563171197,2268133457181772466007695436673,170161711576683920953522628248590363523,3763492480381408793662777600902,37340732067859855059847,231612230191617394566414052257386261301498428944281163610715889837460408642452,20771099036028146418829996111440789,20203191571962488369109339651451801,1393962082698756525701235760132583507372960,736405378759781879891054118000988559320369501997575077,257527913490109977001733030,2109704938332592719011907382183,4119731184140978559349232692427080817927741764135176547252,6179692565038276273792178226694495280253371682974300154815,2129478125791186249677584739265,18661797760680613730648160872967106,2248734769240925425824443930062742910577606,1267801728500530117955602394055,421287938664849875623562240402281360990051516929552570387841068008,85080734083962077393206224299293125611,421299789955531916353617326803770016524115368688156256469699701747,162184396312374597518346098795896646645,2535573237251032049355504528374,132938216032259358608152706859912145913,1792740300332662745948470127610,286549955661304589926706171,214005550966275606895307772,36602538098514862844925,37192905946661630946302,34979134528229899414527]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 10373430426595342969048249430115957362673306614377841256434882326117212712138289174519307448796179596282263769531617978908263651350533095726159518663706292489129789209154981270443282550024000777403510113101127974558391321149510774980192518637841550538617721510816720182441776519468336180054866145448706651921019895958768860388203906488324319398669424615234891574824291055814946146729765803569851070166596627058556228254193202976916309083196677487524622303108058914621485655573650796580216176044982218104536461034264789763444151811438780872129545001304977391623964504727810877079554711785333554304768745348238895813063353694546358037100121107474332555223884223852206921847113986717487136437139053027674216102632171111040243116875015279875412308374170815855585150143796022973834800960156145401507687418076110246169007082905905614506488555810535194801873980438599024036881890825155181885575662669348632429737097199621955519863678402839049219250630554827990030815865987234784704063871336630618478347745572289084147764241301514885205607390053747395606821741232464599482332624909046056481490142923411893343347047801188785154615245684703739306346695307832297781973239424346411963665367602326821051065694992108296093492748374924937062612672594066295854336184163758847572213874363591674744282883607308408065693259370552332070627809421684102468208621102285637714048303274575667098512833947449816934036174883403001887778831838419575652877115842246077047172945061501662820788244349542464470940291334795363603380609320225140418994498821975291882631356533998913618016649104340340700394429074651833385957186038740586758816832910606670719991028306345131187529141117346950570953303686836406451064235861982304612667975070959388472091201041183926794255434712270567323918550022683243213426639275666313595916685050856733562618153567124832934484867555334885940341806117902951597875311532942144657501990907800195527473115754309879158867128314205075813570205223115638785335668552334114753029177529843478857378042144369432348614384212881323061869197996107511206897958185450341722881089747658903296941062816538923434949916226164676061531597813749216332655900630199616419036549617178481432582805422367512969548470395494598274438623414720825365135853045096326333837932352104358587735810523958037483283774367133875654026772583962834542917775478799694962374543020148055206506010096045152413883356390313689657404821206894103250215486091720692594634750232627936650315368872746374962619099947137756910805758201129002405928980586379389406590858062933536631520128248261685358933352166101390944989100612501322785455621635733580610001289674024660743287920757527112929996788761919011314671251315807058326632192185174459823630502729818360463663217937531716290585659826977594182913845895955207177976746677853627954158944454621109971901329482356484237436495422533157777812983248373221073412985536799892292177018084854999091624994075096193952157855473302179375293763118939420453122686251521195047417053155084790896914666021227694626950452905998255529856578969953613967031152202142687989464086427128692258539396755254814969867530624005838269446403482139046371244865576122847963315606209445937422372980208)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [20203696699860567391509100359101440,2495990593821332564853233462273,93547390327539895259361263358024517947293542296580,2495973667679122206547114372101,93547390191412326252667404787784380831543875349510,766340221563206821964687578399090461022318379293486087,2367224278143302737035502300168,421287938664849875623562256756438007159493862957397582230122441878,20771693327044077426245814973639832,9220415127086767925682685063851021525056710612643405016331,11151712102875806282679490307976466837059939644,93547479220145948958225062234476265888649342528854,170161711527160275048301463432374529369,19959772941322317344381643751959898,132938216032259360084288597902396501342,20771693319791555616232189510036837,29856974740725743968921741038103910,499305107032317927720136044,170161386968959889939499793282015440246,3451190793542450181108221873391831769386066218087195570622542801448329,307100217774198551819333003,766338757518979617511402533054224323693874738633813433,92084594898491805178096381069197405637240874249660,6277847108903212231650939193881795325936932568367310482913,33832327020620519869034866661993954,6277847101595481026653409550780214126904028366235493117435,15700944332681862506530246789213440168111812095]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 7002729258926381202707868666473579580966609942737637931382448970022197201764691858380574693358710313001208884221808493480651692303287444705245948691279522497529471474965215172079965805700801891440491710435036745767618049124225577148823344260672049269777309292136472429138453371512717561639643356097796942112780702171331732280853016036606804854852689272892385068860935233048089857321459400603567181148738403722745190117926371664605077450900965326735534426768346953433017285177874513579943738848594914404378238101987735711603886222384746021328987971200667536333019838974413692086671684684988451420949055339610645835213839039542832958776872249367910156536168011378293757087178706546302313778323562849055401808058197057980724206383294547277500281698756289882054097573182475478735579623915327186697270634967597293368583995565655488235286929915160871263351170334941155318401107441953263774169983373435380537627447563882871944875088186607669033917023548489574652293449816947068639477024839550848574917430881179009377205936012627155450393650557374113291015622677492942792174476277712753314985087349303427759446980421613285004370756827245559776320135282127130027757794866518888681442195439936476509593841267024538199093898240440415444512828029875833986740413522377297010841973698932055543242608588491679927501839165471821368906833220663879381784347957960606095707439035840344836397357003210184163866439170038548441811917133085051101319496614006410360660350266214935710382881607874082957068183464438628248984217959400500142048089968064342887066718653619655387899356511427324633080022343116729646961820786924042617806061430042551322797872903626120631604864506021481107478839478255736443351576383337127731795338675452630937376090802407331618013576750881624496682649650197203931862106690396631015690135756823680253463535020019705536441372347885609254674178671532634585616081570104079772999172646941919494020464186537007447925091789174841809859151288044707659707388224794874736004436409689400784698767286371931530810999882246692709367865003780532009374781111288741631274107612898441534639201455418544288233244000414475990593812789724969696963536800110312817902916702367487332951858601582838417092163454548113622273517105658720899657112143799853750912566043237273511476943228487675306815823116823963622125772148959035314026197458731035766748781917154884983717425624265489330450113891084069224995232243214708951066225525417601376373109056423594984635901349658122577023513520214169124149805538517445550825927478832388424811863070750148034055988134750017661529244199194728754522227707617020236919139367301700061000642323430063662725253672763395405912175854395452110610270071960077553971673958594458185309901712518496518175269949304859952141092806578872654100328497068996918975833096695745300082036836513724531296234595705279542089424521582952145617201198594875787045466873606450842465910406253294676201842505839098169648898468204912976325916756663890873721127285361463737921048550182012857480797846)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [93547211611203566590747379523220814671797629660722,218840368692951995351576119,2535602256783455137083115712057,9168718792378057743943612610031163,304685908990675565065711164,430395450176852902573911616,93544713900517412335747167251067300090042150465094,37222684198515558790568457725490540111,691494980519578966802372186125661133745744,36602375751213969354322,10127233428721489976490416576896571751715182606495087668819,7493731031867593607325203254264842488843775577,421287938664849875623562240399622904592402292416173572149285400287,145061531252461524495279148450211822476624902663912,16227809574250410112480537128218345,2535607092487310100336609603313,93544713900517412335875927527575603542340091686810,23041411575373391781799358620020636,153830541076442953590178768108311381674923217530782,93544713900517412335806602885376036578111458815911,421295170572687865160130816898110015545513752034682007172812812200,6277772283674383966042019518416874150842379456380599709609,6277769279556296430734819986166091553388824023748400033706,6277751320624176908599761099286867135703078491649311944619,766329623133746299368163631263744961863065041516801964,421287938713895720338772577750410308536559039875240981265436815277,28272963881132700361132476497594962446176092969602845646140600343633768366,51427118139195372547253639324116351911095634189326321540050863,51427240792717265232408572939379229414083437516190120189800368,11419032458559254435516011627201289956352765873,28272950358366003084518170330658561584351832895462319482861288566350065586,766329624471916239843731736845733874180374746834579379,170161386652041194515330463004919869370,6277859085909130158400353873078999435875575935460025741243,20527660601974714582619348949807036,2228535091959916952034807558077,766318296406854004076425149286342756146921243168124862,766329259007336593431104103450875305981339836575821759,93547211611203566590747363805413497497265915211712,37783490024808343318465,33797732176027418013634,2535602258997640941664203485123,31436639010990706175940,13631017330316141005757648984387525,1393946128717572046479997751189220588007366,18580826614861024081637441694609351,16227809574250409986346762213011400,2971207226689284083916404305865,914762088932233481687474311111842213048266,51426750325299057082954375049106611448980898044661926613397451,421287938664849875623562240403611562660339652149181118694642593740,2009138759270672084458079669855341113159629,85080733846228018282989938826931908558,15879116150756945820540901903787527341369208783,37045295853128239034320,36454927985175495454673,36454063294047040319442,37045007622752087322579,37340731988683743571924,36750364120730999992277,233350873107572455879487446,288967363623833796896632791,288967953919644155602284504,272041222350241805456650201,303475654915521192859545562,2535588957566367664831682850779,20771663611646397740450655239417820,20771663611648759500152842365448157,20771663611648758923692090062024670,6277769288691841340918236443077957667752540148428830584799,6057107892296856131288376403657717457695382458791338356705,2268180606174235228270086074338,1285058432436388985452087440005873576194020,11419359154225137482001762187374024110718070757,154208947297157164233390511429343719399,11419359170840974256684272352733157388610613224,766318296273038641854440794112273463028809594152333289,93544713900517412335747167250033309618003671625706,766318296273038641854440794129205803273127868735860715,766318296273038641854440794129205803885696582895448044,7700023915606498663034189905197282544303746406930975731693,93544713900517412335747167250033994165148105748462,470665730144190227113404140586450377292636422469411072978262372335,93544713900517412335747167250032967329038828351472,766318296273038641854440794112271101503254999056494577,93544713900517412335747167250032967329038828613618,470665730144190227113404140586450376975697174863676530251159515123,766318296273038641854440794112278185052979306208669684,93544713900517412335747167250033886078755975049205,766318296273038641854440794112277004461358588260757494,28272154980699751883638553586781251691324843009371824011762511485674106871,579269030927389825895632106635236727754282414751371459769894744056,76737569292849854389682761488276030644828261502424877364064249,628634167647026007160281182111957243042439165662002716606532071418,421287938664849875623562240403610832493562487289228011761146933243,467374721029547815029094202221335676312409319926809641063507865596,421287938664849875623562240404276176658232110085633035418922299389,57052578250677223514293725857096640174854653293350537363632126,3451190793542450181108221873310152697613115483292191146690168390332415]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 8599596868113179211704190547981545651720679493656130375652033243890760943040779387209968042019130511442634038736708775468844595396811823298455225944282010558870007926769947905312981717410968558592897722685271602677400699868962805823105957392856570416946300497797845702999155854883426573553664210705160794463088782539362981531540921730293352266808483143346076437051366320098309016546990793582566205374340861591520196072899307924688638664163012277949882611030596753126848490777985723448695200351598137704536284941503651373115327527018491191375502805103028073639740168128935423078899557505495704838387962003856697554568160929178547712139566702967046843359531057126658321517056779058890304310423435289611419945960060064939456906857102714194033931203087935806184313118285900087202325469308120851730764302029038520951570577666739742734076156901876127331185263515135685414016320775295638310226384728491430565667303527922601199968463088682251586391166729043041122682370428832968219382286813770011072734742980055422002014817695880473511494307550947237614487554025641932641215409799912037060869015269331999408251827397413430456663219766326730959486004418360262850831030927034725054621808799121893177697703325879836129359067761554747810323718240234227656349814845225649766686730667588928840616428788005912984782755864640837618722208757284222274689032185601773840039670354918640842950636450348057299118604732970357010014723069446942724739275731778646421430090358443530803787775279294434860201719432554932368769879168065061030310187164586889018706911570928647862768670464447955854361873425933595121477481150568233808055322657560854066087953656607943863686891291339576727648760405148892647880438262196332731665778248032265584688882977523896657882107066771016262767402559124357923583951615820364189405753167867001584188391492522201950226231421749295908982117938065272350849791884275770963621083480597605366470350839425518743515559814478959584706432226314831409086118831827657226108810252154822990415704383626265576781352987365783294721962690531577448884084551566044681043191432406268290008984853078054429067157850143229994851918983876276560572325833342937484847552182275560116929721110075616544841963857069011363450403654432021565282191819264168893217354077653907813001547488575369914442743057464335482523857015804235354811521696728051145795585376099708236079834612508419344555347848361800623763663331221076416884803205058200551558380697070355222205068375920575937174522134887465125911600672767259901469829214453914177087367321493196845775237196231726123183619066374134771610892118900191692864959741950722426680411991502626948527670098992371502501993654473590760819526841387682001296567194493438993707685914214281096350009514088437101375195716990678513582439728794100620543007017654114386006963560967473193195553719892068525799135421503960989941552722208125611110821391461694693849303572711749284479813015876180510511986377760887922379511580495143496006273891644500477484532788909280591528015049661572685168033133547293412949307468896565386001900255315388673726597261829030638215130550949053541030848798153196474421430359135718052642587496884916594956040388125007430081587040915212059590409223210921244843170477039006422099162446958014)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [9367379064068585740928071470736818936081619105815955681282,628634167647026007160281182111957243042444002103204954878862340099,5149866553283521384777693624898447516073398191785057081142182214021125,51426750325299057082954375049268870720974408129594987924860934,51426750325299057082954375049268949968481506395197724381065224,3451190793542450181108221873386383263101177125167458985810853452754953,28272154980699751883638553586156770900175951273491684253106664470926110730,421287938664849875623562240404276176658246617195468417566088540173,7700023915606498663034189905197265611373062171905703718927,421287938664849875623562240394304694782640839663521486916511772689,628634167647026007160281182111957243042444001364866850554582577171,3451190793542450181108221873391830439427903701946677219014953172348950,51426750325299057082954375049268949968475898476884335365238807,1897312203586702273992843517815010565510060980402266785140909968270059879669870619,579269030927389825895632106635236727892965552173498499701347889180,51426750325299057082954375048133006219623553962858462036537373,91354825628434349714041193250821929459674625880104,286549217611318473090412587,51426750325299057082954375049268989582560992639915653826785324,170159439540713198292727889042284490797,231605493601892367430767030983277567697850016692711173820875980945744146116680,20771673518789209837744637963677772,1393963412413936230172760201482057832214611,20771623972177255674516876769374292,30506011840789780536686222638886998,163514841440921965260445684059564421284,3451190793542450181108221873375494227116159698583657501453391236083903,467374721029547815029094202221335676262891718355052132305801621696,170161711735163218229225387964427940037,51426750325299057082954375049268949968475898476899731480948936,3451190793542450181108221873391827780971912120025082811357791102218444,470665730144190227113404140586453460407101752367692061637547471054,9318075785337579107461661071299052377010328179030916477141,421287938664849875623562240403611562739601667980613589866145296598,132938459421174602428197763438991388888,51426750325299057082954375049268989582563353823176879858692318,3451190793542450181108221873375490904046279176226357958808790417322211,3451287890364299308306623600718016446631400713096659062604574839714032,17444754150469510211803388499472629,1328608592983862040797475369833766017315065,20771663593507787809532370331382010,1715359365395635101318334992741418190481600338469318790661988441992944066866649838366866157830,51428148068995054322094030994521587906895905620810715265675528,63078596081273808442794976356892358353186086314366790068515082,10036500594448467816812990274411294023019147537,1897366487975644346659257895646927993128724878306922746492679092686883557817102616,128285755777829386706991633981458624876,421292760092001822855897205986113669953727197105531361857977102816,231609469385271802767877312647418981641199734396826326626237082709385917936100,93546141175434037120836570090936608668437651042789,421299992196011209493806257573713618814680679278900498457215021552,128285350109814555533280252425040835058,3451190793542450181108221873391831768412352100786591713683909252887034,1897366487975846547903560879233399795190201132207600233304727536235034313367663103]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 8349737116964053865348449840279922459461610074562461660940916544900333379032325019210799505328490311383284263427107581589416881513917651686018037572990843770773366500761914385290617271208539628685262268356656064033745109839130894381662913024456719072289338119490539937082801525406564120599777435181608735894673100119246562799464959079555041249532259689387650924768611045821740459910757595085393096445622308147238516327580847457601177633470518170363000136635174928670182078678343655084786682199015552917575595371930398252510157558034694481855817383122196346054755558482147809408647815397977069201506998040774573214414488529465445111230191617575971134520381566184532808175159499316198239229167211438284021408575667900262771345750030876343018714440062094505528287586366185912979438063550108255047347869058333290164625622068066163806370830178043427671020131988005175798326985302112055802090090649059476853315572030995516339976162151921445633197313565623410103850449617892302852948372469710332891320441233458438874834667570525910325336930758945710557133636509203283077597045794043249022788748600797709992698859568037078933045311617946551302431493621493586728979007459680493933097546405288297505179564834290832309806602608539125686091939318388955499874053973949762163265244557604645557235669233814562848351878049134744222646745832213686309882506475457515958727735565847308422590505033746507770334007568751309803913024728039756030577713439632225861143217063571574953472047655620361407310447184706208567693398259646932692146335508247328908725325772523825481617024473250512613776015218499199261967958127019259723536226149424483638372901711978983656174433491601730713903906016944161611945815941859694459026794892456311614782539476498021388233316736492710371685398614327756369110965391450097743485757245926903037561166411769556466332645107737653829206324316773959027613308775194331151317441284220159308920821289306760356513810151321289262774322498086008157313630270990866823313507524297615421268146307773925264864787638034806277706173667954737018296177962011590525339861365807067391134186462171910588754936005478324522074167548583981115586811735442865787189403958179850901349047708748331177058534705926115980097899295111367640503615346298961378220369275421037741467712572954853904460138765578625456747355262307935402548986913731931472690318706339619801762302249123981816084665314053744302993514574274659508476206032514380868035690938297538039079187179782917766716981336103565091870168197019651957763943708741899135569234750589492224495168099905368470036708928266530296183843998378232993855146821774631793429601296401084039384236334625398418706496106637858860365176093560726858659628512604068866756873780496874523662403231968238895727814333418991560853014154478228886278475305601181057682902519629785537208830414016944453778859727237749875864016974640361715469869599886041157858154575335914906693550318759400406505712767290220897065833078014921175352026706414373223611057576327931887902169651954666265844589221780537030768632017843037329743593424040623556415834109464060499263620489578262630178988065979488481153276103147206)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [28272950366599753369064874389991798000601193492993657134571936575086572359,11419032458559254435516011627399608871339078472,20771653668227251639399803098772301,89892877894520406763421149878368590303739434513232,6277679483068732554076232257334564215232829744307535524785,20121992591972750463392815286498273,15543218856995392775824119913203564981845389034980111772242475263518184862788526978037,3451281297297488173944664833542859614142935493270802890477774526395391]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 650117542415072373492330345618474305901602464907219545005917926727372038048239043309965784664841401556570056158135233779628732179513251076425929948086629951551368183312626702117751415240292263440438493960307236504736264019170379814840536089874220811581089194156620946460296932727239487890064001001949294280286838461979920088102400637543552467328963358281683503977097505708515701082166089943590415299037008148789154636780736892324822079038274428898728320657009998925728606713653022332599426619267546037034648050717480025116594375454881824824714143218049250296457719591144725992479653607343773046408415137178013376643721453772425799231301666046115121635358804586908969419675823648395220906193138342791610065983077286625638658477702839464837960627220453181229204628751939171625311131032495089025737259321496252165206346779991184734949704928679486967962179562113575384262736706491426719239349686017323796016405029514583341590148403538654417389851783069992576221678719361809188620912061681024880016927789388699478784638520980235050032188285600067192574634403784383407951958369668810936141042050208580305097982341603817950206133833788285152433625786597676761270783931694102357618838619139689894315463767216615551585686800471984130404665190220008053975222110213114765768831539839190450223207539590988712492968819773000100971285899093478267040643020162552745092707173334562547343264854635751073748352857636609432099850263260884829602724100062112764058815565509773630854077460792011793092257058838541334905153675199789885672215985649530801354054334498705245266232707877961646717548352035803058811313956687800797676589391852452241287651124310941419532228333778748219579586861521012355981378213530348366901923466692027723512192706962992131589002936370371008355686846837366972586763814663033686307366900998401617242795838123033831605808972178910929883781615803964874565530523339404725596546721283205736142087331800361412791153506830457534741090016126927782309005589669436442611501665327644044631708354285771284450103875329936458034178341173493302769824000668462722151743069273026940199435509459946535736545335668398786642204647299849992378270675200509173042814353888095225616749781361010831168244012364395115714856840128655771752122996254850077001132492884577377214531681248818016637100801061545668325978412486078138550114141048390896663503451193148597466492793450543082844266203506631704290888430815935204186808508261483331461623602999706201494690126792525674427468448555708440343191116702023738970553851119561909847737479837196752262024142004242621411660448931880639542565737836825757717620491959761206067415705773322028689658919970646552886320633030112878040850408151289149016239299285097550589802781745829620674316570446071472574564989823585049345029753644450669165172774952648681504592)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [11419032458559254435516011627201316347316188417,11419032458559254435516011627435637668358043056,11419135907722030679276719990510415221206463930,11419206686454350234477120372428761028994446813,158177461766552526748805415559778470344901686181961346612799355223200470642167180510446726675660281118869586534833803566059145133042094847476,28272154980699751883638553587940928560585258179449284964814889507756094975]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 25129666027939030537253034010464026036509576954551017948571464098294708620499237113042419429742105159666543933898832713976866710044546486930905928185085254227042224091378971854229831636368092165453164679942308624346706348077211092408826355908484069881158810566552266621641147754496096395191349392079435328794476927218086050042443352888466844212738024556454917400873484137183199812193164590674341874433805465925924043867420437466658319059036374094937537619496682043723411432933587040404951725790957170042674544000827096164601726713739043780281010884906599953755553493500529954926903820407331447170235271919540657379209203030236424858520824561564858257249484834501502901093801682005355928299189307921915702692373162571643153179108167492316031777143131728040950886391444497032803158576095641120615000437297076206828959605489720252613107600113714549487907435339639988943001862550773738372527637911102689381566625262220723106280431352518481772674803556155662791116081954162023824945693360397956009683035592018567861428771409384790413066327922122843021293890320655923257450361096223387094565942546715401513821481487022813544122776666183389679351016336468016773428397602125924645758606440927764042501200547026567761385562400339797867299063831015420211138231931952118104442418336477898884714373611566761157052586230767589781650677013780428732801444254198342736592619812231397140883228586675149175826849751979530635181282341478992361579381857020091717076456205140536202287934845745019580857655287023494060119276868334486044136849305536321312176518217688167848701954349194984062470820727390668832578734314624351253940924870340146378363960090807216749335017527560058815744830897511899790093000459272209412996423205668023059159212796216448852542025141192382187009117439705323120263372720395194865451981555487878070942148886597650631628428343936732856002918669523885291533291580734695837940402064962635669709731830629752525062721022033967959674957772754850118288848508861847675103496610998592704153590090846816714433236736031359377752191673286691424505204910724318486831201195595410950839220734533524318711595248712910658806270471920231200268586168769580390051050304006749161024235033646837528090741319537822882938076653116216030675630740869157237043731629323139802848766652529847576022298740000329459199957191247626312659513671350405362400233295597341412751569297311553784025986758471941811975306355767167909571684106547653482028674991526182435985252269332302338378713265464102708744901201440011319189087572454462047139155215910787086014393341402372625300031463847630954874435063249058750819424375070024322581063337968786882615023149484149195218628229128385505573607499186635408377087305809017705183349462571122646782559248929874103984542054982290549999857462541332008645103528857352108825635436476832944873328597)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1393924860663971488710450638086094965356071]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 40 s19 13824 (Replay.Compact.unpack 40 13824 84827251033097149727353819668790014994814617676022825051999184014923905223469803239082848083216117757138407769079644500353270601985491069339297875409597074367782857662570515737156104099942861442603025548)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195436627847391101043935527440214085962830957719111657353904128 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))) 13863
  rw [show get s20 13863 = 115792089237316195436627847391101043935527440214085962830957719111657353904128 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have bit3 : assign z 94 = false := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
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
  have choices : ∀ i : Nat, (115792089237316195436627847391101043935527440214085962830957719111657353904128 : Nat).testBit i → i=29 ∨ i=40 ∨ i=113 ∨ i=156 ∨ i=168 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195436627847391101043935527440214085962830957719111657353904128 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195436627847391101043935527440214085962830957719111657353904128 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195436627847391101043935527440214085962830957719111657353904128 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=113 ∨ i.val=156 ∨ i.val=168 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
