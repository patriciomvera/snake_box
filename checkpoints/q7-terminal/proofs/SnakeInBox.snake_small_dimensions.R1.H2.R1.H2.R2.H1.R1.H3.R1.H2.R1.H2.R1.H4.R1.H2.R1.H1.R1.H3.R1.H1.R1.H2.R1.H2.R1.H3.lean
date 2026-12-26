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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 2348851203))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (leaf 81922811273347)))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 90719172731011) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 39033266823171) (leaf 39034206347267))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39035280089091) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 22541129293829)))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 22541666230281) (leaf 40134926082057))) (.fork (.fork (leaf 79791760533807327459983364) (leaf 84122371432581)) (.fork (leaf 110511187370117) (leaf 110511187435657))))) (.fork (.fork (.fork (.fork (leaf 6198790635083801870468) (leaf 7379454313395251101828)) (.fork (leaf 41232558546947) (leaf 41233498071043))) (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827)))) (.fork (.fork (.fork (leaf 1155085) (leaf 42334217674757)) (.fork (leaf 81000833945388945089052676) (leaf 81000834017453136196747268))) (.fork (.fork (leaf 95117487743109) (leaf 112711552835717)) (.fork (leaf 7526974222789667537028) (leaf 1171471))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 25840603766799) (.fork (leaf 96217938927759) (leaf 7600770206283894702214))) (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 44531361882121) (leaf 82209907429036952849072140)))) (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316))) (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 14844816416771) (leaf 82814444134824463330082835))))) (.fork (.fork (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416425328771) (leaf 98416693764227)) (.fork (leaf 1220629) (leaf 29138736029715)))) (.fork (.fork (.fork (leaf 46730922074131) (leaf 46732801122323)) (.fork (leaf 29138736029701) (leaf 46732801155093))) (.fork (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)) (.fork (leaf 99516071190675) (leaf 117108257235091))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117110136283283) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 7822122132367603810436) (leaf 7822230220957683957892)))) (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140563)) (.fork (leaf 47830433718291) (leaf 47830836387863))) (.fork (.fork (leaf 30238650327059) (leaf 47830836371475)) (.fork (leaf 47832446984211) (leaf 47832447049751))))) (.fork (.fork (.fork (.fork (leaf 100615582834835) (leaf 100615985504407)) (.fork (leaf 118209782161559) (leaf 100615985488019))) (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401)))) (.fork (.fork (.fork (leaf 18143619751945) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 88520954929301) (leaf 119307280507029)) (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7969822186296669536392) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))) (.fork (.fork (leaf 1269787) (leaf 32437673615379)) (.fork (leaf 50031738740763) (leaf 50031738707987)))) (.fork (.fork (.fork (leaf 85232590831888008332066826) (leaf 120407194820755)) (.fork (leaf 8043618171440365453450) (leaf 1302559))) (.fork (.fork (leaf 18144022454287) (leaf 52228882915343)) (.fork (leaf 86441664369572614550798350) (leaf 88521357615255))))) (.fork (.fork (.fork (leaf 122606352326807) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918))) (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 1318945) (leaf 18144022437905)))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 53328528744465) (leaf 106113677910169))) (.fork (.fork (leaf 123705863954585) (leaf 106113677910161)) (.fork (leaf 123708011454623) (leaf 106113677861009))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123705863905425) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (.fork (leaf 23641983311875) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 8338730055520019054755)))) (.fork (.fork (.fork (leaf 1351717) (leaf 24741763391523)) (.fork (leaf 29139809902627) (leaf 55528088969251))) (.fork (.fork (leaf 29140078338083) (leaf 55528894275619)) (.fork (leaf 29140078370853) (leaf 24741763391493))))) (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (.fork (leaf 55528894341157) (leaf 99517413499043)) (.fork (leaf 125905692565667) (leaf 125906229436579)))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (leaf 125906229436549))) (.fork (.fork (leaf 6641602578041397330052) (leaf 8412490009117514285188)) (.fork (leaf 8412526037914533249156) (leaf 1368103))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 25841275035683) (.fork (leaf 56628003282983) (leaf 88859811120685952352403462))) (.fork (.fork (leaf 100617059360931) (leaf 127005875298467)) (.fork (leaf 127005875364007) (leaf 8486285992611741450374)))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 1400875) (leaf 32438747504683))))) (.fork (.fork (.fork (leaf 32438613270563) (.fork (leaf 58827831877675) (leaf 32438747488291))) (.fork (.fork (leaf 58827831894059) (leaf 90068884478223274941366282)) (.fork (leaf 96218878664867) (leaf 129204361732267)))) (.fork (.fork (.fork (leaf 8633913991695749628042) (leaf 1417261)) (.fork (leaf 59926403964965) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 130303739125901) (leaf 130304007577765))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707709976289488486564) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))) (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 61026049777679) (leaf 91276186993368266130636814)))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122137102)) (.fork (leaf 97318524477583) (leaf 131403519221927))) (.fork (.fork (leaf 131404458746027) (leaf 131403384938639)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))))) (.fork (.fork (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (leaf 1450033))) (.fork (.fork (leaf 62125695688749) (leaf 62125695688745)) (.fork (leaf 62125695688721) (leaf 26941055115281)))) (.fork (.fork (.fork (leaf 62125695672361) (leaf 62125695639569)) (.fork (leaf 106114751783085) (leaf 106114751783057))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (leaf 8855234388183685070992))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1466419) (.fork (leaf 63225878454323) (leaf 63225475784739))) (.fork (.fork (leaf 63225475784723) (leaf 63225878437923)) (.fork (leaf 63225878437907) (leaf 133602945179827)))) (.fork (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133602945163427) (leaf 133602945163411))) (.fork (.fork (leaf 1482805) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))) (.fork (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))) (.fork (.fork (leaf 101716973625493) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)))) (.fork (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (leaf 1499191))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 100617327796375)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9076653869361651925142) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))) (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 31339638497305) (leaf 66524279119913)))) (.fork (.fork (.fork (leaf 66524279119897) (leaf 66524279021593)) (.fork (leaf 106115288719541) (leaf 101717107974297))) (.fork (.fork (leaf 136901614297269) (leaf 106115288719513)) (.fork (leaf 136902151184567) (leaf 136901614297241))))) (.fork (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 136901614280857) (leaf 136902151184537))) (.fork (.fork (leaf 33539064422427) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)))) (.fork (.fork (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)) (.fork (leaf 94905178124557991190806554) (leaf 33539064504365))) (.fork (.fork (leaf 68723570860085) (leaf 68723570860077)) (.fork (leaf 68723570810925) (leaf 34638576148511))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 34638576082975) (.fork (leaf 69823216705583) (leaf 69823216705567))) (.fork (.fork (leaf 69823216607263) (leaf 106115691372719)) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (leaf 105015642808479))) (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 7121298999747529801888) (leaf 9445602264933595545776))))) (.fork (.fork (.fork (leaf 9445602264933595545760) (.fork (leaf 9445602264933595480224) (leaf 9445602264933327044768))) (.fork (.fork (leaf 9445602263833815416992) (leaf 1613893)) (.fork (leaf 55531042054213) (leaf 55530236715013)))) (.fork (.fork (.fork (leaf 55531042086981) (leaf 55531042021381)) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380))) (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 125908377247941) (leaf 125907840311429))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125908377182341) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))) (.fork (.fork (leaf 8412670172895966150788) (leaf 70)) (.fork (leaf 198) (leaf 807167736395659413314345648134)))) (.fork (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 15503909063) (leaf 15503777927))) (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 44535120453701) (leaf 40136939708425))))) (.fork (.fork (.fork (.fork (leaf 48933703852103) (leaf 57730333745223)) (.fork (leaf 48933166964745) (leaf 99135754527527676485861384))) (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 110514274869385)))) (.fork (.fork (.fork (leaf 128107132035271) (leaf 114912455614601)) (.fork (leaf 128107668906183) (leaf 119310502125705))) (.fork (.fork (leaf 128106595147913) (leaf 8560262142083443753096)) (.fork (leaf 74) (leaf 202))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 817072465783336024931681452042) (.fork (leaf 14698520779) (leaf 15772262603))) (.fork (.fork (leaf 13758980235) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155)))) (.fork (.fork (.fork (leaf 70730204155725631133859978) (leaf 44535388921925)) (.fork (leaf 44535388921869) (leaf 51132458688581))) (.fork (.fork (leaf 59928551710789) (leaf 42336231399437)) (.fork (leaf 59929625469003) (leaf 51132458688525))))) (.fork (.fork (.fork (leaf 114912724082885) (.fork (leaf 121510062301387) (leaf 130306155323595))) (.fork (.fork (leaf 114912724082829) (leaf 121509793849541)) (.fork (leaf 130305886871749) (leaf 130306960629963)))) (.fork (.fork (.fork (leaf 121509793849485) (leaf 8707854109071898083468)) (.fork (leaf 44535523139655) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 1712209)) (.fork (leaf 62128917192781) (leaf 62128917192777))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62128917192721) (.fork (leaf 101553310987325458780586000) (leaf 123709085556937))) (.fork (.fork (leaf 123709085556881) (leaf 123709085524113)) (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)))) (.fork (.fork (.fork (leaf 8855446076609906966672) (leaf 63227757764691)) (.fork (leaf 63228026200147) (leaf 63227623530515))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 1744981))))) (.fork (.fork (.fork (.fork (leaf 51133264076869) (leaf 51132995510293)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 117112149942421) (leaf 121510599237781)))) (.fork (.fork (.fork (leaf 9003002018649834406084) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))) (.fork (.fork (leaf 103367511432038939215151126) (leaf 122610110881991)) (.fork (leaf 119311441649815) (leaf 122609976631495))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122609976533143) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 53332287348821) (leaf 66526426882133)) (.fork (leaf 48934106603545) (leaf 66526963769431)))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (leaf 66526963769369))))) (.fork (.fork (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (leaf 136903762026697))) (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136904298930377) (leaf 123709622395033))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 9150593986187843240136))) (.fork (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088)) (.fork (leaf 9150593986187708924056) (leaf 52233044189259)))) (.fork (.fork (.fork (leaf 51133398212635) (leaf 104576584825608357357961242)) (.fork (leaf 122610379350219) (leaf 122610245066955))) (.fork (.fork (leaf 138003676356811) (leaf 122610245001371)) (.fork (leaf 9224371956933029675162) (leaf 1810525))))) (.fork (.fork (.fork (.fork (leaf 68725987057755) (leaf 68725718605909)) (.fork (leaf 68725987057749) (leaf 68725987057741))) (.fork (.fork (leaf 68725718556749) (leaf 105180088500219139439820828)) (.fork (leaf 139103322218715) (leaf 139103053766869)))) (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (leaf 139103053717709))) (.fork (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028)) (.fork (leaf 9298167940976811278492) (leaf 9298167940976408625308))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 69825498701911) (leaf 69825498701855))) (.fork (.fork (leaf 52232909938719) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)))) (.fork (.fork (.fork (leaf 105785658228184424664121374) (leaf 140202833862875)) (.fork (leaf 140202833862871) (leaf 140202833862815))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766))))) (.fork (.fork (.fork (leaf 9371954918371161129118) (.fork (leaf 1843297) (leaf 106390194929471084095537232))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929469984315408416) (leaf 123710025212121)))) (.fork (.fork (.fork (leaf 123710025212113) (leaf 123710025212065)) (.fork (leaf 123710025179345) (leaf 123710025113761))) (.fork (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63228831637603) (.fork (leaf 63229100073059) (leaf 63228697403427))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 8634112179769926238370)))) (.fork (.fork (.fork (leaf 1876069) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 128108474179749)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))))) (.fork (.fork (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (.fork (leaf 131407277777095) (leaf 135805324288199)) (.fork (leaf 128108608413863) (leaf 135805726941383)))) (.fork (.fork (.fork (leaf 131407143297191) (leaf 135805189808295)) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (.fork (leaf 66528037642343) (leaf 62129454243881)) (.fork (leaf 66527500754985) (leaf 66528037642341))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66527500738601))) (.fork (.fork (leaf 57731139051561) (leaf 66528037642313)) (.fork (leaf 66528037642281) (leaf 62129453998121)))) (.fork (.fork (.fork (leaf 66527500509225) (leaf 136904835916005)) (.fork (leaf 136904835899593) (leaf 9150666052579048063144))) (.fork (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904)) (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040))))) (.fork (.fork (.fork (leaf 59930564976683) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323))) (.fork (.fork (leaf 138004616011979) (leaf 138004750229707)) (.fork (leaf 9224444023324234498218) (leaf 1941613)))) (.fork (.fork (.fork (leaf 68727060930667) (leaf 62129722712109)) (.fork (leaf 68727060930661) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792429645))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68726792429613) (.fork (leaf 132507057873069) (leaf 139104127639781))) (.fork (.fork (leaf 130307900350637) (leaf 139104127639725)) (.fork (leaf 139104396091621) (leaf 139104396091565)))) (.fork (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 9298240007368016167116)) (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476))))) (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 62129856929839) (leaf 69826572574823))) (.fork (.fork (leaf 69826572574767) (leaf 140203907735787)) (.fork (leaf 140203907735727) (leaf 140203773485287)))) (.fork (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462))) (.fork (.fork (leaf 1974385) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (.fork (leaf 132507192107185) (leaf 9445818464107210014928)) (.fork (leaf 9445818464107210014896) (leaf 9445818464107209818288)))) (.fork (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851))) (.fork (.fork (leaf 7852679267) (leaf 7852679251)) (.fork (leaf 7852679219) (leaf 8255365235))))) (.fork (.fork (.fork (leaf 7986896995) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718330451)))) (.fork (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747)))) (.fork (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 66528306159669))))) (.fork (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (leaf 64329148571733))) (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104933028083) (leaf 136905641320677)))) (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576229) (leaf 139104664576213))) (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (leaf 134706483601589))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511283) (leaf 66528440377447))) (.fork (.fork (leaf 66528440377431) (leaf 69826975260775)) (.fork (leaf 69826975260759) (leaf 140204444672243)))) (.fork (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204310421735))) (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (leaf 135805995245751))))) (.fork (.fork (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560))) (.fork (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)) (.fork (leaf 2056315) (leaf 69827377979507))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 69827243696235))) (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 67627683504187) (leaf 67627683373115)))) (.fork (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (leaf 140204578857195))) (.fork (.fork (leaf 140204578857179) (leaf 2072701)) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))))) (.fork (.fork (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)) (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)))) (.fork (.fork (.fork (leaf 9445872510601273245884) (leaf 2089087)) (.fork (leaf 69826438225983) (leaf 115457138711704186634747998))) (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445881521099734106334) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))) (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 9408965512754617893054) (leaf 70927023841401)))) (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023808625) (leaf 70927023808609))) (.fork (.fork (leaf 70927023743073) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889525345))))) (.fork (.fork (.fork (leaf 70926621089889) (.fork (leaf 3162371) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (leaf 3252619)))) (.fork (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (leaf 3449251))) (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3383707))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3326217) (.fork (leaf 3178765) (leaf 3195149))) (.fork (.fork (leaf 3244301) (leaf 3408145)) (.fork (leaf 3457297) (leaf 3358995)))) (.fork (.fork (.fork (leaf 3424531) (leaf 3178773)) (.fork (leaf 3424537) (leaf 3490073))) (.fork (.fork (leaf 3522841) (leaf 3244315)) (.fork (leaf 3408159) (leaf 3211559))))) (.fork (.fork (.fork (.fork (leaf 3309863) (leaf 3326247)) (.fork (leaf 3408169) (leaf 3424553))) (.fork (.fork (leaf 3457321) (leaf 3506473)) (.fork (leaf 3522857) (leaf 3244331)))) (.fork (.fork (.fork (leaf 3326251) (leaf 3375405)) (.fork (leaf 3391789) (leaf 3440941))) (.fork (.fork (leaf 3457325) (leaf 3522861)) (.fork (leaf 3408175) (leaf 3457327))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3522863) (.fork (leaf 3375413) (leaf 3391797))) (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (leaf 3522869)))) (.fork (.fork (.fork (leaf 3359031) (leaf 3359035)) (.fork (leaf 3391803) (leaf 3440955))) (.fork (.fork (leaf 3522875) (leaf 3350935)) (.fork (leaf 3547567) (leaf 3178821))))) (.fork (.fork (.fork (leaf 3195205) (.fork (leaf 3227973) (leaf 3162439))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3293511) (leaf 3342663)))) (.fork (.fork (.fork (leaf 3490121) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363))) (.fork (.fork (leaf 3342667) (leaf 3244369)) (.fork (leaf 3293521) (leaf 3391829))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3424597) (.fork (leaf 3490133) (leaf 3359063))) (.fork (.fork (leaf 3490135) (leaf 3539287)) (.fork (leaf 3178841) (leaf 3490139)))) (.fork (.fork (.fork (leaf 3178845) (leaf 3211615)) (.fork (leaf 3318163) (leaf 3375457))) (.fork (.fork (leaf 3408225) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3391845))))) (.fork (.fork (.fork (.fork (leaf 3424613) (leaf 3457381)) (.fork (leaf 3539301) (leaf 3359083))) (.fork (.fork (leaf 3375473) (leaf 3408241)) (.fork (leaf 3441009) (leaf 3457393)))) (.fork (.fork (.fork (leaf 3482023) (leaf 3506545)) (.fork (leaf 3539313) (leaf 3252619))) (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3473785) (.fork (leaf 3506553) (leaf 3539321))) (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (leaf 3391869)))) (.fork (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (leaf 3506557))) (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255))))) (.fork (.fork (.fork (leaf 3441023) (.fork (leaf 3473791) (leaf 3539327))) (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 9664782352) (leaf 10200743943)))) (.fork (.fork (.fork (leaf 10201653272) (leaf 10469212167)) (.fork (leaf 10470088732) (leaf 10604306462))) (.fork (.fork (leaf 11678048302) (leaf 12080701492)) (.fork (leaf 12483354682) (leaf 14228185172))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15033171975) (.fork (leaf 15033491552) (leaf 15301640199))) (.fork (.fork (leaf 15301927012) (leaf 16643981319)) (.fork (leaf 16644104312) (leaf 16912539772)))) (.fork (.fork (.fork (leaf 17046757502) (leaf 9664815120)) (.fork (leaf 10201686040) (leaf 10469212171))) (.fork (.fork (leaf 10470121500) (leaf 10604339230)) (.fork (leaf 11678081070) (leaf 12080734260))))) (.fork (.fork (.fork (.fork (leaf 12483387450) (leaf 14228217940)) (.fork (leaf 15033524320) (leaf 15301959780))) (.fork (.fork (leaf 16644137080) (leaf 16912572540)) (.fork (leaf 17046790270) (leaf 85771570872336)))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 102264245534736) (leaf 125353990062096))) (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 139647641436176) (leaf 85772107743256))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 102264782405656))) (.fork (.fork (leaf 10201194520) (leaf 116558433779736)) (.fork (leaf 123155503644696) (leaf 125354526933016)))) (.fork (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (leaf 86871887822876))) (.fork (.fork (leaf 94568469331996) (leaf 95667980976156)) (.fork (leaf 98966515908636) (leaf 102265050841116))))) (.fork (.fork (.fork (leaf 10469629980) (.fork (leaf 13892812828) (leaf 116558702215196))) (.fork (.fork (leaf 123155772080156) (leaf 125354795368476)) (.fork (leaf 136349911810076) (leaf 138548935098396)))) (.fork (.fork (.fork (leaf 139648446742556) (leaf 95668115193886)) (.fork (leaf 125355869110316) (leaf 98967723868206))) (.fork (.fork (leaf 102266258800686) (leaf 116559910174766)) (.fork (leaf 123156980039726) (leaf 125356003328046))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 139649654702126))) (.fork (.fork (leaf 102266661453876) (leaf 123157382692916)) (.fork (leaf 125356405981236) (leaf 136351522422836)))) (.fork (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 116560715481146) (leaf 123157785346106))) (.fork (.fork (leaf 125356808634426) (leaf 136351925076026)) (.fork (leaf 138550948364346) (leaf 139650460008506))))) (.fork (.fork (.fork (.fork (leaf 15033172047) (leaf 15301640271)) (.fork (leaf 125358553464916) (leaf 136353669906516))) (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 125359358771296) (leaf 136354475212896)))) (.fork (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 136354743648356) (leaf 138553766936676))) (.fork (.fork (leaf 139653278580836) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 16] (by decide))⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)),⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [1, 11, 35] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [1, 21, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 7 0 [5, 3, 39] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 0 [11, 8, 42] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [8, 14, 42] (by decide))⟩,⟨(m.upC 10 0 [8, 26, 42] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 0 [9, 15, 3] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 15] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 0 [8, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.sepC 14 (by decide))⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 6] (by decide)),(m.upC 14 0 [12, 6, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [15, 10, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 31, 47] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),⟨(m.upC 15 1 [11, 31, 47] (by decide)),(m.upC 15 1 [7, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 18 0 [19, 16, 22] (by decide)),⟨(m.upC 18 0 [19, 22, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [18, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 6] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 30, 54] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)),(m.upC 23 1 [21, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.sepC 24 (by decide)),⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩,⟨⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.upC 26 1 [24, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 31] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 31, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 31, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)),(m.upC 27 1 [25, 31, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [31, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 28 0 [29, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [31, 26, 22] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 14] (by decide)),(m.upC 30 1 [31, 26, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)),⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [35, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 53] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [43, 45, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 60] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [44, 42, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),⟨(m.sepC 47 (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.upC 47 1 [46, 45, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 43, 39] (by decide)),(m.upC 47 1 [46, 39, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 53, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 48] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 59 (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.upC 62 0 [54, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 3 5 (by decide)),⟨(m.bitC 5 0 (by decide)),(m.bitC 5 1 (by decide))⟩⟩,⟨⟨(m.bitC 5 2 (by decide)),(m.bitC 7 1 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 8 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 8 2 (by decide)),(m.bitC 9 0 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩⟩,⟨⟨(m.bitC 11 5 (by decide)),(m.bitC 12 2 (by decide))⟩,⟨(m.bitC 14 1 (by decide)),(m.bitC 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩⟩,⟨⟨(m.bitC 19 3 (by decide)),(m.bitC 19 4 (by decide))⟩,⟨(m.bitC 19 5 (by decide)),(m.bitC 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩,⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 21 5 (by decide))⟩,⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 22 5 (by decide)),⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩,⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩,⟨⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 33 1 (by decide)),⟨(m.bitC 33 2 (by decide)),(m.bitC 34 0 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 35 4 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 2 (by decide))⟩,⟨(m.bitC 39 4 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 41 4 (by decide)),(m.bitC 42 0 (by decide))⟩⟩,⟨⟨(m.bitC 42 4 (by decide)),(m.bitC 42 5 (by decide))⟩,⟨(m.bitC 43 0 (by decide)),(m.bitC 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 45 0 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩⟩,⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩,⟨(m.bitC 49 5 (by decide)),(m.bitC 52 0 (by decide))⟩⟩,⟨⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),(m.bitC 55 4 (by decide))⟩,⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 59 3 (by decide)),⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 2 (by decide)),⟨(m.bitC 62 3 (by decide)),(m.bitC 62 5 (by decide))⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 13 0 (by decide))⟩,⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 2 0 47 0 (by decide)),⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 13 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 13 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩,⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 13 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 11 0 22 0 (by decide)),⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 13 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 21 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩,⟨(m.pairC 13 0 25 0 (by decide)),(m.pairC 13 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 38 0 (by decide)),⟨(m.pairC 13 0 38 1 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 47 0 (by decide)),(m.pairC 13 0 49 0 (by decide))⟩,⟨(m.pairC 13 0 59 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 22 0 59 0 (by decide)),⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩,⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩,⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩,⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [9395408896,36243148801,37316890626,39464374275,39464439813,43759407110,39464570887,43759538184,43759800329,28589718409227,151735020720140,46182978195469,81367350284302,151736094461967,81369497767952,151738241945617,327691245096978,362875617185811,433244361363476,362876690927637,362878838411286,433247582588951,433251877556248,59379265671195,332092513292316,340888606314525,340889143185438,393665701318687,393666775060512,94567933251617,367281180872738,376077273894947,57720213541,62015180838,62015639591,62013018152,178140481753130,160547220000811,195734815412268,230921334984749,195732665831470,459649822396463,477242008440880,512426380529713,442056560644146,512428528144435,459649820430388,512430675628085,477242006474806,512426378563639,398961164933269543421546553,58794086458,63089053755,55033827388,63089512509,63086891070,34536232497912903700544,178141555494977,178141553659970,204529834561603,239714206650436,169343313154117,239718501879878,204529832726599,459650896138312,486040249208905,521224621297738,459650894303307,486039175204940,521223547293773,521227842523214,486039173369935,21745864785,25503961171,29798928469,490440443531350,477245765029975,490439906529368,490439904563289,208932176760922,204533591281755,490441517404252,490440980271197,552014705430622,490440978436191,34536448719079703908448,525629111111777,543221297156194,512434432610403,543222907768932,525628572143717,543220758188134,239722258862183,525630184984680,552018464051305,552019000922218,31947657323,33021399148,31410196589,31409672302,31408623727,33021464688,31947067505,31946543218,31945494643,33020809332,33020285045,33019236470,26577834103,26576785528,66311590010,67385331835,65774129276,65773604989,65772556414,67385397375,66311000192,66310475905,66309427330,67384742019,67384217732,67383169157,60941766790,60940718215,56645750920,302267762492004626020765833,274910391472266,266113224183947,266113223659660,266113222611085,274909317206158,274909316681871,274909315633296,257312835670161,257312834621586,257308539654291,556419732115604,547622564827285,547622564302998,547622563254423,556418657849496,556418657325209,556418656276634,538822176313499,538822175264924,538817880297629,279308438048926,266113761120415,266113760596128,279307900653729,279307900129442,560817778692259,547623101763748,547623101239461,547623100190886,560817241297063,560817240772776,560817239724201,543220758712490,543216463745195,279309511921836,274910927491245,274910926442670,279308974526639,279308974002352,279308972953777,270508584964274,270504289996979,560818852565172,556420268658869,556420268134582,560818315169975,560818314645688,379611858025047785011482810,3723878398533908715133967536316,295012731564574974149791934,27451673835331179581633,309522645737434884140306626,295005647204103767823323333,3367337155829698736959615799494,311907879299243541086212296,23909610725211147210953,2416152779,6174249164,10469216461,36780085455,38390698193,40538181843,44833149141,3490025687,7248122073,37853958363,38390829277,41612054751,45907022049,129756600832226,116561923903715,116561923379428,129756063437029,129756062912742,402469848453351,398071264547048,398071264022761,402469311058154,402469310533867,391704363136410020340699372,391706724319651455163306221,33650680691583862575344,394124871286943072905269489,33945864629959086248178,191337842970867,200133935993076,186939257491701,472847183614198,481643276636407,468448598135032,226526510551289,235322603573498,222127925072123,508035851194620,516831944216829,503637265715454,101210296576,696978715159895089184689961613275071385858,696978714916347683765328088780951430402309,110874169606,37635807919851809476872,257527913381994995692802314,111947714827,111947911436,102821105933,110876397838,3733767402735228284338795843855,114094936336,29856974723800339790458176694391057,461828554846805744978694419,473913975381508598435877140,2476177510334555939557612818709,494455678061052546466844951,22068380863841420033864592079065368,113021456665,82956423450,102822875419,1911606725867492890238977347869,3050424500902124420003460845856,301056917940763964056211749,3733767402735228284338795319590,461828554846805749273661740,85080409585223917500413821525277937965,278084965896596592349352239,33650536567599694778672,31288614639056880046386,102823137588,102286266678,113023684919,102284235064,110874038585,2436495720376259463441191375162,297423793991242605182685499,28042366043830084112701,229723062631056051436032318,2535609505025548435034754519360,478750269027835068952154433,102285480260,3819501137640591686,37783490022612003590473,113022505291,27747218134252147839309,2535609513438380717716632736078,37783417958417406103888,309521760131528172886528337,470287788290532664729211224,20771653705709708188292620749050204,2535609513438380711120369062237,470277161668759962972721502,67797605706495997883648211980384342370,309522645683378482124132707,309522645683378482929439076,301055294375075096216506727,664302963572076130396118206641637491347819,309522645683343298557350253,2139382857244862184151906390382,102283776367,28485214002356463538545,309522645683402684265075058,20771653687573164220604610439745908,309521760131563359674536309,24015571433298488652639064568369526,233350725533615477018628472,24015492190628864552925920927945081,105505788282,461828407236833154376339835,3763492480381354750471275680124,111948763517,28883300220580992939598538756723070,301056475002715806500065664,20771653687573016646671820025696647,3050424501049752422387882791305,37783526058004213338507,102286004621,37192671763905632932239,2535534550886862543083012657552,111950074257,4129922732009881355041239863698,102284038547,3773381483992414502928971338132,309522645737421677652578710,2535534550296548722723844034967,284130628156466261864092056,25475964356764217491936660864536986,82956292507,3525797111177821447951515521436,301050276302176920407773597,114095002014,2941500292524776632087035253153,99062419875,295012731672674566863458724,3723878399419406515654096589221,10385831768338971542009828030419367,1881880445346907620353327534504,297430878405763610013012396,3050428136091370625695795515821,2436495720376259463441191571886,2466273982050450724810612576687,308303240906033336071000496,37634654943360616010162,114094805427,101209903540,2535609513438380711117683921333,309522645683349892941975990,309521760131528172617109944,3763492480381408740881655828921,302266581756288516842918330,3050406367162458202950262493628,309522645611314291016176061,2535609513438380717717438042558,309522645593277903078920640,555392668548685884668290331002590109766082,3525793483219698919142050632131,36602664210315653419461,101212262854,29856974740725743986936139547644359,3793203039553154298817187156424,696982703330798953933988280747377105998284,691534861659828491453551531119000725000659,30830530399284500837764638853992916,99062550997,301058836456188620449812951,24989077542822864908519858592584152,70456386216624323759461067773664432604,30506011840789780536712606355067357,309521760131547963826409950,372358007887384040822149600,115170382305,461828554846790351815905763,3367340786149004507199608328676,30992789678531565930422283925426662,3783298311641415349487571767783,30992789678531565876414272769593832,30992789678531565930457468298039785,116242420202,1938453072505124126963317885601132298506732,30506011840789780536677421177147886,479948568225676996370371056,70452816175774495827795735522111001075,24989077512599129068293976579412468,479958604479581744309408246,70457359891139638563532955323616924153,115168023034,696982703006230821012279327862065770959355,116242682364,3773381483992360453135567294973,3060338910847023991884305273342,25475914766627096899847914417197567]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 12176696282203223677743554607321837425444835616394530275969194688472890581511972351036802101997703783274449107550274971205401621998126337297759297195438153587674336892095015158608585527864573898342850373134889701564222938304482072730627261306104318071845671701906956987739880961643333322141747812882335799699024537900406002112035074338844291364614702728457496765169460937751667672757863147677226249647500235418582745761393280875170696376378134620316613618779937922082493688728189246071782887199756386159717816301240599500755299994627599520898298312731879143653634067187559471897158019610381560668431679753456368082451506363119350318514239080986169203781203176765333918954843575722367511078438392336667596385956556104142370441494815115806354641473936555550340244587800582893310904811122436000560308430913296580782066711571808099074289145332181714695700095529586368349739347111894044317460731322159904239835279173365372107779608842410928693822835202132716062152241701719956312105119779337263792494796414902222217213961444557296835264581130571941683088431587017566429678287570410286239859072682298537725649484978784331716381266947551951406121511428006053649793205469395059230675424843973764032571343109720229638799181741104489630019569554186451669708172719006772060054648276919261183213293601035134583250003416348909491556307910227407497723456734973682759499946420024962221828481589627660568145684121834856770087913965820449270652555832199424958463083431708432232696091228989049176501200872661854730429804943582226783311785784281202861669085956894987174766940675793737367546054850441116821614134290753131226638681657811664210413834526413780439946768320924394486802005641232740640681219338390216061518786254254494142838623154144652358630496233575295834458777561684713101226005143162588882153105307738908433901203878069925910917632172605581633801049923243711618864820414568620723178991055526805678129533723914630715808870776750501093526642174511931494664027074190579124883067370147054910300939180546170997585347342077056971195653380872578776666276739749164456111954531484176052295635199362930430551234287982167843513291696380002579541366810460044937223248708194939555938637386337107343149768485761377278092517617068598428818661630836100677771321246320066922906369884832933379130098698812482675660894011017683958769273790454907497388917305318412707429768758296426952911147040690147372911372482428199475473026231499241869951991647417598369851257406388621684793420790192614632655562832121027690942352926068253373713093573796151116983531034002791437679512114725497460611397384860950002972399366172595761785682836563445927249627608857570166803135495511181073137909573844261411720131314348337287390410910844736359348231645103260655327033349724053868099284862954604942536232115714683927864284380013007259633716510166640510286214084256771742116823590806644362375767086995025136355270923327166707934287490081720864193722607204493889583574733630051672664195246415305505089780761546669887205081549581939448279139882130235538999122536969296933365572212277366410692010751630051460010823964696240416276797828948187131322932177272748088283600180926888057611205133957079339875964708208285864188837857997070057735406946929657123426374152220374027448256903172590496101693665115699288517748671218442832642602192690811875301489337327417496518515028052781563448528854606756824108703324912567822262590733034419214163061532710371457084193274140373849333809503680412918956290664328998568786596141842035237843269519891493172697882835225612911866072135268583215273464410839389730044658818435803379216656734779061270712146829865407038094337500831709389478850495931946432977683715273471968058557905202242601536983273920023621785698525947416771478481905331820135421751780528893806070754553219889092603847418414911574295559385505805390411823857767022128279499561359419966583231615637701416668663569042102210098762344576114232308937546324813390028648183130592992634044848197676065511333014766270291994902296198189168248013989684289602359789090084697455174135858705829475889020651723659229699503956205881216784631886543521965851586400545745211596400833560807081151194964597050288564615796603351914990386114642221864525235181304701798514299051063850942740350550285822316743261362270218207382686149089473937488352653340473837912836140326657892577586513526739980167516147482138767238361219443195906)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [1938453072505124126963317885607733932200449,3733752895034952956850417570310,10304662541229516724192954207572492,30506011848043778176258150432543246,461828407164757958756635155,22717170333583424789525594194350614,3783299521304960605267365433880,2416735828444972180940004954649,19797899912666431536179420566295066,2535607095586705494845100036635,114097164829,31073919316944844212372974356173343,4129908222390964493305439719979,2436488466673677722497690833452,2535602259293131190784249074221,2535607095586705468456820970030,101209379376,2535573237251068093547833954865,3723878398533908723922275439155,3723878398533908688737902826037,116242879030,257528946796050270118875703,295006385145928715806052921,1911609144309554043844301951547,3733780710070000138483015848508,29856974740725743914825768682164798,2535534551182082505856134976065,309522055369566930322854466,3763492480676610742045980365379,170161711725250023999448101722733056585,28558900509164714133691705498047051,2436495720376259463445486867020,4248750463800889492696113746510,3773381488715303467134850044495,2535602251470702804849449210449,696981374102783336583550534367036677165650,85080409535686973115830726668577968725,85080734083956028483959120700346536536,28883270503974387380156560709915229,4119990187291991602618944328286,3783299521305122734857977959007,3109780340941191465814249509474,111947453027,113021063780,3763492480381408776077034000997,36749337333016075899496,27747218134218052375146,4209121870120538982411681272427,305885979580639835958940268,305885979562621034839183981,114094019182,309522350517430315079471727,305894981663805400258056816,113020539505,295005647186089369313841778,24015403004543193405159708329284211,251480184924657298249781877,461828554846790343225610870,30506011840789780320504639868670583,4169536812676645655884194386553,24015403004543193405155310282773123,3723878399419406482655862362756,372366714822651027402134149,309522645737434884140307078,116241764999,356648170878889568489378442,309522350535497500080345739,34831632655246777520781,3050424501049698372594478256784,696981373615926283982748220930853237166738,111949288083,2466271563903663596975080739476,489630011036498777707057817,70456386216624325530816945786311742109,9317956058027188911068416241286539404453251273538647954081,2228553225847625515833628431011,454574999821002989960434341,29856974723800339718409370964759206,37192743583977506771624,3783299521304906568672933286569,3793203040733890052314860622506,696981374102783361978372380764608531010220,29938104371886057809117016161915571,696978714916565614411619260651752140182198,696978714916565619247766071640161929794231,114096771769,2436495720376259463439580762810,19959772940113096557003625862894268,23909826915584906826430,297423793991242611088888511,33649779844097590301377,36601258895891119215299,23909718829193849737925,33059484033738884518600,16772098722737419833344466591986353492928369358,4540129834176254672,23909772878986988360401,32321614270791040504531,3763492480381300700669818606292,37191554706249824998102,3793203037191682791817545257689,3773395996563116707419159270106,32026394321216353145564,37486702611429177889502,224883226236858982200120031,470287197922664710911759073,459410703171527897864082148,295012731564574974148907750,30506011840789780536690616122512103,3773396000105323967916474634984,85080734133505069652937873131429991147,3773395998924588214418801169132,10385831803405642649062245852812017,1911609144309572045044376441586,2466254643221347166923028042483,2515764992124405309390612992757,2515784337298990773598057009910,2377133843235266624492458087159,308312538371242875119604472,278084522940441686430323449,2377115705658155273126285284090,2218658173032152608243228480251,2466258271770738283597288837884,2515764992124405432535915303677,2218641246004390461198912328446,2377115705658155176366040814335,2278072040624018564600384328448,170161387008599358048061608591216218881,170161387008598150450893962625955009282,170161387157173929478096770836324029187,391706724409732243803738884,2466254643222373994235138282246,3763492480381408751883483222792,3644650234838908650420291539722,32174472685761461818123,34535655966782998516492,33945143970446965805837,31583672463447323906830,24795162540335207420687,29517817253581004346128,30107896891158669955857,309522645737445879256584978,31436639013189729227539,340930363327552033328272148,319167042135229309839872789,324003335781555780356018966,324003336069812544786797335,355439244482743809409618712,423142632912737698654917401,423138205676134613663027994,406213243949297436000260891,372364058473490014717514524,379621450313938522672108317,301051014243997462827766558,297423793973223807016080160,1267801729533547841065361478433,3723878398533908715125376586530,3763492480381408787059264885539,3723878398533908730530352501540,3109856503562975099229216084773,30911660032861337989466484223644454,35049271596843900279592537636475687,67796956609947007405797159546214552360,696981374102595161235098419262847787504425,454574852247050402700890923,493256788495342665231176492,493257378863210619048629037,4278463442890525758129441542958,4090253029095270880087980479280,4090296556919147956344774660914,4090301394983969988251246465844,4248735956100614165207198208822,4248752881947676631531862561592,4248757717651027156438692467514,113023030075,4169481191609535217681524429629,116242486078,105503953727,475112864947218479671546689,475123491568991181428036419,108727407429,109798789958,282920816586768161509872455,282920816586768159362388808,282920816586768155604292425,282920816586783554941096778,282920816586768157751776075,282920816586768158288646988,282920816586801147127141197,2317687329479129040465861415758,2515777080644479486748745667408,2317687329478804754899579442001,2317687329479345213251196425042,2456355958758781233551977091924,2317687329478804772491765748565,34536232493501968683862,30255578934535570723671,34682797512225863111512,25680714368654209061723,23319495072034088424286,25680678313468911031137,454574852247070182097589091,1723408403692193909041206793063,278084522940465881591714668,285340734711818994744169325,2099742175634949512620741104495,454588134028921648417870704,20528116214689959633003495281267569,2060145022143449308805405610866,2416735833167861145145346495347,4248879824176412696227517305720,2416739461273719756116578145146,4576066273292424060,308312981777792936201655165,30831778316589461103425851427263360,1274152776152110217485644034974033486812033,37192960029468036305795,167502525477800362327216208234809529222,155537688445777277235920120474265064328,295011698492852656843920266,460619628919076135833965451,696981374102832883205835612903788915725198,155536227676480140585005276051056497552,2416739461273719753907621893013,229723062631075843718976406,3733809719270985422684650345369,156867889997223168094090569998993855387,308313128739110827594748829,169496610900009478621495456633388405662,2436525944407211570107343934367,3733781919438559667073521161120,455783778066684812883104673,696982703249669319147487277505383587353506,11151717557364347468128461730841824816100414372,2466254644403037672546587513766,85080896313483610685307660606423372711,411048357058066173695497129,3763492480381300689674970960810,277153449070441320806481346283101098925,2535573237251068093547565323185,77103986340849304360926145442464535474,205712578118789324550775387671112976959615815510921522962369942470,279811905220486822755186768686405522376,28883300214535773545715035251446731,102285611980,84416120135610192093977317069605344207,3723878398533656513547049145296,277153449228916991009379161167478526930,16770857370669050256152377948602193532389823445,224883226236858984347603926,24015571418791378763220315990954969,3842681951956134581177951196122,460609592719251970575700955,297423793973217213433025500,3763492480381300674281539539935,29856974723800044570495395517993952,24989077562165678022353925388538849,2357271185524753552494847103970,4159633292952730481638818845667,244588337076039802588686110220977738724,2535534550296548722721964987365,2535573237251068084749593252838,279289906678997778231399400,2218658173474874466012257719273,392916535835196397548016618,14604939473534092629258219501261805,1812561850579875405708351378416,36601637270827585770482,163513705180270131314024230653755331571,80427868072397680304756257846635303927,277153449228916991009307096971806905339,36306615475246240863229,33649959783549092664319]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 181016693851202160990938020684836212235485475791797938270705177942597927420197733481072380068327177495688314942469251812068618081601515785092387517919206158525040581245430382603320345869014067253324134188222998820847429712481814716148366194829797328496327853235227599967173165426878484153138507319627789319910094632660177002991612286792126536280832607366627580228012679106555135668780240518212443595730701212632756975371974256909248331620686037732767285291471347400798521117366072268720766160800104746815123488651295793003378509638231973183344075607638172712185480665130986468221095969427418288084896919559758724762235643317571228896376005248591151485819642890658686797937697498923429395605239145307956156044809705926384866302643064033037715962655317665212091075953794597569191611053077317943770229801492761703202822788390200469965973101517261856707895039745919142367076405384653935530853037605190053505724078084450798930842539338222960773543524367317781089994893387695643977793130909024591585586302980946990530619088065853194508660538575738612430503325990054428526049664922760709206996546055150552387648804412668601221123284635153125007195189786177368304116607761822959487564734393196269604583477899975756899995878018504695105473463465499329668812712189016052745058355949552460892650992640684109217419643350660816893500331339008007810040540295618584681971091400793542647174023848925511176728726999115586494998129890413020137899979814291117350718592306849071722757726064446971259001447651080553350633337964935422222762381791148547271725644446785554244067584521158285235928589045792849305124271715164943087742738504053432634553284603636114271508376331977306359050706969756355935295889085924896552126337562570376059654962583551193164289161330220655704108612067592664112714066421333043878306962779425607294623005560959583620432401087717054945888298184584305515317016463598511219047671441353992823844282695725217970665767689467628737042561345014898790391197139184716097697702832942270327160764203148899852789783461421619240358120081397337194641993105480919716027651968215413089741952230983510882148798754681597541169042380434296997134451360405171978476489548552353573371294022739437636483589350979092756518384573310329103102161457448630083361123115081402864887192109290191133424953261744938015933893646575051937224316790347829440267863321655823544896758966597899254945447750774543872265752882317880545141161368052068010599389874804042191355179428182829259225061063430325584192888415985434305779127031889999871828366989273090740130434703867491267484559771510178010248272898171939058644901322202997812985109453155655713558383578142504189864630298665384511880873458486602883317370456270930772250990194104646175758271902530284193812604953927830579348471566691585101250411962578114873447344546657236353762139230559268888482243539605506030269271729389992685402481277743998131095436762975984529556871792046095436178504556500481113070247756337784303482399051103543478157215569469432469069307355544083037745473568268309507932109154495766107063811153695160624534147192932681139454654187696020461275109417564183262383358523694524162937695831606639624872722043010868293707307441308839810719397336988104468733266480623767917663662343390483665196016823628220469287338371029008835218012153824421691088529526915743546788007321457042501308524142089046157784971531350571215494082430862190600249976934484306454761764976664870255063855461948166064365720937607727074207278422722292940777678395624310148230969220994567200313514353841989846642656180491001972437615180984398248771603939931248786844837334523435309523258676100647650301855805699015878967507281817608288413062943948750879764896119421864638094047372037727399142207427201618288972968329349728178331751604487290354400865703859392169943793014688294204531680881603021517154426840476697707122974138438957007387609752338921933913849407720276278146678875326865489911205260565809255133220544681912447151676494208446007411658716715133624927850)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [84415795537818699746357208496049624067,37783490024808610927621,10304672454428764718536550725424134,2535573237251068082550569997319,2535534551181992440460926030856,80426732138609165279380033112810230799,2436499348039162022868653216784,1257893376615039338133994116113,309522350535433726526886930,115655493114773736200015095461575529491,309522645737421678457885716,3060328028448395935792596390934,2535534550886862565077272663064,2357271184491735884367112213529,3109858921414632362678089487386,1285053114875170652350454271274067161912352,3763492480381246525530747343908,4040787420632753455921579234351,9612937585880030404177053209725538007038655396531092526134,2218658173031143797527308801083,45677323562231731524274072920384882694458347557948,37045314008291889779774,29856974723800044570495395249558591,32911838036754411623489,1328615238961551985236105982890215088198726,299849025210844260129281097,1350402617231220314772453588674158735266890,2931643918988356115240302416971,164844069486232948137899918192171684949,298634195532309352269354076,34831632655242214118494,277154422952952319775224271699652514913,20690504250582622562749357264606309,516713542176878468666013457419403722997683510306693115406431949939,276876482834883922386097270,696981374102832883206426034821534257517687,696981374102832883207163850541287111136377,10225193418219527299371861103900852836386578946086748230798,11419370057883928557015418172918104929554273430,1285060426603059688532028570113119282402455,85080734133492979066594167933251490976,2535573237251032055952574289057,10259567930148825944368897178533389917207008420,2941451927078907481283363083430,3060342538067312797528396534951,259947093583189105867265193,2476177510334664067738701993130,3836152894397205858900489783390719197829010603,24015403004543931401038843736167596,461828554846816746537981102,29856974740725743986936139279144112,3050424501049752422387882267826,256315296249730074923406515,2693894148418124077380078539959,2270449032992933821782380903406934020232384,20690514167402745472228194331530433,30506001937269466199600823354561731,29856964820279730287453196325000389,28883300220580402643788181124977862,36602375944750834128072,34093618750726335108298,1782829525577892162237975368907,2535602259293131190786664993997,309522645232919560387007695,2535573237251068093545686471888,461828407020607583086941393,3050424501049698372593137063124,2218658173032098565047700034773,3050424501049698372587767829718,24989077562165678022353925388408023,85080734083981415483268999769270228186,3423140386208715996,24989127097901136785827552086332637,37193104124854432077024,10142403264407387126731452154418401,1238086335987229873867779773666,85080571794990405781694210867874370793,2278081712620871291992487630058,17525824341162468728607610947966189,309521759789204022328333551,261155133526676654541411569,222466703393909317098968307,233349840089919731243095284,304676020545159103629890806,2515784337298990635059591910647,24340010752750362402902629859857657,1393966071437894677935985379582717255881983,2535609505025620494827547694336,85080896432399606900892277393736373505,170161387176977338606333118722205422855,3525804365175551058874964514058,10142413177601617588666006243120398,36602447773617727247632,275661652219459536560624913,275658110444597381373498642,374183153098463745821511475211967241250153042697917718,28485195987994196284695,309522645683402684265075993,37634781048553328579866,631635859755516942799583184777927449515293,3050435381382074904257051628830,36749391391605303514403,20771713137714582828477245588116773,2515764992124333247398260118822,1604558906218305766707298178344,10304702164991035805212681543062831,23909790886787887797552,44214974365898902536844484252674918008472383722802,2535609513438380704522493203763,305892768721132856131065141,2416735833167915194939288622390,44214974365894249751705042562472903095274088568121,2535609513438380717724418381114,305892768648932309475398971,2505873560773170629250093290812,3050406367162404153156858975549,3050387024349290319090063021374,305891440483358999166457151,4209198039530868558936199533888,309521760131563356989199682,2099763938661282206735015777605,196734912025631659155565027779706819910,4413800345921787211,170161387176995477069626962895728022863,30830500685096632955841576960922960,36158428903343928513874,295005647204103770776638803,30994037593426349195068616033834326,36749301299813494134109,170161387157173927707209339760207074656,33797732162838648165733,85080896432399606901774991719746803049,459410703171492704633394541,24015373314535170207209913720804719,10142403270453787094221273487938928,34387757689040325973361,3723878398533602450560311924082,277153205770623905612335743204943074677,2535602259293131190783443768694,270830672082147016885278072,24988770503469386293974805406061946,1355847134777367443422545410804162556204411,253908023169185270478725872963636598144,233348511491954676949620098,196735561181581219042491285537764316559,3723878398533818590357076350356,3723878398533872664346716018070,2535534551182010454859166815639,37634835091749663348123,2060165573882382757501375616413,93547479476062880168669620593384531229660452623781,1372183344898026820885904903353964824499622,3644784435049943125576337593768,3050424500459348492647939052970,8386082106241005575766353622873513864410600885,1911606725867618993231862175158,5575845161403293275908102450942037030537991623,33797822254624552359369,276871759909884328860095946,625363248862177752031207093051114491096197287082891502167722694102,299847400960540079474611672,22717170333583424771511195684869594,33507352825232333363208535753201115,3882326258719940343936451810781,5709682301696517132684382637595283649372755427,35422018535405181605349,2297888753102746234897924625894,163513705180270131314024230651876185576,2307798318193863333446559864297,221259843537527143557633514,281713661888771788001646060,1792733045892301342618720015855,37783417958408547636720,37635411574486292731377,31436639006588096058868,309522645467177113512547829,1604558904890050121407663052278,47815762257045511869943,459410703171512495842432504,276876482798848542256010745,20041358196073042856597324762584570,151133585935835589569189371,459410555597586292834473468,2535609513881102575493447620093,276872497851709278186280447]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 5991116662354527075077017224368161857128485506554576673112258807973306573957221572145553642024588205757526457035947296310999567322003471618227587298509355410345056175928516465595084827990901461560618442549690301115442276474110826667696670308838450826189674716692447914359522861307992728073868714790558186969681822850227669154995961086501411646434384125187324715474225915672423790605723789973817076807425599356007922843470926540600010272000860875449670064349682195454882442718599724718507343796463023575694789799763333174191019620746858618852644055946270925572178353734435061478056990714628211865339008026126102566183024212608661085081139546998133921320768346166612722859890329114333363910723745716249043573404821949283215025300603433493409514300364613788673995826484534332023665779779905540876939658693893773316764978480606032775802514155529435589762527853291314686892879297711538915738541635701060485442398965390458744824691295888722967713675548772331348485313778680919993612644487808598723446397760776090427858555046602635395193704887700761485370496076444406243135920387747752630609975793038519595415377609289069578630183581358688923633530101051787464658012134496829779024440577361390308791451561584994899665834219936231863985621275619503226491413626340791783701930227924229694094174770022366497226429836733984984565562781545471528077073496725534797530888864094342891628428196270363460412633058671528283053627373019263205122802815451173334865014702151962724828393474355595046002825156051321706425507780402185035967832235626530290179020774755598691465030474530039379100563347653042556815480380657347882174420739022031763534292969252151280340715913518146305853589313666064659532493228427416498791961373077877786656218099779623326962743109649951322970539271974289193829640649016582654381581776343881667109501689532234344983622706494708553507067776608293267943952780888120972556896597341476575408561437359915072287949121295037638727333945033444708228579811762618518975803637733297037128841431152108113946342882023603966886203239004711785491588213910507888900447619307702102235397399152844349921508677432110697573214750402642242492453446248203698646259796195051890330467158772292738547908012338396743037843002110923530773070296937474614005346820857423858762997597057268067229429702641909096231226061506138091407556134948016079050694002902104681978559875080112411354923456446595695533638995605759854322019237232960964959840565821006744977674051070460255166697817282681750951237366527852881604861588512005117714923849298687478502356228139613749488307583237348044467227218774272148034017107086546850792686465512238829872562570372690665116481095987834660235720461640583776635724155293893663984976331168422538346025453076896745104314240737779551121790420628763475902243868005238346133811702392890540569608855292340001662755246646385743088371559529851953298181679424628087819330901705052962904109189559014149013738545329857284412580252762920444003853103173798337272217797082660979512635916695728636391031430227799003718674164585163504420058117888815441480582506695486828738732300300468541977718952040599711047598008699226545616040822585469940790068491539076242713376725843062138737040475048289205787604934753553362484867726711518342833060944122074098399454417274579619271303179970584099853262364510584548021223997894666155705228718156271060726992806883961301794285383898429312018771938195892068947244339520192904670905036731114048768341633091839670326402991781409761348559872601746391519268082704141837356729633090291290776701520533865754820698437414975264266128667865628580136661179013304126413635498991667409611975443808410041927702275399819086558)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [459410703171527889005483522,20771653691199793709117563323946499,454574999820965605759784452,251485055405562098671162885,3525789856442185959491767670278,2436495720228649453464509322759,1238086335987392001253194372616,2931588307957733810748174931465,3050430545678850488933465331210,3525793483957514632296224036363,2525696320241621097392370750988,3723877189607999037300553324045,170161873895369779399574707825848227342,3783298311641415384663353431567,165508034338067274143234313648702625296,3763488853161210071018967537169,3050387024349236258299932612114,4090256657200985369275139724820,4090256657200985375872209491479,10304702164989264179202262459258392,29856964834787577992600490628912665,33831970449157917228006705197618714,33832327020622881016240913838642715,24015492190628864643006710911538718,10304702164991035931339861804750367,11419370053230332051832299592310996825998759456,19960169089388443691848181800867361,85080896363065285472934564519535351330,85080409535713575534448336886492698147,83086648750910034172654521025814074916,85080734143412215417198796830121137701,277154422972770233947747054236986676774,1023691663359497750948041213714282748483111,1248192555934793988723529972610682611881254232887858728,63075383566513484944581720876392056029989186905497731722253865,1198451699891823006217954694700,29856974723800044516414816594990641,2228535088418015971499210839603,1383067065512405376094352912951174004348469,28485195987986680092214,31073919309692027308583129391076920,1743228743095197694121862141498,24340129601038615233457584094713404,84415795537755828520043403888373798463,1257898212318209692665838442051,2139382856949714265776266057285,253902993706008952314042989545632241223,309521759915322405422929482,430393531643407235837728332,156867889997223168094144632985731601998,309521760131528175302448720,1065605694123323202886403400936096342299163153603368532,2535607095586795531661597349461,308304569071606643158718039,2535609513438380704520614155864,730416145005474574574114663943723623212258854901978716,285340734711847580704872029,308309291618191715114620512,299849025319003227543574113,1306833179064121059883355887641496579348068,309522645611292308568741477,309522350535486500937537127,309522350535400734466938472,2436525943521749829174854391401,276871169560024181851690602,85080409585238430070431362307766982256,305885979580635433348994674,165508034357877941549259241934612731507,631635859755516942799583328910709858899572,270826097595949486737200758,2525631029834655677144770385528,11419337375486687477512401919047351423740778115,37488251812312496772741,307100217071619417765320326,5709682301696517132684382194459074923416295048,307100807313368986607195785,33832128924828120053757395245602442,308312981777786339131889291,30993245275525609444835444854232722,84416120086088964778120943507185505940,165508845664166816708965192033545098902,10385851605610567035968202602878617,3050424501049698372592063321755,20528056748832210384516832245716640,2436547711122496689609221281441,93547390322082746477074672846488467540435979343529,309522350085040771729626795,1911606725720009005243801573038,2535602259293131206179828700847,276871759909884336914470576,301050276284162521898817201,2535607095586705494845100037810,1393966071762502398335646880849525170116281,279811905220486822755186775288039216827,2535573237251068093545686472380,2535602251470702804853476202174,20771713137706170212343157909526213,1023691663359497749737934586297354733590214,2535609505025620492630135150280,3723878398533368230394339825353,309522350535468914121021131,1393966071762423160502168637379266529334991,19473421015406978902928027141543633,459410260377623521054332627,1339506268869336162189759503699724905354964,165507790830266260795410344103956584151,3050406366572054293003138373339,2525699946428766116524559079133,2080055731869835063319260601358853244458718,6958300782324171266577466914652463960137275104,305892768649057669907093217,461828554846766162560095971,18601070166536049604659561728075665039814694630,224886916450593578097121000,307093872184388361979369194,3050406367162404153156858844907,301050571432061099081242348,3050406367162458202950262363886,3723878398533872686337485444848,849415240650838179300410996046792847660785,1328619227943643237373080599403359978264308,3109815400085126236027799541493,165508034338052766885824985508929738487,29856974723800044570451415052752632,34683914569881133913849,1812555803146926324958976579322,3783299521305122741461758973692,19148912316906225125729595191334655,295010370147117773816502017,25070177490018751505058565048178434,75109576449610175839352382375251351299,1377619889185985844709109781175043602913029,3723878398533530359980925163273,3525783811222792113366019249930,1257893375287558382342231791378,84415795567535306647334745246839346965,2139393737577238702618996643627,233349692191672781339006885,1339503611224640976504080513083081382500263,3783299521305104727055732283310,1911606725719918937649300936659,421299992171539187036969714517026242291894584381392371058553526228,766340952447851745319769006232170519763677294237718505,28272963877840083450140535425121726326077512174124678918272788126310995961,92451174820331027049682766128050499124564815910909,12489266756997994840862671135227917655111243775]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 207127162953265882684654785025395733814223631155740701912751360565403857139730289856236659612071429075632082792508831910988879521174916483966143161248538219856317665681132086792036892089255362499699518529530783686493064116715803740509819954516197103774818146536206529945587776588828728842833697971668973837867974145113778328604626804064126865548482428925935383592007649950949763493268819644444697987488328278705379512229771852294844811420648587871142183403779915626071942360400049272037625349195943984110468661003866545826664870873672649909422889835219440259571188784983599532635100774090515694372871553495760328975262864078937604820604090021660398811985676301409013255579692732187743284605794943817907859449901974457637686222583748446530542311448535754451517232928846939875387175626442328129268958333519206131456454948585948687358510488062905198398523885278593024409543897490591899229170703068917015912051010871990559486951857508745390646513577326095003783993075560869035726085193827463483278390428038931835682200952612476000803926686822801946257468974468892011284443273667018028323612735891646829633323129445856910552317957235921177002251806485220749250546990869014799339491422245500804600350533870541760952398937669060371271993683915676375360267776422835045088125062469510123364463945217535035416898059125573221404353984456058575659569568558617149818926827283764540125355304354999590507827371862906654112965128976520937470290793041639291498039849532710874723408794751716633293093524206377049434885584594411202854099940678548430941182087723516227446719793965113241728372980224336044937403584166531558387857830888467527818206316214222994489208438433640312129989055675891027540777657502274656008334433223895243332016121772842410948700586552259468394466043133594970163291771625252097847898423947962366173825489772309754331555284026522591146514484203571297626062318416575468513429130572777067835642296339334506696151271846054208554764430781132746245891064309577160583711656753041898678295128766560021120748030420223063250428079427338607327674503715516995157396202322606201383836814024049907580508182852604362032694281807965561013819100919678160534813731478161311438585593955649194948186824109778528794201612519054317034693982538006717625961022522888237336340165791037607811147778874126434625499972947866497520629254091839629242690042358234435314609883603431085924956421232043994143092629776541743098097143223942245224626797356511169927171062850095391627222066253093543558786048303114783134452321864469663815638564227029557532460001854114013421406703023004813886264965885249582732814203825071146602234227223832428392004603276808150106309354364426701613330910026748447790853738787649983918616312690710304856467452783402827817502735566938008696415517745270360689619705523884512126813457420494365891111527288774077773578043580246679501520137878334337790665836457289913329898207067627223681804590623751187093812981232594741612999447414226255045798973316254494719773480115588508092128744649672525453027608100836035101464581488864360651089450936867245392974374516159467210822196393515612246968160792747912539818653868905802279724097529042183965630693080500094238227767044787607731347850589265687577632994109618746397230113535018361785198721630444325134526859265396226923149148039268321734448701494160844536279637602953054314143963548548783870237990718113431419759561330404759638411164256482717313738756432530247542)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [20365847024664450276893810565716065,2436495720228649482054496196706,284124281611710407660214372,849412585440368900802466848523251121002600,849412584791272351811988817320238276286569,3892272080959114297225393608810,3852657999701982128428621633643,3921982652528405034947448805484,3852658010328423739553097848941,3892272091585555908349869824110,4050728405987642972412481509487,3931886162216246466022165583984,10225277227665946044080553315873211386386178031136381540465,516719769356051095663662951292560712659209237486848489643510470770,57004139701066619050608292713352076936820346263668,33102437573460959558703639044167797,849415244220879029128342661379044401092726,57003961191643238010352852157888464634633917700215,466977911762006476343781212309861290228713744289110138,849415245194553544443146553105021904558203,8729561575395575522576734840741616616709786133146630232188,625363248862270541309016433892254168487883259737911482175373580414,6958513147102858533107863351799659129135634560,165508845783010271029999256279255357581,86236982668292640392047207794899191992499171104937,15659902110183866727165924483832044,295006385145924310243318039,155532820053384016863061855397508290840,299840317266700586930936090,24015492194255641885658020816918832,305886717522460378378934667,295012731564508997546547596,6958387899927501728364678680454292187407128974,766340220938508259406779406501453193766002184487311808,6958491356401762521767549457091928376370993601,37487819466750417213891,30587597083452576180506879792650694,297429254335577019732662727,2466273990020326920764349258184,164844068971187020420266974388265163209,2535609513881012426525422098890,270826392851934456319056331,28042366043825785510348,705952793153729692020623825188685745025906668609402635292502071760,27156904261108635736530,2218658173474928509207786166739,309522645611279106643565012,466979008735815261828708209318584038624826113342511591,93547479519631654614088041470334988557776313260524,10385831793732464285973217432345073,51428270728510566470757478088259787051414502473528143495567868,516719769282470351768665464431923058327244150653946931796420729342,263199800627074221215906678416163609087]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 591633778938159389911716436525784100138692894130256055738453690393014456882472698500146905213999480820477030200554168964411482209178344974703614595813836338301070343511620412725130716256757189368317748894720907052643935488133311203859364296600445013158029842239223128205793761981928164895639773929492888298360100270370736186044604401390457084835126309509318113946016223511301797045278404710236894159724248826961915140835423841799522670114142261463165007689061829653378614128458809464938307033194006350993730736035931575460800302296222899051316258541490101690413742145221182802613384603670082222823991395092317583264189591709160151209909791798564569736896506951190276371926741167247865497931222444710483221265617702237124393036149261242740854303566445549527407509071441732580072962086341526218337534861002840703706395232151448588285414560514567050869431674297400819826412882086350974903812249809805439239528082905213211581555396989002082076081602422729620977941854764879127433490311408334448220049525419167322601444041873565462350828187344531053935209268508493990967478356859797262946073086427457186117201225080375221579565267320536131909611274851041950657687979003165137136835868231030783971982971405911477114376446226109215043525822066024145862231772841018618188315910026955191579716108813730225554783707552810127735707740524732443662437125772019478534479237863651969946574601526192623323786302281532829471311528616357323934189139392672159459822402036693444516877639470255140565471379497667173510441409637554057540646864474390518149401404247132223821604156217953069959485941448351969653483925382042488298170953521873385845166610809621987073493673289607422065693704041080844557508048187019741836060832925216810458410061655445944552851522808427910780748003479732765957575739479883053064934484302225812730023460760302614306058206026390032999684126808948795478032717548747644453510830859196334818589796849652450613941849504779143528089468419469672595727553037797425122842801991637414163213342759666553773842898194806166716392743846759840682377610786589052567025974060521212055804440947121510925794705014000730784742104010915599822682662506754400588905248202384086137711558860393812380328588077780609437321962064093750325353033103741110294692867257292073345586340690587475172841963960132103984787290322898412376944420830282660161414518639997984433144758774519812248773797807612367205306621190714240239819161126650851848016802436854110251802827157499664245415853424219832169747024263697353092598642612849232682134563544028035113373639391564527714295949509429906308758679744606131220542870141144964625851196852033775581227577537058094173443911318350246632225131706100488321632235466556959838706669031933682609575330458843374341241829124946791954128728298775678834233280936427206113425988461618385365352299457033699470536770580592778666464650006002088907553044953929880808463093348892162065887199928647261683857679220878329398823996903981402902972671065444531260271504738691158866148044531247456162829040482256528)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [466977912431137735284943073719633184262301068824877585,156867484299476012066131989736880740885,75109576449606548619117637523169548822,308310915688428876219193879,2456330566888990515666221799972,229719520423813146034936357,57004987167495788228253613285941630838533574662705,29856974723800044570495393638947380,309521760167576760308505141,85080734054256347578266549797810117178,2535609513438434760912161184315,33102437573462435370328911288080956,29856945013239101721368796059966013,2535534551182010448262097050187,615299647443525319996192575471843457669710,1393966071681323180664251965582253780507219,766334007638658292076918291850356071805533622283147860,90624074787994814455689503248164587532471642135129,11419370059213399812906948604243577171482647152,89527145450019997063893385914856695398487108098762,11419370053230332051832299592509155209603062522,37635645818847963880221,73925427900986868637834923496443363528582004792965009168276289,20771713065169145133757124698577743,1838043842337636181925849172654952310749936032292085582651007723001468155637406556,742366109886755407638966873403971061108903458544327587,3451292825271327409937827362658327852819933123539579086016764336544676,2525622567353521822651808226214,20689969396403138015857527845952426,11419370057218016039194300766138283957510839231,170161873984474865122382932414944910281,231612340943155642939699110378086837306270938439544129996776709241304007842791,3451292826878069294765758722992481838995668310227390104869130910604278,3451292826878265561952237098444613005365210437586460096835262400568319]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 30524379291107961744622414123580979528061481215023423757903512857697842176999631922930023219128743761377233779535026884740164083392347741964735778912610746728954400567790664343506878655359679686003288844222546020863135880022501517382300617311046524739642768074488715989874363822952509352908155099525276968255521069920397242490629232660945090435279606718236660551484641002488413725625476449013745869251583722319114023268230670236316937605438021224152873333799781068656377618752101590206747013059332874562802131173008315837771588627804934583377813364965302114827611065437019802268529506187180322300926048779285712573508241471847183782975524998234082625196418859626636818512684687812058706384221366259104520386186459101286202404753655776600815808313376377368815083525385937395801269924391301865543296391006968757554182682497603406530468929481390186159266805754032220641748345707254753587278601079656847023707131025355097446481638725454409542181043404556331465978311743383789979776285063333524199721028514366413044149697942129745820502564385280593181010764928352654687886701478390884609618831708589118169920175614956617046306646758057700435086656165113860430237870936204285274218266717387604264908817310882778403765942215086366233934096808543574242869751805680791419711928949312508197950563515147051439852003543469469069581130799051973350726186468341859192558111018437185414854513940513863833812791303487521587536795433245660114642802526451519215136537622425869166699600981575956453139542967458504292891321447853349167159959582893714022283190284879803972098559727858990400340730934005637954047308305174355239626312539057286044340805264675244812639892631488725395720639289653212014916419819649359707969808891892868051651949208774406729530134447585493315452166260364602332355739124971885197678482747746373406473891134522888608011250215344713260697676665004011285518460906224487991066645001832568237885681113616701650948823053680557462741990881731158665751934062210442822573554289957805002270003731281383571983546899777402635286123670926547598111164279211306532610084790178246771708285098951365052143597194377492387903370697126268560993204367946478015266088085715081108554903008721006717851291514779597747231479538639894962889063299384980723109461197143665499813745636908270657416824647862440947874317417085231336840793203755452420329778399852081846370990114214897815601957905540570246666385566770880108428241060768997729988908008037438041611264928839542475539918328902285254396517074460522147756542693714762830981083934004071088586242359599282469906099355673537185797307326341238895332786493827514111835041001791760848125344081812255278478936726971578346014047360253973177001047721163731659261439158977909287630736769753053247851892872228622010860310499314857326843997709282517983703320087425921252341331042231847333327688449955002151722649652570652441425505612194468670966598844934647284716925930565366327915890723283153311613746333302060493828294063917440480056379327960843172)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2416730996874286876269943594152,3763492480381408787072150281385,167502930630754755721655959489313643692,36601078556171745664194,36601583168238294179013,1034566075889628501795970673167860230921421,1604554069186609504696944336124,188614861280543357048593661,1393966071680818090246858010136118039551290,1393966070950968268045935008809432984198459,51428270716537943630484154264007923794089013372434425874095443,10304662541230549940045854631140693,244598073632907526755891784118984547671,244596450564770259536545607847633001817,2535573237251068093547833957722,6958616595600858648449882139651272690488876383,3644649027684030510063299108192,9991746624980233900810943055327257605538880866,849415244707825236393961784258111598370148,296214868171627981108354405,24015492136224988880823779756383592,85080734143402544896157597950016789865,10385831793732464303987615941827946,3525793483219698919139366247788,1355837825961972323916392469679997606305137,2535573237251068084749593451890,766334007638658292076918291850356071805533622283148659,75109576449610175839352366977792908660,89893234744565843957582628984457309559178437762422,742384379460114215922036672740342233127192585692814757,3451281306739426161495532277874049951366398244388519650951123826515414,20771653644047259075209377581243877,745381921771547009842268616428543604655320405480709619,83313354814842352242618033853540788932875117698552,322080763987611481172638183660636007430359706747486013373967389211556525776383]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2591913472738724134851825987016338766540248589713827322862454591942882387916820017665206967524720624967866655444879651585798172366336818476972409711639544282929088737131265206051192556115236561292385877277050348401547433584679111896803813590802068805627228967505697533310715884488536232461573087584688168400232672725597870911341522958993525039271817740961477177706213109780623256088637922116439286152677860177894973264646873735752013460130300556727493377382260816571725858590551748281246794415658355265992077023870040105548524855228685958835565633534882141984479516391586340480192210296073830817399778229025135633258192352610689622059351341481924603721669267652823186263898455466149612060564217983113913444951925552350890681794124426994931152928527551976810015181170070974584981552751105633574556274359965194814455422210821220558210179146698172290957661369929433579232633994588161721745810910927696737556194609193409298575144490757437746757351787932584328652089355082269175403735621696539257876700688094393072318896118077030801917845700957997531881849833373784623827210360424483443226357332949130157193391914555144166962500396915070129672798256240917074384598592754662105067163403503060433677340071496600398711040893613119837740929072656025061705550345709784638199106564270959234437021097931669117169169914405276603865474347750817776464853893122690248458100887178936580137144857494452061785015538373625200802168471421909154963230775341673864476014605611305838805407046650134366773495604094847340881665134234084902399946951652190847132296616205670334562860711411093004974998134754402878663778668473538633978740484789335188763976601842678486411017761667363541245115801390293654187271460300323909696468115536704233208048106230042528646608382962623890612817807647607878100608967153863565868438950936735070886396222769503100580588073443370182980497395699436958857216035048567939405408783373492129594134636539784431822084121629218164384333335521661972257218100862226460457093267648844368109146990363389297569295930918949098964118651656416546459914863641711821239424554949990076125834535452199136613093888834349013838574156046298596924126651597314558123899667533937257718361670759350325242953004111016290274425786942010021538193354419704655523134748489478388129051990856037370547073115443620309459214709832604559984198756940742879145202497450427235786580109025139599626206204570632175096549353422329857507565144812990684127354480672794498397922179022679466337643487222316466243911376179097433609283666840676260136491220421807767018237825763699854040604174315388903811152025192737335712557226678483089335068854912449290877830927368927892563342673488547669259809532606131655047325836706606025721203043051721629824599622044919644633051177184613164100308155076744881782418800246709383404014073534593179575542803209841097553797431555198496363353789805659110633717637944364581555012772471147033728143214713985657643685166369425539470408648909203085701090048106735477308993142740197541813308174)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [20203191565916973665208690579217932,15543189196122181331235616846155615215047630741506113962399276189093540256836190248569,1350391978051865876213542984664092141952638,1350391978051865876213542984657495072186056,36749301304219057397449,36749301304219057397450,3050424501049752415786249101077,5783165281515353637032950286742732829129734863105648499686502159294398,2307781390870665064049204207551,301050276284162521898295233,297422908529473087269969858,4107749086650343364,2228535091960331296396007841733,1634276720863646549063301472198,4107678717906165704,275658109363592732242485197,249913362488490010363574226686024392655,6958491358395361057160304187082307336793104336,257528356446190115055902674,297423793973223808626892755,37783526016212301488086,170161873984474864384387068676996472791,2535602251027890870688748019672,30830500685095894815801069962928091,307100217558025772926377949,84045845298562189402021491944933712006918244802528,766334007638658292076918291850356515103852143615811553,233350430385732287898361828,2535609509748077058486101319653,307095643287906451321397223,152368504221229941309698719303516429405370747920360,766340219555862057097880771726238660861803771116527593,766340221161515711392085637916810376492485799547117546,766340220626297826627350682519953137948925123403587563,766340220893906769009718160218381757220705461475352556,309522350517430324744298477,305885979580635435764916206,309522645737428272843038703,28485069849815329578992,224886768570308230011297777,272037974534283957713117170,499298908349729660140625907,309521760167592156693438452,461828407164722774384025589,19148862829525880379166502381559798,170161873984536521077053034848261644279,309513494891216874286915576,2931588309728621241824291495930,3723877190198438989235613900795,1881891329073755308344841183228,10385792179652536075982462998847485,10142413177599551355144972179087358,10304702164991035048625535794323455]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 11886278465812676389550741184939309820348858893101548340489911746261894707006856623078036390496372922474990216308142633934698003683649398528339824955345217484398330449337336285426784157245959767215730726091923996096490469173828682596175384944456004175974496166246475204213519262218532616502525341448765329599786627461794417747881736146858869673992452277318164132138947792239118456779739781621163673637093234665219270916642734697175808503368544879816932655426390266339271752785358711374922112490018297217386068982187881386091049033543438941761906387953333034033971293194299865773475805757202296151040653522236838662071872408067609198185186568361495922187524565466786111398638779380770110384481029273008588901390921148190526563632878793076020278447369239798912151896754933306878870687546056590131549946370645214159377113153484402725863842946935973487524902070507573290994874137709408053015943395296262504515018511316179912551897695415195419181182715350352838975719202521537042464417111716119227235590506766441716866483808090148394170878800830182721425963022933262126150464846929577370166368596356726595669647305053939793974689981046823571542129366873839181358615050546703305539929777696615044725636871565360902806855522428873660670605211635265220268242538191754567613068800292763577446089719170811273971609433264772598045408061142775213084099969255912111219896348594576973792560489877950873292669604344454518947659779851995787524159517549044366809921756763546500390217362654440572931763287698973156595911811860637572334998381837373821980333227150023284578881252738543770295474149471276692947615593807663930793139520748259475219996786181075729893182438870625952343498959300924164503283461946754206090711295506787901196496723174089666874221733758844899354825427060454597914926355213511995216321272220469374682395719615163652674205397222854464705388540636389557344954511495747267781432280557060904009028010071190595151341556790702476743296641669502549419826078618852128393680778253794051253742178871474460289412657173024274630206070296987592927909642402413892760240477535018773778102217776687794224965279482875413739966350644099556146517806761599963901429870117300055460669732963282039463658971674084296261791698470706432117875343027166372050429037232862065732255680978171611053666532488905610316734332155389546229641286616699719374976085065140253909482392777946976390506803407593702201760749603002227970916327355176512451443649327732316739187908093756032206704969955164189343971226245598033843238746336756042101099873378241303805134368891108167704707243188109693846737487339385194582199511742040080532535779479415336533139954599532461031698799467457368576800941509749013494530178739270846741336741394505721498405391541491158474099331484042032678324473675029632386927582949689398385170972301864804508359646820027005625216222866702003172762399423520734024224814198849647893671978014021927810130130186923206319231541868804666778816873358223097788103337414341817562921369073901221960144168326981430673872519109667917143204982928479949818008677036401871395074861575408696681853774540047568)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [30994017786378045936772819428777984,10385792185695245847936828789334017,849401950967306062814632191730037104451586,20203696703488673520364641367891971,849412585440368863325766440485143089291268,71786750255154611560057517348058439685,1393962081968589779969775624883709890109447,766340219020616948414320657510895115810180189089832969,2466261898843615266239899639819,1257893376614931234149139488781,1257898212762012445133373874191,3451291181372653761092152190007959766833503571464899865890910504886294,2535592580064181927614629716251,10884026937243897532069148304969246812118622618,421298986486509786858479550378206380885740013546254536893824639422,93547479476068864290937742145630460075034498965956,188614860127613056348725706,2535602256193159370712932131277,2069085621009592369312520593777255284351441,10705577402894659084896796430536870392251687381,37487819466751490957801,170161873865671311404612815833606791673,3451190793542450181112607136746966536488020360837443553387949566337531,256315298033210503748821500,421294366539632542261437367237190900043257762212647411364423148029,57003604401506774526936707316375065249389517939198,4233208607288006949687200017381919332863117058347814631015551907799551]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 70706322000056661611513956137738588624710441585391007328754707299492490735602948015673856353781220398778740869618143052057430337049409844689021088724767428342966671952383493225675772543676247484133082604954712287199625775869453043990986388675742875249619206233043285699165188912011193282971710562072455738136057835127166263665420579226992718758177091417226021324765470434319847789136218302236739225463971113017568591702804792830988699116335331236029298138045000698356033704761732183880897140967574818939073549336865125214352332323733009222054725805108233563396610703983710146012728361748440058042586545421602259479018998055132993594790292925088485762819155924950319739157295433676133166496631011428087307573498898351066856506042023346557399140789993194964714668585642432847726564341675448686130174687393164569776511576219265595895654024863964329732474759171111383988076788456752626258584236468642853838624283266976938228957735370430047942214675786633007372784358750881410256841095866397952841336290436187405209145787623976636507567961965693592150404022599605088055677549370655678281368657510199271089501585638022497202651612863742637535300337141256130233672713390904781067693996252199856842893925742850421504224552623805200145987049990176768115060339663777227988644783602275025228379904994756498871731105938614612673667047245260778102650026009115705679326237495825968983875465618431269663002769857829784336174761707362651842235286050857319077071002495114826627296409971292902937317936556971717808967962548594163533211316277988714196582016772533088320330459389140222469933663846637071932203241849054364848257487224672455947917048774721713587679521078454335344709326960534699852999655837905609966254076595162069185530412764644339035402082651778533326079437387041682939423221330799306007566118919950348717880180437575159265076248202541760793837766866583972674933795529076969733672214546327581987621488830338709226379618255763556335882447818455494638451412643814902806230324063366830280699607542741484755123801937135545438228993920550709224913172888294451846484379361506593523271229596249029461971391056055941764316370029553187911942260612571857906851698717434685702870897110427307139685709488860957025632520645882702574235336505905020617425479693678604966522477645005291698645415111525200898892203757206841750446675403640920807607169145426045294664463632514087427746004573896630793194270815500578976085057461648717304803776689583112829853674679830576265277166197943934761452009408004444503575894085276196298172326834571633430049142319052049261257605765879832306728664965278171462168723124128858016047722153801196335946655784265663598489746413870741095638713494704993965127595243353291648807499786009891227126425054684619958846532668980117558392844543844339637283721152131363793933680577082992569483509998449955509290677279171388498454984373542363123198375254108254324763032111431689339635046069204548653331352571048295250950835667834452261786121127268137524721994491925728919763578651575867678)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3525783811222792113367361430047,4468072241212072481,301058835699517911549026850,11107110622448928709036964825920281708094956068,2476177510334555939558418129445,309522645665335493895430694,301051014171944261736047240,5709671415985387303434368606771769558005457549,1241453764697086531878890764729037181821582,6958447802918307437370203529830940570388996751,29856974740725743986942751649833616,696982703330828668123036808334367241249426,30586943388243852785925835039842973,309522350535431527503635131,309522350427358332196889278,20771653644047259471532742664921889,20771653687570064266812126936310567,93544713900517412335796699365504709580862186726184,3723878398533872721526152504106,276871759909884330202276651,1990845768713845480738013848365,252573440894564768290791220573337690927,259947093583189105867465523,251482546468226288100483893,309521760131525973862294328,170161387157173923427060304904255841084,309522645665350890280362813,270822407454413240618853182,270826834672990930912224063,2515764992124387290593788568384,15416473547005324375427447540622149,6958322560395978844039867062324898015043789640,24340010752750362510993420037792586,1393966071680818090246857992121719530070870,20203617475326897377929993556730714,1911609144309572045044108010331,165507384894864844945265952432606913376,170156843342766326798524834862492164964,1257898212318335824243342091109,85080896363065285325252525538802049894,29856974723800339592255804840256359,1355839822481570917784476343182897108099948,2535534550296548722723575604077,3783299521305122776650426033007,24339961177118580614634365438305136,5709682303027043301730011855023843929941484403,696982702600533162112558927979952511001461,309522645683363088960824183,696982703006230871793214283726070234620793,170161874024088945641483228468768187263,742390227919946985122317928148284257743565200433226642,1604558904890104160177227309971,37634672962157171811221,162183016791570212783332261956053377942,217629671805551169741136791,20447154954256502023191889649476505,2297888753102746234881818403739,3783299521305050712456903369629,270822407454404444525831070,25475964284228668315058909844972447,200059199197423565285722829818145579941,2139403409131369572242070610854,301058836564314606005330855,25070088303933818263084100803044264,75109576449606548619117630926098932652,37488324078818039473069,421300394004129966766758171191834051841626248580763339740249203630,10385831787681637027841510403777455,3723878398533872699523302990768,249915472592070192912036559384625849267,4732914993659084341961743387427037824045148322909612680121,304676758108448551817061308,1328614575402259205255085142789941920670653,24339961226686310160317237124539326,24340010744287881575528233358894016,29856974723799011120373950611497921,167502525319324692124102191981284434884,297423793991242609478181829,3723878398533818643129607955402,309522645683385077314593740,31731822944967077962702,1393966067137508820218091434420103614964688,766340952447552261608036286436217376367837971255010303]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 7988412153272722175654235035639985963924597852915216325748642098570645767072322965548202475650491320883930677722639794001548400172396433297273269543896532259739693211898363488345344368855916707296072889404670311849941164343128441477450492036069397138704808959864049572124466622058710823000268893622158781187487879470309401516491070801417863949603216809217421486634917460819900874176463492152437325496352515964447163504508109391770410587624424921723466350972311736536971698015780977336128553084957518905326826944974201854938520455233815047116652280757530381592373425492709687963150259819344762793803832040569847781111343940824230290495821554959677417696610729382203161654052066316000698621925854073588806749630316523081838537231633927300470067197984267867903269198224150353592865412764581103329260071961614575236707554267771217527677829112475139276137150026889554846057589978366454120303088960885975084792359657049783315046732910522918176462073714794739222157182915591341460736545930932639440177808269810868315152016932752162347754849646497876606842725562322115119663689147591826978253177674003265629259105950270220177479824976768737199847608156509108376147760525382931391954011325841986333427071235541803204648863128562031690301999503489200135185893491135200882262908250710972376195020329837571013456800176079538451053449703773537366342549582890137637159667186016788939247096932690913239745366853559771840381765438678768190987331840327434454680051295227998257143350186176070222414378454596576978735791229645483548078892276738571210969953426052027325443294789488784802935437089267533044314207241102278907574509398136533436065919148965657414574937276983368046664845291153200863191925613073422920678802061050876842872479580483487124436231829290921355582382363042840296088499710266771963004630525147531135361027565776644857370806517926941216916377449266979220369082589898026552707694928959456871966069155209148101912062985249870262192527347934605914219637223669857794974051034447329003114771198328350436914988643531889655986324415709389034240103250932201827918255352140156872395076433724996434111705090717482830640571352827354515971588340536767168255234157095507640485785333356954243200404912313284651838114484769386355710005277438137770529655931684287461982587145492360914410072531507323558747771163180975490495301881166131418496441675807640333933244086719516897390076823125210955547446082608535510704300678998447526472413879965594453784335162060189952913691576114967773985764424580856368620131905564263306351835010739254773738761625114301647761882485958726723454360709750561098702844943382837113803084416677477775577931600958141615807464949794581758177430191832072867306414040040376517641777020801966647424359698032348377802979775143901258168250387220243930400633716523521578753820590906559842743885883607924008662664352725360062229385653603352758243411541416441142412221859640454853287517685541844578122731287672009473028832711302932253690096024840284410827774282693413248860920043704983753876947933488130366234779943003327686351261643761063365123211022940746809045531515229517420946428254659892762615240019294015954179250716569816260423439114337614011382566012879689104601018416205993208646391039646999575336780259529248946008251724481208)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [766340949771435613865779838589938240615408814150001824,10385831803403870842890248682513574,1355848463680686174829059066782511478482091,3525789855851890149130914538669,29856974723799454148540266781779119,85080734143412216007620714575462933680,2069065681615862216261681366424210197324977,309522645737386494085801138,2535534550886862549678203380915,279289906697023172663289019,30830530399284500837738257286866111,309521760167556972321350849,37783417923224175551689,259947536305046874896704714,10304702155317857622291826936685771,696978715322273208254870365990496103867598,279290349400862145136534736,1393962079453471945447359905401793095279829,766340952447552261608279695165755379734473337054569696,696981373615926283982157780998709385897185,19960000754931576289883107172820201,85080734143383199721572292067951682794,85080896155065975120181635654026568941,379621450331966111025308913,34156647478486546852604745595626738,170161711725198035170717425726449919342,421299990822787448727401802216138783579568235295505012277489051014,696978714916436815447713860248783419123079,1257893376615039338133457249673,766340220626297826627350682513906737188650032900744586,276871021986040802896422285,696981374102832873534429055931778861933966,93544713900517412335747170883157421209566107805071,2535609513289851920640214312337,766340220938508259406779406495406793005727093984470418,766340219020616948414320607978780088807576891927963028,3109852876785516261938224768406,372367009952535209028396440,286549217377104904187684249,290177175950145438522713498,218839925862963826614216091,290168320431994189867558300,275659882268902548737271197,218839925989115193715467678,276868365204466027000112543,233348806585796841106711968,233348806928094602042680737,286550103253166006473729442,766340219555862057097880771720192260101528680613684643,247852817097925642077218212,766340220893906769009718160212335356460430370972509605,276868365330617394101364134,170156843342767535871918595596195079592,475130869257704381985465774,470295165979245865286641071,494473682371538448780764592,479966572536162898684290481,33647816052534278268339,2099763938070932333387689928116,1372183344898026801542500790998463872378293,2268127411224184533964024587703,116985045916353089963943431456661841336,35422018535405177447865,170156843342767539266461802919688545722,20527660603183640312168582646474171,19148862829523371567885277998228924,18580598803670650117303511710311869,2495990595001978371716375029182,1355848463355920025909220346241205811979713,2466273990020272877568820815298,3109777922941762106782305297859,295009336624980509334480326,12657233855728945638843095019824583,103688059607461686534560660108513256904,493264757777030476095956425,473921944663196409300657610,479966573761269555174188491,470295167204352521776539084,489637980318186588571837901,3825483052423963085577607845774208959050262905305051309521,475130870554877429680055763,2270467642266004383736771203304027472143829,12657273474646496345280767196276182,103689601367738284494538955503528748504,6958513137132025882767822031461803688720475610,12657273489155673152846862868162011,9318638576004960258439428119245978720010318484899048334813,103689926074487843112422419716908033503,103686761533237382454258393765501871584,103688059746094045972994596294829057505,103689601397445212166333037499316839907,103687086091419629838320589221134476772,103688952370260766705426626351935137253,9219960152857744753955481972351461944221421494979164153319,2221615857236576817916479800759024775734760,152215023827184312238058231641702213097,59462985317065708927606668995852198864600466098817388128380397,24015492190628864552934718363149806,309522350283243140362937839,297424236713100378507421168,103688059845187285230020964823627212273,162184314865784846490311425783475119605,309522350157142350796563958,2535607095586705468466754135544,3921982653561765003026821424634,3109834742898240070094595466748,615299647443525316368972304706995013953023]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2469961609178325639707421199454291837730583446132392587541821459821147347160987447531318301151543743713397161504647678055893718651272017157725629887252753831584165268519356880506718336390697653954801233193485892077869470354572860312590335379019097257442110719350025424990698264184918627367618257608563796629981176245043093460359205619836495209821686464659379433485609660716888969431473979217374582701216106002074942959678611435414449249055570611424348284636886281086948909155587564413480167801178942961366064075282547242585903923610941809110088685545497315229921460744918263572767335570844212316045251240795865760766730449991094997289264466926281751442389244516747736876354208749877927667148738871975016348196113876883575270966993107424622267100927111131517855707007591592987178696614697018815214371520131800541895309350075784814836122935899884398222955776933681434961369088098721720077445592018865030036445771529679569986790980517662953794235557104346160954621773050225292750730396925446964452247987406133727748183511742376271239936129584330894879726448683733181534865596439515684463102708431356051572403528676245065747806306507797034471692008217939167706248533258096058691971769997286630307881449490341462051018303773988030267097377903688637044003236244488930837305086170925479447476477997299418797787857321894546471598050677391123525663129902826032501999169930539348323191385842837141055715326083463515924179140431015039105319976076431034670553605257996645031214701177020319679214557809601422407329166172990993417908280455390311477076879585215533658707047566421473756930691543950980759497078758652693073236936308731471177050113956243035959534595858502043047937695681990678822499969307835618392242480408679872054307243853288300766473533958226124601085191598943325348022376820125035399493499023329754209915549788483319938251230568918890655489416961443591788501039580163438834497475360907850332232095620469332344148516318290969669174837971221122340170239820592610751089524953222683260127159435197736148309600297116534501555906137916921884859158884187517449518423774617306734314603369565857724630826674336071373524503495408590818290799611195023019782102283162251997716859484524328184899920873276916378428966393052307631308277955421235076134798039290878244325133432735808869175623437045611644146362807137177085375971020831994344084091193317069139422810924631078162924856016156624577363856906777523406291586737845785228889779047999283426183955031660879011752983859340610409130241015471512095340731204847049298304857818144027243880611575761829156994562164089378349020263332784717636440713424111716972982562500428774533559104297145336883963341948319150524084061941699714201396168149907643022695990477869031403174327136806943893623121792285641824107605516695948255540166232524512483221908464874156210180251811832244988285487040042755106742654352324195398534175284472760771707557336359743777465134455960642774729673342273379349550441606530775886267106268343041678310991967417978154329778035670284514163074764842071344738667679613804133991880557709690282816534514089094544627344981379651523544869160915297003259065201745288047171946548922482220783231883110636120394613784073499936098764624079319162641700036576125252866235229188867423701041542587643796937369416050882435841594353245702273716175506354)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [245252951073917751644234977377365829129,309513494891214673652786698,85080896432399606900838214405924562447,170159439540719244102201392509257393680,301057655846588688633406994,276877220668611490638079507,299836627125164340811802132,24340129601038763005572956227249685,85080409486185091712195228154347529751,103688384165634261921698070579078374937,1677063048835365833618763097342465165633050,37783454024602115384859,19797889998264751588655474400470556,19797493857452180176906481600177693,4090259078890051788814550672927,309513494981304259997115938,36749391376205698672166,2466261898843615248641539581479,34093060229597429737000,170161873984474864384369054278486992427,454573966659204268369421868,301058836402119036642305582,280504588657459513487664687,309522350535453520957974064,3763488853160849721467804198449,165507709661013764783986484937344558642,3763492480381408760679576806963,9168649468946554613820105131861556,34156647478486546852598143961933365,24421288964529243737228144368985654,10385851606819492837555239128573495,165507384894864844945265943631678055992,301058836456188620181382713,20771643775587269732796906967148091,153552027870888401300792900,1065620309362725745296337034647392652917051863178520136,20771713132870466843808243901146704,3763488853161065929439658780241,309521759789248006552528467,20771713137714434443760165620426332,57003604374256268302087130079401515562492333270642,309521759915375184396985972,463037331867347935726839414,1137456038509929204938719513348626759124002508783101563,103688952360337895312879471187275687549,33832178438796863478068328027956862,3783299521305122719464814519936,1393962079453501658429843814572804193265281,3451289524820274779974875028471368664763055104219614816226429780240008,170161387176930189171688992230809020043,18499657307960841639601579058701966,33945864616753132086929,2931578636551375060898769282706,276870726549887653323351700,36454369571815103014552,24339961197672090489566136931362459,3050435381382128947448821458589,34536232493501968688798,588077058089850242918679794960739932808864,218839925862992413916538532,766340221563206829940380081576651560233431441876068008,170161711675732423608714572433015580333,305893211515041622128469678,4639055955431405623320405216422988190795310767,2971186667128732985179490133681,20771693319790522598564058553525940,9817805417297810922429209673672375,282921554762881437937837752,20771653705709708188244234717767354,766340220135681432259676973400120935190386079769175740,3109815400085126236027799709374,766340219912673980274370741984763752463902464709371583,6277859092852690210638767519507144954638853347329495148224,3644650234838872595242509936322,301056475002731200464692932,1125483417096914451555296939862928928992283107506661062,1272149491666300455630629935343632341795548090330326731,253228319048638126180440218127293556433,6277679483068732554071579229182588207459749296500242261724,103688059845187285229966930424191526624,301056917940763950630971196,20771653687573163986415231595063102,696981374021624009375750171038802935031671,6277679483068732554071579229182589416385568911129416968070,301056475002605855333820295,138849614059579556612403994325138832383089673381773,304682365918796511355742095,270832296386490006026200976,9168649468946111891971136759834513,1372170045477937698844394238300967520216979,299836627125164340811802516,20771653708128592628968838688286615,224883225083919885407233944,20771653687573016412462641918650267,20771653687574787299893718035605406,20771653687570064753207488862365601,138255371216119573178898599312372934566,20771653709336484908436209896662951,20771653708127116889442941924157354,33507709397909322960942432741173163,85080734143383199721572292067683248044,297423793991242603572078509,2292378634925722241920108982875264681912239,301056475146855184633571248,1225160759435416004270991934942239169324979,142243623358560248810873868193979312052,278086146560290297763211189,257525109368818199826409399,27009258244327043114939,3723878398533314187198811383740,276876482798848541182437309,153830005858558188855064876235695138829501859538891,1125538955407991090538326908843219766863535764618749901,309522350517445710927603662,152877447324839575794104309282253973455,17282524589036943210170887628007380,34388838684908397438941,257532340600588077533898718,265995560126506518563170271,256315298033360053704992737,2268133457181772439619415975909,10170152610498558192073059862872518407675488233,20203191571962488152936557537273837,10304702135972683361238519361873903,1682523516468484737378980206351677630588913,10142353740759858429859604718561268,11419337381468213458544523347006370383987091447,736405378759781879891054118000988559320369501997574140,257527913382010391804913661,2109704938332592719011907381246,2535602259293131190784249079807]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 8685667484921411023590354527059121097377109210387501770611414086779619563609296485181999017771683159783105493700815550155935512579709779483267283063260140150863989551147873620575879846457707319251875145333405620956869797084110029246730401219753026605518991389475236924905833944538232968066768464808998199420747195378514594832201207498903154670175263578062800796578549710981792442592236140550030131871469281121217448646769541811761007207010971599091745570371815008529153681995371522005397989385847762304748192459393882818045209284904557388950955175708453710417791449087638889061476046512966617035960133425573142576574281742872187135098678535013588652081929208281926407907366545817776094765283254977164086302421467237674035461401423149852552612593384066233969480031248008177957739551661374377565066309665136042474664235627696544128830544266465618421882569843106837104346624691466400825671267955117223070063158532650392360360897008540544603664218542186784463236024970727620657846323411101710895385700004393162856380067483790262669148989884587427410193445288713452455297973023650983067850888629296315131522515845004074548714354342109462562728625771226932050437071920951126414625562548731368987790885759229034584174630654242222681933530225842979924741722658098503222566000249640395522849743407855339964291089416942022159662147410094201249194314919202629539522499127923379104299107038020051962356798025209657591290816306594100411721829816749027507914977563240276899748005587514241632731639712006083170792359488076227685468129881975659639090038478514915988989338989124413131338268411919310231435338276529321071662797350486442690682398735771499387397978114019370088337784496175087509620304067451904954268597047213859831872002888897360619499143864955707913545692864316713644099041435709281839169206159610789741163413580344307413042445450396307398593835823420280422066872548973147195196181525563253057018140778374405002542761947505864256579728858332768738621716732505532471004845172030501824400447200554577855005564651168666647060391006181024606767856248583335587588743849913359749601837244088638891776728169110050594540082109443050552017575091029618928029268505011247105423172531820686448263505807326622994780942701172959605840477921297055228352319514854157666095287676002349721604343440432325980645589120350674182920476998206870231249944778536193215376204962879449297316792036182998558529132615144598116723912002424043890617123052866694318188270583828525040314211765320760109480368394396811500957695572397778960081708553942752027636168752036642567395326869881593062084067889433381872754538053695663445961076063148598727219948827512958474235553750331526062602002788177539185449997050444125750864604039714360543183333447629558482613233646680478875481480666719956397780302009370624993289747648727676925773691348981805253217386690279865423189721383681664036992306424650932425710334503575218122868133843127097405897059836251305644431263054405075005508445715870341811585336545051186611731519279385952242225961661094696977488245940282614317110293764855595864103039024419793548838927352401073287209051073834079699747937252391113197067112400628503473542145131798795693754217639256190697674073464970820410635212019479552778607555767451322116116739379446243846713072337760511570762917324729048896853719253106462073333466858037616259522934158724188241358250368739597027133234103455543968464394044227209747857876097598048601114518112277256406199318951324287472)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [10304702155311216668300309454006274,2129478124905634447748468975619,421287938664849875623562240402281360990051516929552570388109469801,51426750325299057082954375049106611448977208695847184971475071,696981373615975814883241521659121436207232,421299791328662887477104684476034838039309781342388656867340331201,487120775717402287534953832414021213098807021970986965676159969476,153836785437549695249020813357709034418338196760781,1188395224249085623597911757160149582440237236048767187,2268139502401166323123995158740,849427874402204425284074297725048735967468,286549955661304589926705394,214005550966275606895306995,766340221563206821964687578399088985246763685509998837,164844069446611613178221938290722384118,20771693327044077426245811752020221,127330048883902479969895799399221396768511595332297129314086986021483918287905862156331281,304682366459228466641185046,93547479220145948958225062234476265888649610930509,24340129601038615233457583826250063,137388112438588189887121208479361351426794163415378,36750094003724708784467,132938216032259360084288571514117040471,170161387176995477659796679057640827232,24340010744287881575528233089509729,20771693319791555616232186288417122,29856974740725743968921741038102883,18422125197013582177206058525826018613738776944,3109858921414632362676747086193,1176419673409920244403935705712930753091718576467421555,5492931003318221870080055102614961231301859130489797749195,93547211611203566590747379523220814671797898062292,20771653705709264727734553343306199,18580935525779334989997342729710040,218839483141150066235812313,2535602256783455110694836251099,163511271291118902776938442394581215708,6958447799591748467369435600378226635722074589,618741051983549604040313538377122148250522888783165164659319024101,19797899952563491854161858983242216,766318296273038641854440794125579026480783740982143466,6277859094679567257302396167261750995534207121899410827755,20203548139802003062242371271797228,279811661831567946107078723662437820909,5709682301697815305945095982120036869661141490,165507466044309090516716233462981208563,2047259027674530883566308790662310908537337,30993978218240397690968363106183674,25476548727341071135821434448652796,36602375751213969353214,162181069680248262222935518828938799615]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 145458242716727628069627829295667203891354047062831838590943696222336840921071169449116747226488257120902500299399596137299434608158330300566280340592692576775001356510540603978883685377058285640068381449168996172879861812788307410065509330779696364386916865071958296497073777549638080964837302338026588539185899504576088056086948971102951663137311681151019699394067076142782466822967498927603836854759246235815569404601081945652261334321411550718939369439311982842868451955000250579473269331566882402541315213481318345474210498239897126606548535359846958336433359574354784132813797832956927980748940129157762252623576269967734445222730564846150196552583103333547653055786235264851314663152968333322382340945149099818102196371547415888167124206301482801543787399808475942148018903019612731985137233338212742969931302040689602112979088747672326681769989309142107247300968577227802579185484981180718048859474402313058964285736485833076944311537471566140156264364349928366877170939963694815426806810139228483328206758174307062837416655505714202289478960163751465529827395577319774720263158969147104449787904774495110190756573221359639268175477497341294351756408535278757753765003125778197527488095906310398277787452997885049153224042182600402984207622689094291471860857065073421013735822362191926236776223142517913942282075193717406560885878865043681467490957459023220238348530885179703930567204878565148015607734952830520263028460492381754871709703210283165552337090709393265054045685061903824324761705741233506542451579556803386585644553897493453989594627948591619187754453903524998740218077642805671857772289390044487300219313527052420317726635034928927835629974295345206702927534340031494539481388377813848950544249461028244803878889763374701077958098103548931163718737440305056011490123854776462900260258949286954614570909601623577677840616527736487875283097607875979588787475946638908336211643330021949756306857858304307908970589008984594845260433512993889928618226210262194367062906500143152223431627207887972383467275876623415456459203261210255252879266631726978048190844698043715975327157662207657198140986309335800099514394900460426677121985497985034540793302635900801454416705603692867077119321686732417231897066239392473732703350849219641314490297042215567534063460202843991463092101733923912436317913330251716435293422709704731941068430546147164557122900501255145778212160354527875780691417750765273309541243146534702578862417854716177256527998453705816150690262564230165430939664639610448134027830857109555825959963494144946177064781579000729114745225681024100191933214290556959790081152231421219876321056275313197608515671037903015080132071690372778329256465416356796914747175477188493946768241877503038341753219815451437971476072089191828575772320593072928091066224840206294485436736882048845300361776515001736476856618537014972966791461437358982754841455024345075469213658103977077540854520420004427315409350098072147152049764508208040728486962249482421414763346470680613462294689865059960851107354766261093516703710883285278370914951911410)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2292245713748904859122611471099923755051523,7699724574125995256347670989676202072514725799145977555462,16227809574250410112454148848757255,33649671702726923135496,165508845783007851997804435097556757001,5338716186466528596058803296767125383470577078813308761062650981984780,2535607092487310100333387983373,11419032458559254435516012070697927392940141518,898054769051056743229172295232649317137962992457886675,93544713900517412335806602885376036578111727217620,6277769279556296430734819986166091553388824023748668435414,6277751320624176908599761099286867135703078491649580346327,28272963881132700361132476497594962446176092969602845646140600343902170073,51427118139195372547253639324116351911095634189326321808452570,51427240792717265232408572939379229414083437516190120458202075,11419032458559254435516011627201292155375987676,766329624471916239843731736845733874180374747102981085,76737569457486552645609311655028180901372676177515900084038623,6277814176886595236072467771390479461428078796150223547364,170161386652041194515330436616640408550,93544713900517412335747167251067300090042418867176,6277859085909130158400353873078999435875575935460294142953,20527660601974714366446566835629034,2228535091959916952034807557099,766318296273038641855171079765544414710713511454845932,766329259007336593431104103450875305981339836844223469,33797732176027418012654,2535602258997640941664203484143,2535602256783292981108250913776,31436639010990706174961,372367600248345565317442546,1393946128717572046479997535016438473829363,16227809574250409770173980098833396,2971207226689284083916404304885,51428123456270911410382712834244340979768860912667100862884854,1198462575353682624078058564599,1238070616851765265771812498424,2971192717808579287289579318265,2971207226689284079517284019194,2270467642266024266940169181017627907992571,10385792173606578578142231270140924,30911660040112826115123107255888893,51426750325299057082954375049106611448980898044661926881799166,85080734143377150074437397927974022143]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 862497737435186363069051384834820978002632756237182511733737173688209458214951542870207769620047814992323357435009908958761682184090574376305506847885496656857220459411990471145317981032628009364581620157184845609920812801934339462267070965789312099525991043967634553453090462246063939052283858758432944703623558137489638505506126576094093166252172916702388207774939655911556205121498115467007330426490927990837239433700545374973809055448046698564185683130265350056691327261130390204391941987220029456417749339388717753997714732487641400586986628449559404749527471445093798609897135785712786981123307736967444414353195626144960265912290731010854026502685281603525410344382184437665213847572540378706600633142473575604689646045218511039204527226640396292738384626143573810654065530424393354173366858732576584106685872973800194821796400915261565490608943339861222162853801478546118821271932906593735303331440681960850022744656243088023115069439093629578571788131968660184601048984782851310105907643798834592445285302364307775370169849327592948060217570433882935786400897736395530409199246440196952781683236581250471487032669103270166640034732305176748534160630757806545341823121980051680042067966135785687314608369380295171988463415376690389492913354629268664373650500265580460252406529561575635287024292836174340503914556626193316833719523246184755810408232662792715433385739480172866202380669188746734289258256134703006009985831072449224708484211423341133161267948828975649734578922004068950847182367499438053327562911424333175353406289625394657898887786000304742189989929564943115313282134194071794808681345571417162005662803112097872478126072530097254349621695303861303137968167819561873954595369283843582111132987384740517351123645884275229348130749551828966621259741079508564552620245860206785522325595812027915052221979778425209445573339785994519848254763683124201422966999717828729665388154034855509334569056052028722344278474911986592673695818813702942606419036688160013636446401588833774374885608005634142231420672072213440538434356995315064063291121487878412764206292142343050009871513043528229871180422080170830516708137601385971761205211515055608542249148367574377772436955825263976666419183889256485239534693887410357780537702569158961555131668682757701282815841362849427072921857843545299943369931237133776116756265041104039015793654535340573995322514628888811190193961143571210068059848911332203920443531114955309763165114558420812465477569347308590961890948959237096507029319096087943639962897517769777072327119079748532608417850055663099209259858534246938749450468187195392088868285527253527639096622141316385278735737785347497048007839348355703652640576829325176676821212663086855703646301948969293766038493898779115529930103412341860878358623875503249019091717918450424523325131945097139260384357561284133102905927301037672804874284122155691158237513017655117244626120232905869075274176566109329327858421612478970907663021888148505703257836)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [696982702843971594964000974377687752780801,37045295826739959573506,36454063267658760858628,37340731962295464111110,36750364094342720531463,288967954928424083853814793,233350873107546067600026634,288967953919617767322823692,272041222350215417177189389,20771663611646397740424266959957008,20771663611648758923665701782563857,6277772283674250047232629816964233397341699365240910523411,2268180606174235228270086073364,83086567542036202758975018541637970965,274511057093931018575781399849956977687,19064335817168553210671212804223576320869487533097088590231787473039260366212896271387,766318296273038641854440794112273463028809594420735004,766318296273038641854440794112277595099468907731069981,766318296273038641854440794129205803273127869004262431,766318296273038641854440794129205803885696583163849760,470665730144190227113404140586450377292636422616985023368915266593,766318296273038641854440794112270215933436474555935778,766318296273038641854440794112271101521267198542720035,766318296273038641854440794112278480218907680432499748,9367379064068585740928071470736818936081619105816224082985,82964454214353441707407864596097887126014229485641037370731563,9367379064068585740928071957633526728408198287769421622316,628634167647026007160281182111957243042433120589948605108344204333,421287938664849875623562240403611238141808968478583761478479653934,76737569292849854389682761488276020734054392355764487198747695,54642171184288738100980782718584896271065740668163785480350768,28272154980699751883638553586825853183051375729475850110075071793510001713,63078595916648437047576083703376138602936438247619732582280243,421287938664849875623562240404276339036394711926116592318705183797,421287938664849875623562240394305019043698133625314915014568455223,628634167647026007160281182111957243042444001364866850554850978872,421299990822787448727401736873946370210333875026808449246390266937,3451190793542450181108221873386385921313621300455599855978927732075579,231608916935483533830366441975961869384655325096805490655906223646273692380220,516739857749183996293743277698056191402442468716267669291243809853,12549966894450029176332165399809742489049921762820250295912252580988763280218909073224944904449092,91354825628434349714041193250821929433286346419277,86780932069468543611820024565408286990142917371010209412852820,286549217611292084810951766,170159439540713198292511716260170312791,28272950307354357422234278899729914045747781221201157586437003786637421711,20771673518789209837744634742058131,401549116105533707011695188028168455749228925417526817738992790679,20771623972177255674490488489913496,84415795537821118631878829999964826793,170161468148154593514837845079403408556,19797810808792586188746436801080496,170161711725247602162861711199874985140,132938459421174600657310332362874039477,20771693310118525079233524937927863,17444754150469510103703803302653114,20771663593507787809505982051921083,2535607095438789163129284373699,128285755777829386706847509997289352389,1393962748367756667677292315013576821451978,80427462463830570632266327995187866829,20771653668227251639373414819310802,20203716508110269891627858055277781,89892877894520406763421149877483038501810318748888,51426750325299057082954375049268989592236532024116532900408561,2416735833905784957887670824179,45941474870094217804720479847131623765722254757722545116210749034499681541,2416735833020287056196898958600,1393962082374544987218213959401306829237687,93544713900517412335747167251952743805580477345208,20771653687570064753207481614609880,20771455573640973360256218636889561,170159439540719243954627457533778734554,28272963881133705138780827123083004882692955369136929803684028598784503262,3451190793542450181108221873310146716087134460843202852312937787174367,127329927467111191088108825263642528322253092432103432394707463080553392482890385938329070,15543196623104235293047352830013761948699957739427987564332664580224736217980384194047]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 15139826545320105202854497954966003362841831599706915047627029871907796321585399891120251716226699750064867979578228735871703136434891652195737600691060463433849820944976600178212858298360701356990836009768267200744223790415704344067266976493984658597543853535214732356026509994804508494588289198767560564324518719144122487393172369215105176765866376204629035386712571559905276526505273192630075900754716088739864820660310809341169746992414670414202540223197015726786128564580852812753912509565082985000864322469428883630140920915165376751024054890803083926027592086420888111570910755186755612925522267853733650243269339762849563908773767222554270923925564182232942407473790779935025760859313208270346666899704406541816719565768445915930541616120230677555545528175696155058870076779902258765441730377312065787008413794984871997120612729945975860437583542990324337609515045554285751330752731157931925166200180108108339729588353135332105202623662804134657323410757109769478338727270042249890353914267358743462180809245447564284677763331436089380140482630092187426839005557425931847394958471579998409256389972751649939522483607180399175258204066235340681604242080370365392476293469511083957042983342584665930013260311094480899334906658408614684717525455800644860035350405157050504311267874846486526116855606012708814562897883382855613172205949680688601891711210785658417922964573723180097231548842064631446690182766713725451808566398359119720838114240049454282968674431381874983986810709619599559113848518892488537989049243307499174985291438071551006978470337295094614019236991021266034131002542817247742747976139863478299026803592281734878112693127527738545861861261053965189835175066220885309273350538106670712648553081809548017762709502404966432191439252771744256351839417725460328005902334486370898160707865240975658885874904825136007862974999008932669919163239755721577586499329158381199714512897807452214398726719723739719889621472354089042635938754125285409581677731683325743776382205632618969126852431342031523615608743610747092126691456729301173783207658917866228704601317560523134037081408002935572124900334006891875056503179681853084980828223955415249117555284268925386445602390877308745693926178812523802025215188434953146043007567560910905892716387806381776429224848477711088565573169968555645244568153291144105893485178073121047727220375884519236109291358623819595292151329263975198752983951379512422460652799729759670362531879404879986562302018232647082220079101102902658678626368657893868132386487337466097450016171061075081934664396059886706443455643228619436976499028616971730465427246695393799308472554703746695550197054115128298964117099882800471930713820416934193426323692424775089317458045683848084022149283318293982091147591349744795241366887880962709621400646000634488150758601320760790277050727438243227530478425828193850864872275001334187660431057126883773834201899176947996016744405905711920063333012840479074578749015532143436597147384320469288367627904575505212509657226005642964885230448391240416154043003522083578417226935960189425131725461306035686792990709499953696822477343726521652108915744581924606679137747119355035477978664998754932926023336388081982688892474)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [146891783118158714312227785876908355330,11419032458559254435516011627435637668626444169,6277679483068732554071578985447032823545279664128435040140,2009112175197563940494472963299579006168974,421287938664849875623562240394303720969483499623115753223474687935,421287938664849875623562240394305019053605280864630753690961981376,421287938664849875623562240403610588946190918440780369791040761793,51426750325299057082954375049350119220971762290759919479959517,128285755787735324872769781454831759326,766329988509155632093893182184956977982727659340050406,93544713900517412335747167252395609912678001029095,6277775265867002938113172948459167562600388447676362797052,3451190793542450181112972556757784341879769355398341744122486816911359]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 18058171608700415515256149038171789742394039413202467551594781416808181680831382006048917895457918301780763695578957417790979054675321212391558458485875747349852639271493530252437356297039653334289809589521383483365821903155038925114762765444356213672802354702538662904925564612990412164941844719105234905622932251307595944203075956742564389086440730546830004036077465946028883288953294462241929346111782891902485360641659298819078988573606392599363044687145053640207832251830746735185158123029503819148149366488526249856514315578783304839265539551041502004586434087504665462990066590255734896371226373829833046397486434433809417903459796363102183078263292276988443837998608397740584889443070448113830627083204910273509596009972806079746051961842943741144728607421554916083658325548106339974335973883139263728599836736949498391757068852223845953554663057844262351258343873543664392545497835569436888406796775849319519452732770228837651834997976539063897050278624443848697709959396035281715047589069230397371415562825638622827044376989097493268298238646198314177850221708262589721725300505390137468754963130488092982387456535349358037868019432937932363386212168553117872652688256504538248382605305629621049498898528306992380034659119166872815260527028977777038507497937271139350250155343978084917845404237701230652913221624919412522593040528209556446073652939309456162055577738628885790226907881430058990329098324816267140300982301940944923342105976036016526496204828002176913034066862030512611651079361020836606167533036031766493757221511626097911669885551848080870458981492754656928931675863895363532560448021153028206560036606925209183679613471238043180789294052409303479254181518352570045591993274418819269976027718525251284716957584002169705936383043682863304010801438784602616545460236673270725807066444283333089417576528813168007471244483554061465770821476549986008388418535718914249130941988944297042008114486384930822059119000651391639577482139947973349106709668186502044618020171666503457210682067799258545343001968085561121030867037127830259858536921637861120045112247086427072509856058444440600978096423999747388061619298164394752556755478940576180357815611140233589792930176564724061616814261236810913104741965866526784508838281094494155708955471251675676132087841792235591559481942374716524624771596589752790465200613292612565349353761980835110667652595901790203116274803794064555140191394068926527717059465806057206303411919202216674551413882159956866888903214538382404730217632329181469133534701028206109805341061325887656258590692718658547502991994908183406845834506459301855794365566991988432471685401106018032899654313220682494598191295195909991196208805001307783363109318137288194593441546205884985110605578389084775373791301237902783924387742038082090490793558512)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1393924860663971488710450638086095233757513]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 330 s16 12288 (Replay.Compact.unpack 330 12288 1192430742027257958083301489961414792333668851833457179054866550122598860059595178036017271133511435828451694693868992599927112869970849603827004479390273409477958669875265330786729481812467794206919912849034881449504692361572297189460975581797596281960565989062390868383949777833904010255407521119950751511691571981372184527019780283746012169774873183783477604974994540707031615787682541688740344684293504007892187821356731797402640057401144996580537712390358076729476715920859280914422568284787865355438810115015434516309900115261613857130850339902540463147212264649713486939671306887879143061838553951570301557946491810097308226146299086453349837355257669848465332642983251793327674552328596651666489339457426326708037052491745105570578106372834644855805730308389562775594299156464335270801787902874238829941866028287734159923506234243969906806158327355543954151538925947152448633764796826969221340292641526235035462418544213448782849184175471676215003965498366851863722544085795973610774577080939156187315478609531816495349928585626399397007955533917949388353858052105204214453184886537248200471664604596915478635054047904502880690580111039073251154575171556610016403393310805055790872367699753883766138995386311416938913560499556327692863898473427215714943047608028207153517115925668914333469371091013027706589739613752436310590156505135204348295679773521869940671347236341273889846253676792360274809567794072576461011960019152927268000161454994815571136484808972558307725396369799587962289632695417864941091955323648406735993948971179996249048570504741148829659460756572033491363310684793890033836004405657863857415836078627002892132135775689286457080879522840005810743544955283288121880469097040948903997862462515795957341902774769795740529790500220444223294301660526821247677)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195436627847391101043935527440214085962830957719112756597096448 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))) 12617
  rw [show get s17 12617 = 115792089237316195436627847391101043935527440214085962830957719112756597096448 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have choices : ∀ i : Nat, (115792089237316195436627847391101043935527440214085962830957719112756597096448 : Nat).testBit i → i=28 ∨ i=41 ∨ i=113 ∨ i=156 ∨ i=168 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195436627847391101043935527440214085962830957719112756597096448 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195436627847391101043935527440214085962830957719112756597096448 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195436627847391101043935527440214085962830957719112756597096448 : Nat).testBit i.val → i.val=28 ∨ i.val=41 ∨ i.val=113 ∨ i.val=156 ∨ i.val=168 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
