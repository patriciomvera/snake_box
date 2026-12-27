import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 2348965891) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 10939834499))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))))) (.fork (.fork (.fork (leaf 58638879653990817760051331) (.fork (leaf 20342374440963) (leaf 37935634227203))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 1105927))) (.fork (.fork (leaf 39033669476355) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (.fork (leaf 84122371432581) (leaf 110511187435657)) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932)))) (.fork (.fork (leaf 41232692764675) (.fork (leaf 41233498071043) (leaf 41234571812867))) (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827))))) (.fork (.fork (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 95118293082253))) (.fork (.fork (leaf 112711552868493) (leaf 95118293049477)) (.fork (leaf 112711552966797) (leaf 81605370651179753903570950)))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 7600842271574514024582)) (.fork (leaf 114908697059465) (leaf 114910844559497))) (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7674638256168252833928) (.fork (leaf 1204243) (leaf 12645793161219))) (.fork (.fork (leaf 14844816416771) (leaf 45631141994499)) (.fork (leaf 83023128322179) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 116008611373187) (leaf 116008879808643))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29138736029715) (leaf 46732801122323))))) (.fork (.fork (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 46732801155093))) (.fork (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)) (.fork (leaf 86321931657363) (leaf 117108257235091)))) (.fork (.fork (.fork (leaf 117108525670547) (leaf 86321931657349)) (.fork (leaf 117108525703317) (leaf 117108257235077))) (.fork (.fork (leaf 117108525670533) (leaf 100615582834835)) (.fork (leaf 118207768879251) (leaf 100615985504407))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 118208171548823) (.fork (leaf 118209782161559) (leaf 100615985488019))) (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401)))) (.fork (.fork (leaf 48930482233365) (.fork (leaf 84628054252200188107194376) (leaf 6789122479188201341064))) (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))))) (.fork (.fork (.fork (leaf 7969822190145161560200) (.fork (leaf 1269787) (leaf 32437673615379))) (.fork (.fork (leaf 50031738740763) (leaf 50031738707987)) (.fork (leaf 85232590831888008332066826) (leaf 87421711769747)))) (.fork (.fork (.fork (leaf 120407194837147) (leaf 120407194820755)) (.fork (leaf 8043618172539877081226) (leaf 1286173))) (.fork (.fork (leaf 18143888236565) (leaf 51129237069845)) (.fork (leaf 86322065875085) (leaf 103914386186381))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103914654638229) (.fork (leaf 103914654638221) (leaf 103914386137229))) (.fork (.fork (leaf 121508719730829) (leaf 8117288054694580748428)) (.fork (leaf 1302559) (leaf 52229017165851)))) (.fork (.fork (leaf 86441664369572614550798358) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918))) (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 1318945) (leaf 35736342749209))))) (.fork (.fork (.fork (leaf 35736342749201) (.fork (leaf 53330676293663) (leaf 35736342700049))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 88521357631641) (leaf 88521357631633)))) (.fork (.fork (.fork (leaf 123705863954589) (leaf 88521357598865)) (.fork (leaf 123705863954585) (leaf 123705863954577))) (.fork (.fork (leaf 88521223381137) (leaf 123705863938201)) (.fork (leaf 123705863938193) (leaf 123705863905425))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 23641983311875) (.fork (leaf 87650737709102135901454371) (leaf 91820295217283))) (.fork (.fork (leaf 94019452690563) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 55528894275619)))) (.fork (.fork (leaf 55528894275589) (.fork (leaf 88255274378863047984037892) (leaf 125905692565667))) (.fork (.fork (leaf 125905692565637) (leaf 8412526037914533249156)) (.fork (leaf 1368103) (leaf 88859811120682653817520134))))) (.fork (.fork (.fork (leaf 100617059360931) (.fork (leaf 127005875298467) (leaf 127005875364007))) (.fork (.fork (leaf 8486285992611741450374) (leaf 1400875)) (.fork (leaf 32438747488291) (leaf 58827831894059)))) (.fork (.fork (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)) (.fork (leaf 129204361732267) (leaf 129204227498147))) (.fork (.fork (leaf 8633913991695749628042) (leaf 103915728511141)) (.fork (leaf 103915460010125) (leaf 130304812884133))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130304812884109) (.fork (leaf 8707655931444491223180) (leaf 1433647))) (.fork (.fork (leaf 61026184060971) (leaf 91277957943850287122137102)) (.fork (leaf 131403519221927) (leaf 131403519221903)))) (.fork (.fork (leaf 105015105904807) (.fork (leaf 131403384971431) (leaf 131403384971407))) (.fork (.fork (leaf 131403384938639) (leaf 8781505959783715651750)) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726))))) (.fork (.fork (.fork (leaf 8781505959783715618958) (.fork (leaf 1450033) (leaf 35737416622097))) (.fork (.fork (leaf 62126769446959) (leaf 62125695688721)) (.fork (leaf 62126769446929) (leaf 91882494582086001678942224)))) (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 132503030849681) (leaf 132503030833297))) (.fork (.fork (leaf 1466419) (leaf 63225878454323)) (.fork (leaf 63225475784739) (leaf 63225475784723))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63225878437907) (.fork (leaf 133602945179827) (leaf 133602945163427))) (.fork (.fork (leaf 133602945163411) (leaf 1482805)) (.fork (leaf 31339638464533) (leaf 93089501971846011145191444)))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))) (.fork (.fork (leaf 1499191) (leaf 101717107957911)) (.fork (leaf 105015777091735) (leaf 7010591510958326464662))))) (.fork (.fork (.fork (leaf 9076653869361651925158) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))) (.fork (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)) (.fork (leaf 1515577) (leaf 35737953542169)))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 66524279119897)) (.fork (leaf 66524816023577) (leaf 136901614297241))) (.fork (.fork (leaf 9150449853405299277976) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94905178124558541550600218) (.fork (leaf 94905178115550791936065562) (leaf 1548349))) (.fork (.fork (leaf 35738222026805) (leaf 68723839311931)) (.fork (leaf 68723570860085) (leaf 68723839311925)))) (.fork (.fork (leaf 103915996946589) (.fork (leaf 139100905906333) (leaf 9298023808194401697964))) (.fork (.fork (leaf 1564735) (leaf 35738356244527)) (.fork (leaf 35738356244511) (leaf 69823350956091))))) (.fork (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 105015642808479) (leaf 140200551833775)))) (.fork (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 9371810785588751483038) (leaf 96716463925156082222497824))) (.fork (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)) (.fork (leaf 96718788228421268288176160) (leaf 96718788228420168508112928))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1613893) (.fork (leaf 55531042054213) (leaf 55531042086981))) (.fork (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 70))))) (.fork (.fork (.fork (leaf 198) (.fork (leaf 4899528711) (leaf 6912925767))) (.fork (.fork (leaf 5839052807) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)))) (.fork (.fork (.fork (leaf 15503794375) (leaf 15503909063)) (.fork (leaf 14430036103) (leaf 15503777927))) (.fork (.fork (leaf 69521130762156212991049862) (leaf 48933166964805)) (.fork (leaf 57729796874311) (leaf 57730333745223))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114912455614661) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107132035271) (leaf 114912455614601)))) (.fork (.fork (leaf 128107668906183) (.fork (leaf 128106595147913) (leaf 74))) (.fork (.fork (leaf 202) (leaf 7181393995)) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779))))) (.fork (.fork (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (leaf 59929625469003)))) (.fork (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 130306155323595) (leaf 121509793849541))) (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (leaf 130305886871693))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707854109071898083468) (.fork (leaf 44535523139655) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 1712209) (leaf 62127843418129)))) (.fork (.fork (leaf 101553310987325458780586000) (.fork (leaf 132505178579145) (leaf 132506252353741))) (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 8855446076609906966728))) (.fork (.fork (leaf 8265082710607389065360) (leaf 63227757764691)) (.fork (leaf 63227623530515) (leaf 133605092925651)))) (.fork (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (leaf 133605092909203))) (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 51133264076821) (leaf 102762974726248130400632900))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)))) (.fork (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))) (.fork (.fork (leaf 9003002018649834291348) (leaf 52232775721031)) (.fork (leaf 119311441748167) (leaf 119311441649815))))) (.fork (.fork (.fork (leaf 118211661586583) (.fork (leaf 122609976533143) (leaf 9076798002144061571222))) (.fork (.fork (leaf 1777753) (leaf 53332287348821)) (.fork (leaf 66526426882133) (leaf 66526963769431)))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 53332287332425)) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526963769417) (leaf 66526963769369))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136904298930377))))) (.fork (.fork (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352)) (.fork (leaf 9150593986187843141784) (leaf 1794139)))) (.fork (.fork (.fork (leaf 52233044189259) (leaf 51133398212635)) (.fork (leaf 52232909840411) (leaf 122610379350219))) (.fork (.fork (leaf 121510733439179) (leaf 122610245001371)) (.fork (leaf 120410684874907) (leaf 138003407790235))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 68725987057755))) (.fork (.fork (leaf 68725718605909) (leaf 68725987057749)) (.fork (leaf 68725987057741) (leaf 68725718556749)))) (.fork (.fork (leaf 105180088500219139439820828) (.fork (leaf 123709890978005) (leaf 123709890977949))) (.fork (.fork (leaf 121510733455517) (leaf 123709890928797)) (.fork (leaf 123709890863261) (leaf 121510330736797))))) (.fork (.fork (.fork (leaf 9298167940976811344076) (.fork (leaf 1826911) (leaf 69825498701911))) (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)))) (.fork (.fork (.fork (leaf 123710025195735) (leaf 140202833862875)) (.fork (leaf 123710025195679) (leaf 140202833862871))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699612375) (leaf 122610245099679))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140202699612319) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))) (.fork (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118)) (.fork (leaf 9371950412022486253726) (leaf 1843297)))) (.fork (.fork (.fork (leaf 53332690051161) (leaf 53332690051105)) (.fork (leaf 53332690018337) (leaf 53332689952801))) (.fork (.fork (leaf 53332555800609) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))))) (.fork (.fork (.fork (leaf 106390194929469984315408416) (.fork (leaf 123710025212113) (leaf 123710025179345))) (.fork (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392)) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)))) (.fork (.fork (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)) (.fork (leaf 63229100073059) (leaf 63228697403427))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133606435217571) (.fork (leaf 57731139264549) (leaf 59930430971973))) (.fork (.fork (leaf 59930430971941) (leaf 57731139018789)) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)))) (.fork (.fork (leaf 107598382910851810972958756) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 130307766132933) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))))) (.fork (.fork (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (.fork (leaf 1892455) (leaf 61029942616135)) (.fork (leaf 65428391780423) (leaf 131407277777095)))) (.fork (.fork (.fork (leaf 135805324288199) (leaf 128108608413863)) (.fork (leaf 131407143526599) (leaf 127008828350631))) (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (leaf 1908841))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66527500755045) (.fork (leaf 66528037642343) (leaf 66528037642341))) (.fork (.fork (leaf 62129454227529) (leaf 66527500738633)) (.fork (leaf 66528037642313) (leaf 108807456308923179341512744)))) (.fork (.fork (leaf 132506789404901) (.fork (leaf 136904835916005) (leaf 136905372803303))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136904835899593) (leaf 136905372803273))))) (.fork (.fork (.fork (leaf 8855486620552901755048) (.fork (leaf 9150634525732254580904) (leaf 9150666052579047833768))) (.fork (.fork (leaf 1925227) (leaf 61030211084363)) (.fork (leaf 59930564976683) (leaf 61030076604459)))) (.fork (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 138004616011979) (leaf 131407411765419))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712165) (leaf 68727060930667))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68726792478821) (.fork (leaf 68727060930661) (leaf 68727060930637))) (.fork (.fork (leaf 68726792429645) (leaf 110016382146554406048989228)) (.fork (leaf 132507057873125) (leaf 132507057873069)))) (.fork (.fork (leaf 130307900350637) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (.fork (leaf 132507057627309) (leaf 130307497500845)) (.fork (leaf 9298240007368016167116) (leaf 9298240007368015970476))))) (.fork (.fork (.fork (leaf 9298226494919463764140) (.fork (leaf 1957999) (leaf 62129856929839))) (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)))) (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (leaf 132507192058031))) (.fork (.fork (leaf 140203907735727) (leaf 140203773485287)) (.fork (leaf 140203773485231) (leaf 140203773452463))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9372026984762366017742) (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102))) (.fork (.fork (leaf 9372022478413690945710) (leaf 1974385)) (.fork (leaf 62129856946281) (leaf 62129856946225)))) (.fork (.fork (leaf 62129856913457) (.fork (leaf 62129856716849) (leaf 62129722695729))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279994892218925104) (leaf 132507192107217))))) (.fork (.fork (.fork (leaf 132507192074449) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896))) (.fork (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288)) (.fork (leaf 9445818463007429755056) (leaf 114)))) (.fork (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679267))) (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7986896979) (.fork (leaf 7986896947) (leaf 8255332403))) (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)))) (.fork (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547))) (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))))) (.fork (.fork (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 16309182643)))) (.fork (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (leaf 66528306159717))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (leaf 68727329415253))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727329415221) (.fork (leaf 64329148571733) (leaf 64329148571701))) (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661)))) (.fork (.fork (leaf 136905641320629) (.fork (leaf 139104664576213) (leaf 134706483732693))) (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 69826975260775))))) (.fork (.fork (.fork (leaf 69826975260759) (.fork (leaf 140204444672243) (leaf 136905775538407))) (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204310421735) (leaf 140204310421719)))) (.fork (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (.fork (leaf 66528440295513) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775325369) (leaf 136905641238745))) (.fork (.fork (leaf 136904835801273) (leaf 9445854497302812360920)) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)))) (.fork (.fork (leaf 9187586568371679461560) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672))) (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068411) (leaf 69827243696187))))) (.fork (.fork (.fork (leaf 67627683504187) (.fork (leaf 67627683373115) (leaf 140204578857195))) (.fork (.fork (leaf 140204578857179) (leaf 9372081034554964132026)) (.fork (leaf 2072701) (leaf 114852675792889672658419804)))) (.fork (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 9445881521099734106334))) (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)))) (.fork (.fork (.fork (leaf 9408965512754617893054) (leaf 70927023841401)) (.fork (leaf 70927023841377) (leaf 70927023841345))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926889590897) (leaf 70926889590881))) (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889525313) (leaf 70926889394241)))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (leaf 3162371))) (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3219847) (leaf 3227907))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3252619) (.fork (leaf 3260675) (leaf 3285391))) (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (leaf 3449251)))) (.fork (.fork (leaf 3482023) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3326223) (leaf 3178773)) (.fork (leaf 3522841) (leaf 3244315))))) (.fork (.fork (.fork (leaf 3277083) (.fork (leaf 3326235) (leaf 3359007))) (.fork (.fork (leaf 3359011) (leaf 3178789)) (.fork (leaf 3326247) (leaf 3244331)))) (.fork (.fork (.fork (leaf 3326251) (leaf 3359023)) (.fork (leaf 3457327) (leaf 3309873))) (.fork (.fork (leaf 3375413) (leaf 3391797)) (.fork (leaf 3424565) (leaf 3506485))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3522869) (.fork (leaf 3359035) (leaf 3391803))) (.fork (.fork (leaf 3440955) (leaf 3522875)) (.fork (leaf 3350935) (leaf 3375425)))) (.fork (.fork (leaf 3408193) (.fork (leaf 3440961) (leaf 3506497))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3195205) (leaf 3162439))))) (.fork (.fork (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3293511))) (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363)))) (.fork (.fork (.fork (leaf 3260747) (leaf 3293515)) (.fork (leaf 3342667) (leaf 3244369))) (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3490133) (leaf 3178841))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3227993) (.fork (leaf 3178845) (leaf 3277149))) (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3277151) (leaf 3318163)))) (.fork (.fork (leaf 3408225) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3424613) (leaf 3228009)) (.fork (leaf 3309929) (leaf 3457387))))) (.fork (.fork (.fork (leaf 3244397) (.fork (leaf 3260781) (leaf 3309933))) (.fork (.fork (leaf 3244399) (leaf 3285391)) (.fork (leaf 3309935) (leaf 3408241)))) (.fork (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3424627) (leaf 3252619))) (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3539321) (.fork (leaf 3187075) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021)))) (.fork (.fork (leaf 3473789) (.fork (leaf 3506557) (leaf 3539325))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3441023))))) (.fork (.fork (.fork (leaf 3539327) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 1138695) (leaf 9663807495)) (.fork (leaf 10200743943) (leaf 10201653272)))) (.fork (.fork (.fork (leaf 11274616839) (leaf 11275395112)) (.fork (leaf 11677319175) (leaf 11678048302))) (.fork (.fork (leaf 12483354682) (leaf 12885426183)) (.fork (leaf 12886007872) (leaf 647175))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1105999) (.fork (leaf 15033171975) (leaf 15033491552))) (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16643981319) (leaf 16644104312)))) (.fork (.fork (leaf 17046683655) (.fork (leaf 17046757502) (leaf 10201686040))) (.fork (.fork (leaf 10604339230) (leaf 11274616843)) (.fork (leaf 11275427880) (leaf 11543863340))))) (.fork (.fork (.fork (leaf 11678081070) (.fork (leaf 12483387450) (leaf 12886040640))) (.fork (.fork (leaf 14228217940) (leaf 15033524320)) (.fork (leaf 15301640203) (leaf 15301959780)))) (.fork (.fork (.fork (leaf 16107266160) (leaf 16644137080)) (.fork (leaf 17046683659) (leaf 17046790270))) (.fork (.fork (leaf 83572547584016) (leaf 86871082516496)) (.fork (leaf 92368640737296) (leaf 95667175669776))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 102264245534736) (.fork (leaf 105562780467216) (leaf 9664323600))) (.fork (.fork (leaf 116557896908816) (leaf 123154966773776)) (.fork (leaf 125353990062096) (leaf 131951059927056)))) (.fork (.fork (leaf 139647641436176) (.fork (leaf 86871619387416) (leaf 92369177608216))) (.fork (.fork (leaf 95667712540696) (leaf 102264782405656)) (.fork (leaf 105563317338136) (leaf 10201194520))))) (.fork (.fork (.fork (leaf 116558433779736) (.fork (leaf 123155503644696) (leaf 125354526933016))) (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 139648178307096)))) (.fork (.fork (.fork (leaf 92369580261406) (leaf 105563719991326)) (.fork (leaf 125354929586206) (leaf 131951999451166))) (.fork (.fork (leaf 136350046027806) (leaf 138549069316126)) (.fork (leaf 94569274638376) (leaf 95668786282536))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 102265856147496) (.fork (leaf 105564391079976) (leaf 11274936360))) (.fork (.fork (leaf 13892911144) (leaf 116559507521576)) (.fork (leaf 123156577386536) (leaf 125355600674856)))) (.fork (.fork (leaf 131952670539816) (.fork (leaf 136350717116456) (leaf 138549740404776))) (.fork (.fork (leaf 139649252048936) (leaf 116559775957036)) (.fork (leaf 123156845821996) (leaf 131952938975276))))) (.fork (.fork (.fork (leaf 102266258800686) (.fork (leaf 105564793733166) (leaf 123156980039726))) (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 138550143057966) (leaf 139649654702126)))) (.fork (.fork (.fork (leaf 105565599039546) (leaf 116560715481146)) (.fork (leaf 123157785346106) (leaf 125356808634426))) (.fork (.fork (leaf 136351925076026) (leaf 138550948364346)) (.fork (leaf 139650460008506) (leaf 12885549120))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 116561118134336) (.fork (leaf 123158187999296) (leaf 125357211287616))) (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (leaf 139650862661696)))) (.fork (.fork (.fork (leaf 15033172047) (leaf 15301640271)) (.fork (leaf 17046683727) (leaf 123159530176596))) (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (leaf 138552693194836))))) (.fork (.fork (.fork (leaf 139652204838996) (.fork (leaf 125359358771296) (leaf 131956428636256))) (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 136354743648356)))) (.fork (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.upC 0 0 [8, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)),⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 7 1 [6, 3, 39] (by decide)),(m.upC 7 1 [3, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩,⟨⟨(m.upC 11 0 [9, 15, 43] (by decide)),⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 0 [8, 28, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩,⟨⟨(m.upC 13 0 [12, 15, 9] (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩,⟨(m.upC 13 1 [12, 9, 5] (by decide)),(m.upC 13 1 [12, 5, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 13 1 [15, 9, 29] (by decide)),⟨(m.upC 13 1 [15, 5, 29] (by decide)),(m.upC 13 1 [9, 5, 29] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [5, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)),⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [25, 1, 49] (by decide)),⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.upC 21 1 [23, 17, 29] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 21 1 [29, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [23, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 30] (by decide)),⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩,⟨(m.upC 25 0 [27, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.sepC 26 (by decide)),(m.upC 26 1 [27, 24, 10] (by decide))⟩,⟨(m.upC 26 1 [27, 30, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [25, 31, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩,⟨⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [25, 21, 13] (by decide)),⟨(m.upC 29 1 [21, 13, 61] (by decide)),(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))⟩⟩,⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.sepC 33 (by decide)),⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩⟩⟩,⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩,⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩,⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩,⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [46, 39, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),⟨(m.upC 49 0 [48, 51, 17] (by decide)),(m.upC 49 0 [51, 53, 33] (by decide))⟩⟩,⟨⟨(m.upC 49 0 [51, 53, 17] (by decide)),(m.upC 49 0 [51, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [51, 53, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [54, 58, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 0 [54, 51, 23] (by decide)),⟨(m.upC 55 0 [54, 39, 23] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 51, 39] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 56 0 [58, 40] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.upC 59 0 [58, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.upC 59 1 [58, 43, 27] (by decide)),(m.upC 59 1 [57, 51, 43] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨(m.conC 9 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 6 5 (by decide)),(m.bitC 9 0 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),(m.bitC 12 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 12 3 (by decide)),⟨(m.bitC 12 5 (by decide)),(m.bitC 14 0 (by decide))⟩⟩,⟨⟨(m.bitC 16 0 (by decide)),(m.bitC 17 0 (by decide))⟩,⟨(m.bitC 18 5 (by decide)),(m.bitC 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 23 4 (by decide))⟩⟩,⟨⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩,⟨(m.bitC 25 2 (by decide)),(m.bitC 25 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 25 5 (by decide)),⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩,⟨⟨(m.bitC 28 2 (by decide)),(m.bitC 28 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 1 (by decide)),⟨(m.bitC 31 2 (by decide)),(m.bitC 31 4 (by decide))⟩⟩,⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 1 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),(m.bitC 39 2 (by decide))⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),(m.bitC 43 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 43 2 (by decide)),⟨(m.bitC 45 0 (by decide)),(m.bitC 45 3 (by decide))⟩⟩,⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 51 2 (by decide))⟩,⟨(m.bitC 51 4 (by decide)),(m.bitC 52 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 53 2 (by decide)),⟨(m.bitC 53 3 (by decide)),(m.bitC 53 4 (by decide))⟩⟩,⟨⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 54 4 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 56 2 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 59 5 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 3 (by decide)),⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 5 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩,⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 2 1 38 0 (by decide)),⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 62 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩,⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 22 0 (by decide)),⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 7 0 28 0 (by decide)),⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 62 0 (by decide)),⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩,⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 41 0 (by decide)),⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩,⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 19 0 28 0 (by decide)),⟨(m.pairC 19 0 31 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩,⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 55 0 (by decide)),⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩,⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 28 0 (by decide)),⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 31 0 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩,⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩,⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 31 0 41 0 (by decide)),⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 55 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩,⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 62 0 (by decide)),⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,9395867651,36243148804,37316890629,43759341574,39464439815,43759407112,39464570889,43759538186,81369497767948,151742536912909,327691245096974,362875617185807,433244361363472,362878838411282,433247582588947,433251877556244,50583172648982,59379265671191,182524567982104,332092513292313,340888606314522,340889143185435,464034445496348,464035519238173,94567933251614,367281180872735,376077810765856,19596021793,27651706914,23354118179,27649085476,57720213542,62015180839,62015639592,57718050857,62013018154,195732667797548,230919187501101,230921334984750,459649822396463,477242008440880,442056560644146,477244156055603,512428528144436,459649820430389,512430675628086,512426378563639,28725579832,398961164933269543421546554,58794086459,63089053756,55033827389,63086891070,34536232497912903700544,239718501879873,459650896138306,486040249208899,521224621297732,486039175204933,521223547293766,450852653797447,521227842523208,521223545458761,21745864779,25503961165,29798928463,21206896721,32174977212080062009426,208931102888019,477245766996052,477245765029973,472846644777046,490439904563287,208932176760920,204533591281753,208931637792858,490441517404251,486042933760092,490440978436189,481642737930334,552013629591647,244119770468448,261713567125601,525629111111778,543221297156195,512434432610404,525628574109797,508035312357478,543222907768935,525628572143720,244120844341353,239722258862186,244120305373291,525630184984684,552018464051309,525629646016622,31947657327,33021399152,31410196593,31409672306,31408623731,33021464692,31947067509,31946543222,31945494647,33019236472,26576785529,22281818234,66311590012,67385331837,65774129278,65773604991,65772556416,67385397377,66311000194,66310475907,66309427332,67384742021,67384217734,67383169159,60941766792,60940718217,56645750922,302267762492004626020765835,274910391472268,266113224183949,266113223659662,266113222611087,274909317206160,274909316681873,274909315633298,257312835670163,257312834621588,257308539654293,556419732115606,547622564827287,547622564303000,547622563254425,556418657325210,538822176313499,279308438048924,266113761120413,266113760596126,279307900653727,279307900129440,560817778692257,547623101763746,547623101239459,547623100190884,560817241297061,560817240772774,560817239724199,543220758712488,543216463745193,279309511921834,274910926442667,279308972953772,270508584964269,270504289996974,560818315169967,560818314645680,379611858025047785011482802,3723878398533908715133967536308,275659881476161254932615349,290175846595386507745562806,295012731564574974149791928,25962752021863400147132925538177209,33588581533914097254983533853282494,251482546378130106297258176,30506011840789485172599468301488321,23909610725211147210948,4026765510,10469216455,36780085449,38390698187,40538181837,44833149135,4026896593,7248122067,11543089365,37853958359,38390829273,41612054747,45907022045,129756600832222,116561923903711,116561923379424,129756062912737,402469848453346,402469311058147,402469310533860,391704363136410020340699365,31289353326164871090406,33650536567599693697255,394124871286943072905269480,33945864629959086248169,191337842970858,186939257491691,472847183614188,481643276636397,468448598135022,481643813507311,472846644646128,235322603573489,222127925072114,508035851194611,516831944216820,503637265715445,516832481087734,516831405248759,25962752060549764262585005237047545,2357267556681259372349974155514,110874169597,86178107646,3109892780192054758674024435967,111947714816,86177911042,110337102083,111947911428,110876397829,139587144321126226558567657786004550357399794487559,461828554846755158853521673,473913975381508598435877130,494455678061052546466844940,2060145022143449308805405741325,113021456654,116243075343,301056917940763964056211729,291385511383846930658562325,20771653705709708026163038458679576,461828554846805749273661722,295010370147117758516138268,85080409585223917500413821525277937949,278084965896596592349352223,3060342529211794655077981491488,85080896343200216257398988732896514340,102286266662,113023684903,102284235048,2436495720376259463441191375145,297423793991242605182685482,309521760167592166357209387,2476152119350389037211321176364,308311653576219430940381486,28042366043830084112688,229723062631056051436032305,102284431666,3773395991840173693419877044531,696981374102783336584288512231770890441012,110337495349,696979375635865440794415236090395668844855,478750269027835068952154424,484784271504135513069195578,102285480252,3819501137640591678,696981373615926277934134157719443315626304,267200943162201960253231426,2535609512110016986025940717894,308304126367774272855937351,113022505288,2535609513438380717716632736073,37783417958417406103883,3783299521305122794240196153676,170161387127468202615645079795671437652,470287788290532664729211222,20771653705709708188292620749050202,470277161668759962972721499,67797605706495997883648211980384342367,309522645683378482124132704,301055294375075096216506723,309522645683402684265075046,20771653687573164220604610439745896,105505788265,3723877189608053071708579172715,309521760077484981921517933,170161387157184808187556202357419348339,461828407236833154376339830,3763492480381354750471275680121,10304702164991478401066422056653178,111948763515,301056475002715806500065661,309522645665370692764242304,10304702166201142054406405964435844,3050424501049752422387882791301,37783526058004213338503,102286004617,20771653682737313368193502722331024,111950074257,4129922732009881355041239863698,4169529558678970041954773569945,114095002010,3723878399419406515654096589211,2535609513438380746302056534428,308303240906033340366393758,10385831768338971542009828030419360,1881880445346907620353327534497,34536232493505190302118,297430878405763610013012391,3050428136091370625695795515816,2466237713242430244858865783209,2535592586705838537843216519594,2535592586705838537842948084140,2535609513438380695724521132462,2466273982050450724810612576688,308303240906033336071000497,2535609513438380711117683921330,309521760131528172617109940,696981374102783336584288512231770889916854,3763492480381408740881655828921,302266581756288516842918330,37192960000856571285949,37488324078818037895618,309522645611314291016176067,37193104116044647141832,301058836456188620449812938,24989077542822864908519858592584139,70456386216624323759461067773664432591,309521760131547963826409936,372358007887384040822149586,43204940494870398008804077117526118868,115170382293,461828554846790351815905751,59818018515166774244110451217749119451,3783299521305122794244491121116,30506011840789780536677421177147870,479948568225676996370371040,3733781910583041524623105069538,30506011848043778176238361639555555,70452816175774495827795735522111001062,479958604479581744309408232,70457359891139638563532955323616924139,110873776620,696975387951878086046353748768250269405677,30830520495764186410572067213316591,116242682352,3773381483992360453135567294961,696982703574227489305465605738508566008306,308312981777792938081489395,461828407164757958756635128,114097164793,37635771961429442105851,2292418513388356935669873788592254681747967]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 168721759044578992504369862584357060856777160467607528018183457509988361104187392407505381917668657143546959143469020402349220693741129356849632719760832746584016091181086562121038456395172931519830190223177813041129645667785362034545927040933264324847836206685687192259252768854118874318759002340107857202812645705967924965906671278279071475636521498461166644467719953841988409891106990819133213301719964201282629142169691218301680040144505927825139193746242505719123637664806393543812607671804050818325539116148313994288670048474911477118216894286033436854666866016695136308610422256775011724481541175123751416531351671649982855064102298649816746661510578293989665907483907316815636744132885316048718180742422770857524798002834360303735019632715010904711218675554789939310763939853603837950462944273970528579316108923194432314496601197505591820084548268267499147601368905845610235459081783501260384381702911472955966641822302072520038408977310957473415358203021546211654615186228493500932044495894324363548707779157400707179728046840447757236890073629385889355580885158279422940064571800460514975183853333858435505584817189327090908003490373384035081326236365438000206500729081820178062167481322671296885502193249164173590231573753048971942575431867041871062794873669159630122519344029036449417886714918980916492707116052343066286825167248047598698935436180542671338146544966219259984569253825694646632840965088221490770528446496337906725974764545261662738109392786339194933615810040532388754457664409226649173188237052131576628411458965692343805737782834877876310902698587900728851492270633428670050899039059877356176333451319253097622967172452731583496052500351008750410126084798437861838957901203752298118385941317979743630205223902101385740096083156092570831019923691509618510461762890632364519377667708288570548972057395246934889809630221887338835060736562146563772546771983643032000460375402910091982980708614644627511884438333043040465837814145536602736462435545167228959177168807643500451602742378907123942221971227795911381534575816731293496608103095353222896649980672882791028765815503428845705737182147592075471057276948779515871469624902598692515788589802950818170788916133601454626637195205900974918766549217348295655462835939100228256769813934580986114257899970306083331850091252751653907496156211223500120028083759157121326594908090135808514635241192863301325762701898831472557181056056702838061639163474229783046428167560937385348546639704284460836466128193416501285629897507455486363837198227955546965052395518293829871239922559131356753711586429351061592235508783271961438923997463194195489714566389996804211804096939417687737921130989675189664945757423723011858350455267262376205627179367249501445246572641671752987809602700771569076999437494337994175446157065225881396287839565808068321615365153135225768536647017061514638178523992550875558640414826712602292536349757508625318221011295934120003790901568250455621494089835463774203726100347711737776798121543988250005615364394329060325792681307870237773629072275681044358963104599307771856895599583749097663333982876918557497739700255975789291687882333520230135145775280408516787834013404505369141938175069767064517477604958726650318787779865327958542438543001995355038652422373835738168903729349049600719764200052740322756968656826307585618335813359861281180026217031198362955088689855351463009779733173590483358656594462998535635056843637266068387414360344495264479896122900376087983528030009286140342524595666777531054020936496046890555451461981141173673419514102674538513941635091066264461385108376216198493799777352941651584978202759952738937656462764022507730963195262414640506926022921225512053215347682829679998170756121931399725777765916713973940416442198608858461324547709212175344136557655849515095693091623397609528747521390354101678846797965516718172266046592429099862923509943971167229167744844380477083296783259645284357982018292442514611113367972284025859848762980182404191381937261387385132496394942323272862316728229728293836177860380614410090064508484113092949051757214511523031973746626043228116927501812695117330783621757932194863134142256285571063505207143099775021471677265214757097563339242820746253744357271640373067186298641462550022419162202761175743511002204864514)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2436488466673677722497690833411,3723878398533908688737902825992,116242878985,3763492480676610742045980365322,2436495720376259463445486866955,3773381488715303467134850044430,84567298576,85080734083956028483959120700346536469,25962752021863695313052498836361751,25962752060549764298616000473764377,253892933046530587658666959617190629914,3783299521305122734857977958939,2060125676673734074760981287457,3763492480381300654491941311019,30506011840789780536712618435154476,3179184782133911252293593731629,3763492480381408776077034000945,67798417171261757632956485501488140854,3050424501787622185336264856119,309522350517430315079471672,110873252409,372366714822651027402134075,116241764924,30506011840787714231125196656087613,67797605706496000835523644320311874114,163514598081719703039442570109407990341,3819512132756869702,34831632655246777520712,3050424501049698372594478256714,2416744296976998214634350711371,297428516934256594264887885,696981374102783355927101626065837685215823,83086648750900355681845256572353122897,19229903307243438914797794228834898,696981372074324490308988527741520248083035,489630011036498777707057757,84415795448678549124482310457865507423,3723878399124258614864468775522,70456386216624325530816945786311742054,9317956058027188911068416241286539404453251273538647954026,32470161148251430589036,2228553225847625515833628430958,30992789678531565876407676504609391,454574999821002989960434290,379620269776376397172642419,3783299521304906568672933286516,26043881735241000870702729293337211,3179184781838709303918712459901,696981374102783361978372380764608531010175,2436495720376259463439580762753,302267467254038449236808323,37487134778853996597893,33649779844097590301319,36601258895891119215241,23909718829193849737870,33059484033738884518546,4540129834176254612,32321614270791040504470,3783299521305050712447506158231,83086648750900355681845256565642007194,3773395996563116707419159270043,37486702611429177889437,470287197922664710911759007,459410703171527897864082081,28337549854633500840613,2466254643221563339705142219430,2515763782460643896209788113576,2515764992124405331381382812329,2515784337298990773601278628522,2515784337298990650455976317611,2515783127635229215284381618860,2377133843235266624495679705773,278084522940468074709783214,2377115705658155273129506902703,2218658173032152630233998299824,2387030109256473972392024347313,2466258271770738309985568297650,2515764992124405432539136922291,170161387157173928150219454293667484340,2218641246004390487587191788213,2278072040624234737382498505398,170161387008599358048277781373330395831,1393962083348219515827363953236592911717048,170161386968984067865325986952267436729,170161387157173929478096797224603488954,2466254643222374020623417742012,3763492480381408751883483222718,32174472690159508329151,34535655966782998516416,33945143970446965805761,29517817271173190390466,31583672463447323906755,29517817253581004346052,340930363327552033328272069,442483380261475680100225734,423138205676134613663027911,406213243949297436000260808,297422908529495076428681929,1257898213499540007081870234314,1257898213499503969488221246155,1267801729533547841065361478348,3763491271455336935668464653005,3723878398533908715125376586446,3783298311641415378067088446159,30911660032861337989466484223644368,35049271596843900279592537636475601,696981374102595161235098419262847787504338,493256788495342665231176403,493257378863210619048628948,4090272371908672979719595070166,4209143638755366494641562391256,113023029977,475123491568991181428036315,106580185820,106580710109,107654583006,484794898125908214825685728,489630601404366731524510434,109799379683,109798986468,282920816586794549789332197,282920816586794547641848550,282920816586794543883752167,282920816586794551936815848,282920816586794546031235817,282920816586794546568106730,282920816586801150348759787,282920816586794518918173420,2317687329479020958471240487661,2317687329479129066854140875502,2317699420803900981371137692399,2317687330660261119537037185776,2515777080644479513137025127153,2317687329479345239639475884786,2377127796244516922344565117683,2456355958758781259940256551668,2317687329479453326032143389429,2317687329479093038056585040630,2317687329479020945277100757751,30255578934535570723576,34682797512225863111417,4863953572553265916,25680894517037350785791,19797969280834683930549271726265089,1723415658132555312354313900805,24795342688717003559691,285340734711818994744169228,454588134028921648417870605,3819512132756706065,2525695107773648276458404778774,4576066273292423960,26043881732822558899625518589285146,308312981777792936201655067,3169321156518168458377012187932,30831778316589461103425851427263263,270825064199759061132022561,286545674791597047582167843,249913038346299138246847887147439756070,167502525477800362327216208234809529129,155537688445777277236064237862169875243,25962752021863400147115333083206444,460619628919076135833965357,696981374102832883205835612903788915725104,268409573888093161519682354,478748793378407555699512115,308313128739137215874208565,37635879973039207879479,2436525944407211570107343934264,2278068413256480047951896646457,1125555035717727387621891896995810424908734679542141757,3733781919438559667073521161022,11151717557364347468128461730913900002324779840,2466254644403037698934866973506,411048357058066173695497028,270827721143586542874301255,696981374102783355927101626065837685740360,19797929666752836502499743209001803,85080734133484513781951772922246632285,2535592586705838537851002164062,285332469561559887816004447,1743228743095269751715900167008,3050424506805154587783772377953,2228558059927122110506181628771,5709682307679990462751960078178052320597381990,10705599157034764189000075640552232148236768106,2387020434898185801986774012779,2387020430027524740010880668524,279289906678997778231399278,17363723546047939949305240491397999,36601637270827585770353,36306615475246240863091,2060175245436513613930310275956,33650626648388334130037,3109858921414632362678089487222,26043881727984345999176293940335484,19148892559436573398894741836927869,593522905270037535316515603550956085777278,2832520458062155433599218324354,265987294976218825673773955,14006065884959771518190459368947668716462084996,22392978635996709780170508754621340,4040787420632753455921579234206,2287986436843855914930518725535,16950548240468955276584528549672769979919209379,9219876341950002712538610774481967670696676635023635518374,9612937585880030404177053209725538007038655396531092525997,696981374102832868696954727912599461729198,30992779772593251371207978837185455,75532365903345339639662831509905025751451996298278228066276298,64481527941968846306962201093099468943267087740358485071827924,4129955372563208105190902797269,3733814559991886417223183045590,35339907166177378580457171485452119735860640515509543702209450378515158003,4129908216044473785048301179892,117291216067217618419757989511375169434893341103096,170160494651914736578184545694043608057,11419370057218016336322879785021815589739959295]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 33878605940643359493827730493355751618647987611224833189407806351120905659503596457845410717488399857981720801721933096164904460088495568864813812778956302998713323676014637955493314862745907672195663107744222587050849753758614970596870807102716499073715364077773677679221927396593563797513975340627694533716124905218669290634423410254815946355130294039620940539054539741339886951754622334518158414096452351101378691166951403820019962466686308387111222485903230522151289576200342723364617788732704487231054321386994738137091900646778849113273735450769885009576620687922165949861838100336676902397175563217705858779553297442120361475575954477057998427748722172794062106943924803662518378875205826328950029783885085251710155184297115583507281314430460966384940182436201760512126461857440361485831427713385405178206872931238774381000353456027717489288119356584864764279213270163772894650840413196993345563127927089639953865257021557544182319499434420060581477081431260394446997600124599756462677418906374655214254912525475938143543178418484488644106670058083219921391442535639242968508347910143744643746305954210007079039864805877128306137324694446879439961293224703065588900477412850584359882948589775746320717902244882494246842256409343041232131389148417180424956998603481516417390737569462649251967229180341722320715027829861672832097808118655087192447886600278936522815425426200729618243891763012674242119069925705187180193260874891396076413646252989263826291320459021829008824727278945615801510753746909430182262359266660421701975322199223592732070771186768396854136309770225576512538481186816815204110084875695778801589497230202396809924263657169667848334391393882129220148677808381395255742483385781777494128358706416190871144108793416464134169593156558706444947014514980027648260048544937674879561967585207905379303137106422656177232012217760652605024318682487332918983712935536805034397210581956673226864186937082928385493299942663930956990417020222728399069091966001011510991886328477127055390862401799620780873872012258002521112683929833103204026324920988495185698157430171264036461891646731332709415858990777140987093788343555169528652332716941164916354269044486572944918825843496819513531344988468623340980890593024386847307447347875683292534327021452863673846435436431992997318170106581087743889859145138468167636110776424375055825654280958618484070730928259237364905434258202680429314990942813006283558126235053764911027249493222128823095441909814772269788848790310144592619157194209433490409043425327240483500811672585802211216157308962445463539312238403750439544083601317192913981757139295245271060839698881665498981240993129700475684635862360171515071128673962113368621802946616080306923290105947910847494465385252592273200873274758718958282140076423663803681208990267905038783936122174429187384233574935222294142803510708545829627630819792691207561288876624717302226366028390964793818028074777891338881049041901088676370149079450250342505615658863829630035930252512277751090399743898954859907246387695472685253321810983165674874727140041311464143215765681750876539893336986398146483500292015043548872255687833455942087189735919103830440178352426743567073622917131522416929053827611493252606703231678168231929677610922803875093414289099870944628459034186704574528566934538365515736330510216139725899741119286230627827773492411413185131261975785942595801965325034381333383860855762774580285151679739046494665987598166109572272869981813702713414976795773776287031523928944455622177277832843121473456514779493439741257074229257344683787021365183548491875046239655540487416963033692767367086066949699869000780160049867972735435032961383113282715265775702998937724210665198951319104783884)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [309522645611320897482626132,160191203405273782887068825186599179372,3451287888354842046420831445454775155801804465653804436323277772657841,4107742508908418226,18662045389796671148174191923303603,2535609513438380746313332135092,85080896432399607344587011642351162550,2535609509748491449034037269687,27585275530803593029029814809531577,5397357526731373475494443725714463767805498556,295012731672674566862410941,11240773501612218706010086268476411836876625087,32911838036754411623616,2337507670653596706381431477442,11419370051901996838603929262031075778223150279,1328615238961551985237876870321291205547208,85080409585200949090504828480282989777,2297893588806168727225953850579,309522645467177110828192981,93547479465181154369662121019209520594961776448732,25714074046472524071795490786079120120210747569645338076583236,1388516896887678726222996641882120607733086,20365995605281247586097345128961379,127330231031350446369255646041700789873115322680417319927147236720478175986892061744764331,5709682307679990442941291343284903423822796215,1747775317402372344328459111946112991106494,5709682307680071592390374684877676746204812736,11329693324936574171988952373794271912848004555,276876482852898336196400588,5709671415984413272346382717303504695588754893,604413934853521054189001693485418028406225,51428246190622977954391070632233345823550327784156995091633659,46495313367112109349532864791316857754457193745946452282678956456629442047]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 582834170053311466081811079982950747007082136658717548539039513946544984315111453068288972992748519431751214634847537992561037009877484574218274004012545036866509582924573622696536628960340793762083853699000749779437797947838851631430416686521580399652713928072949013449841282199335987979454154583244056301713187243217563767949760702414758509877266431321119619118444035034713976926029001037883559119902994724097923133219841059245256172580195969285834516619346953285874749250134080131212190738989853349356880821787599476858821561351197192280652697918513063493570304178308354678989230253164001118398466128733168912961191196596888589123917777284785735744322050314676293498534434016434267784472896130808831249615782921455377787647050594885343969701787334647645354294884065830195757351496774505072428889531214529419726891836730204890956235915630968373071413235135822829207962015327631868549758972020219391654816487732779327745970223080929237001171693953341040064379019269135798863131363706417879153539834560585030324644571206778886336336591795049566865849105745058443554995684098095617331707338421242897924562911592797900803003208322291783786534391140332905505765749636099849631816465636312361026417580392128849880010202041379247473616015845034678069031101365548315243001669452613166582710404429384772326399765130485009086483555265769978544181096310111775777413641162466864464064042344097088161100147269540389088567276009981250192083969145310250223529865897962299758148914912305615123889372788002541408779887715354422147323098111412711993029791866384245690836589389818820639122185424848246372174389211445781876730011408433217150046216089257605628428163567141893083915220670345179842416833155597093135961658939848323619946515815142366999137977433645917884568629187051643618973556423612130531572861428418246228444178365060812621810063390609511473661392353049427362162508600018170104863443042082100842476177266928817876341867758497649376626288035073770269980172617409815304925097437446350323390686170868668454514018057874387793362839017789756250678775763041285906496268102992218265462023739415298778433005784134862049137789481488763703144679342339759576907654090891055661599532620975176906772882867883380093298937831969837643919759442550165969984669343942365870908023895019891209683565615370119513906674406291021274299341303693115636570122198558271314329497724220385941369538735889712581265795884808932038255324056212727603808234256188540756507951606584665776317835023025398414049957755854385354820976997051307964672072659455176207208516395046917424178233118418313898992450740588472124290135793477422443781139493491040180306346702992030886960092777823541897707776002871646983887068770885474231389134420904298967680243550477725126216840940273965638712470374638422589056762567524713580810984842592191299722898767744824972477626124733510091536056761069963237149065181646496952059710683867438458039817227794193189369)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [37487080986365644445206,164178806342230369147496859491783415320,144902403650779691568502618205111719450,152879800381494265451073908781067015708,143572851136438699122156981934696306205,36455018197933184128543,2535582913380531986983375869492,298634195532335740548814390,27451889966313866499640,34831632655242214118970,275662537915365662125954619,35126023839124121130765,297428959638095568348845850,696982703574217583366856150860193460918043,46773628212527706754082531005969578700744889145117,29518339723916216669982,24989077512599129068293971209983814,18174940705654873904148093716174663,914746799889189085788320324952080806713234,309518217906306051203831699,696979375635865440794415236090394057906111,696981374102832883207163850541287111137226,421299791058940679494730401056491107885962459186255424355868874699,309522645683378491520423884,3109856503562993133419739551693,10225193418219527299371861103900852836386578946086748231649,2337443590648406740186889230306,290166990302589735440488419,2535609509748473419229479868388,1383061748195031580614631116471180713727974,1285060426603059688532028642188305506768871,155537931864420007255580955191991867368,11419293828651806578145828566555245171231168494,696981374102783355926363648201103472465903,85080734133492979066594167933251491831,19230042004891512724051655501551608,2416720116099134423836301367289,259947093583189105867266043,309518217906306064357267453,461828554846816746537981951]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1050821030184033561365685240793415920080849849254577959520993126297199570506192146113609932568691790539654491978848099989035573007165386422900415573938447880046145548631484858239866389380645361508823095738724378050252665540406415040506624803380319279561451348940937696647494919256778598674388385683628719156870813077482623482010361616439011513622955682438416284003376495894928346999753897327281705826227150759702650799923409353208209750695428176330725637126513796989889507484198334861821811551635856719007976113685724009804226156181448986920725979967347221608671829027772780905908678138369343868927994420172597479172419643838191291319270544571845382766695081473782834210997350440390381768622976107189828028987558619210405928475043842551576772928951888544719824843738264022745619757516237205515254035878687396385358256939037319279385814709763314433823948595572533534910165284382201674013227497689612058920782164637596153312426094779172112544567062043331700205079942133253629516518302898338916176993619620096741301513544501949939519636180791433915298670145066973716042777257746926086355464960598064054970870629767008652038009566521420494686276348421898854385894935583358699284097356104213794419278839065646512571842390428143486288801300860614325593152455709674946695895119814387554970724910288471423015096402525616705875677620949014930057130600845769781506099143500630169244289785740438520513556426070931519244548960219466402107223502807725666525800906133604269083165100932692399072444317936300699384051601151619577946309436035953981019542715802851808544976795482189714912392055951891684268438256767484476683359678013012903006262979464644506391372140947374553104432701076240851290224129914734694258732731588389191349337260256421268714919557438403480953840813801800611398186490207996294749110223613037023774118615406419813749827574250622646140262251459302699360122122511596828541005088305690966338506503184008502611607288806637452158163656655212663295241019631651593001935351651129656304518485808744700504979961001730542279359897233287723858141869794032531185878463969407191399252325895923058841806530704184821569950143154408265516862472990228383236645457452833269274966664008931085547028274862944444712634665491065372780965264651963320575815548508070290315131495154874728559197216543385521249443535168723627936349360117846148418529679641429799007964822801389238049974319802425010656212379006728220914143075968198444632808715694783948471272882118433907413900580587397237474133950332288609831808868833289455119696738771885671154829806966723744628430565778891577275442240004949472280933266163565831996462960167475855116666896996554733610103945863825745940147665034350174793478347653794092657253405342959215454058515766846916231207685259298264270077875748619328871379662340653908374604968396236464249281859629445673527384444254376934565884459468671346978484792639063530056118604168664873265099083872172722266647022059389833732265415751287842749690513695985189945097175937010336583903674385988)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1393965405119936693077053500644861850949634,3060338901991577922423774582787,3050424501049752422387882268676,270830672298319798999455750,309522645467199112336873479,291386101481408735602808841,35421784130496021436427,301058541308287839143499791,170161387157184803759653009348942370839,4050661917871631396599383660569,3050424501049698372587767830554,18243686561005654557808087485114705637470836767,3773395991840137655824617052192,309521760167550372834744354,3423140386208716836,37193104124837518546982,2278081712621087464774601807913,2466267943767591037377671600171,261155133526676654541412398,222466703393909317098969136,493260478438632557954406450,2535609513438380730910772795443,32617663014660034664500,35273309543754053523509,3723877189608053051911195858999,2377133843235320667691208153148,299849025120701881922099261,85080895838114635599865756829499791423,10527215014066920793858266673559794637409097795,37634781048553328580676,3050435381382074904257051629637,36749337333015270103110,291376655703572692219435082,2515764992124333273786539579467,1663987281658921707677504772173,2535609513438380704522493204558,2387032521352044518912463149135,2416735833167915194939288623184,44214974365894249751705042562472903095274088568915,17039446328262478808116511819330506884757198933,1355848464654430051047490749235955831674967,3050387024349290319090063022168,203121970107112593835694170,36306507388855183972444,297428369414349415783274590,309521760131563365848553567,2436557382677474330519436204128,155537363828188413600471696454991485026,25070326037989090799962321417181285,2515783127635283258479910066283,4413800345921788016,2228552016921805903403476588658,2337443590648406740186889230451,74445774203715786664649797383481399420,33797732162838648166533,3723878398533872664338930374791,67797524626382444011397843746247809161,20609315192253432851092488552978571,459410703171492704633395341,20609275568500769162006658383353999,745385576194940383405391461225181657185387553234360465,297422908529501671079778450,90989450219101622767189114682154341345686369605790,13630789516704225927292148277975200,36601078573765005842600,10142403264407387631154403240319148,85080734083975374691255843334925359277,36602663981589582616751,304682366567314857698269365,290177469963011560450562230,304682366134969280585013432,304685909206868138118912185,37488324131611509561537,23319422840687685048515,3549205980934084806,3927605124642085063,37783417916627104864458,1663987280330666062377869646027,19960278086147424687330798748309708,20041358196073042928672510986950861,309522645521233511772428494,459410703171527889005484241,308311652477198167364376788,20771653702080126085675614175762649,301055737187024657055357146,243019918301084286475344096,3367343204443599790203704842465,4090276000014495575089557379299,155537931874327154052174940522367162596,8600633083084024112648552952436966,10385831803403871311271209145768167,10304702164991478743359784409110760,51428197150749594664884082159242604409590305054202423458142441,1393956766192807864975043584169872970750186,83086648750910034172654521025814075627,84416120135610193864954839932163856620,85080734143412215417198796830121138413,169496691514600756586147933799960254702,84416120006802767036113277992681085167,59819560017913150879960194246011721970,169496854308714830139764693340192053491,14317775398827192630992840816747663542198671604,5575817938813371564616359048522071755047770357,1137445807864647083870656279453923267145172274601892086,1248192555934793988723529972610682611881254232887859447,2476152119350389041610709866744,2228535090779325331316591237380,2228535088418015971499210840326,2535602256193645803446979041543,308312981777799533271423263,1225142812423435184527101513438233908484384,1743228743095197694121862142245,37488324114002409986346,461847149182795861154797868,2268180609716298287802381244717,93547211872572327642709662204792040101824517380399,2169074072275526449099242215729,272038565226472660842092850,10304702164991035156725125017770291,2515784337299044816796807076148,170161711725256063757795003500927916341,430393531643407235837729079,25962752021863695295038106232691000,379621450422038109479049535,35421207768704862427460,1328615239042711351138387875717699641547081,2525695107773648283055474547019,1842265156787323341012868405580,2535609513438380704520614156621,299849025319003227543574862,2377115707429132776198171269455,3109892780634776616443053676880,308308849382854663074552145,309522645611292308568742226,2436525943521749829174854392147,165508034357877941549331317120837097812,263573280728146656814143830,17201464286141474253042658635290967,383169560621908991149091840032848311675872798493055321,25962752096817538851017276697385306,2386996251363792715008245799259,163513705120849009428325977458597370204,3050424501787622185336264333662,2047287610133040995634280564431437151082849,36601799341020408355171,299841940489869561345349988,232139438260495027335862631,22433835080338885351785,2047303563141056075351601885639641086564716,290167877601823504884570477,23319422911065019685231,307100808394204299137096048,20203696714369596246749858442811763,308312981777786339131890036,291385954105731089848113527,5709671387402847277358333035455413774404753786,2535609513438380717723344640379,2535592584787088904016773519740,170161387157173929478655243578397432190,494463942418609938515958143,45802369084685087077938637113934625675711298518119784534514058,74445774203719413442108641271005518219,85080734143383198392956350007671036300,11106805688902250942440939296285006051182647696,85080896392756504340539633194451147165,309521760167611957567560095,11419337390112333567652650903171740265388186017,3763492480380958365525756189090,4278471909355921905637561997732,13783254489453086831756966835369917469020559798,1257898213499792219662293146040,233954512971094263882655052930997033402,1393962083753946954199307821581781676857789,2525699946428766116524559079871,2347411190672011276258861390272,291384329783294536016402883,157531368190063205750144068224021043652,1393962083753917244847881826470510866995653,309521759915375181712628167,291385953727318742602652105,203120790091970217423968714,1274162084155862289734718131013654040811984,256319723558434733344594385,301050571432061099081243090,203120790380200595991828947,1355806588373983865661022135537610396015060,301049538324314381729176021,3723878398533872686337485445591,914749455099658364286264472475621459630552,1328619227943643237374851486834436095613403,10972968550603923992478006673278454491239422435,165508034338052766885897060695154104805,1812555803146926324958976580070,3783299521305122741461758974440,2466271568626570575566047320553,2198811232685460106325825198571,2436534410725430145571917634028,295010370147117773816502766,4209143639198070324807473797615,2535592586705838537842411215344,11419364609378211555558970102975445835019721201,11419337386788614432134642272376348019573135863,169496773129572119229179226379345205752,93547167271083262081604090423702468771467068971518,163513948836588886986054626919687920127]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 28462429003262927681090945408369012567420423808931368569535800768269625440485465760192144349892321844167274279082618016272967644877119725071742620139235138150333505624241087918353112528693571493525699717746253353145122287122708300642585071432690989082228545109510352034318766594003854100743178625842446549962776919932876628861520271819552664214513623649254387865776009215070774741124576973778340792695486731849936060637818158057162676256416701121336572018758097084318111745113026651263967772438275314110397675205652921324084984247165313378767199341927614308379903655991404535862246865739587431102240414003063176053044175298271429158574814137893075084384376527020229644011379684469118698783180666464758929077668141637965650759039324431243492736211946957996781508420756135999883094907515676536367436556232355061918600665712929511708845501485840681012218034324536723398076460262518366760848248236150526023930422161028947309160767142539326034184907998812823237982574978399271285346902306820032831934723163281353352877696920975214958673634794881322408801598870002956472705135694015258468040850178812571433654121198128625227622038258557648819105334158249908156162219269379437005626021519898474451327629425607711376439044820157024339629583355117459937758209302561844841874698822927881628099691113384201019114713625708761562827337030309118996791495097654357662965432296086423781691448694317830626432476122971802870947853347906978970116794422512201864078523576581715055960243478542864723320502427779441847099737336361676780551831717678506526675985576493781111498993850602963321175062892328671111934753856716700643423579537685562836638803728130297835562741476633103162908277927372428564292612020509556128532216139954272916890100898814178888688697661386081013633024437585391127043781817692260924966466290260967064357510572411407140719377152985252982183380946678138823665437510049917046860555837252955165586323620243694229175423917841709688609599164290489568691677597458557013512889967705669745340875627457174057721578943938172688030697995755680742343120786822402132686490324220319985226047072224361742328523167565462088226455269346010063147501605613517790908276399758417478846534861673677966816282207530332202079490889639822106963074246480812990705223674576750796803701652674466403818480887048540157684770995435548057932918241061431366294342912868843266334986458802192257103386197510829831824303513640327527251534157870038702820822351652622846194989996739237458343623478729620209420545340103400714922141790758135414133737262879365083126913461863805677959822715021230639521972019099586620482829595566491549363024671764980828444974165775040204116309663482282649184896220841202515388355197166288689806787056004086689697161972057061578531973880919991026643042133390160651612099541772794931300681018029770073213967990638348991165252850130247983765223039056670610137256219220647931356305878830175856329711275876108900938241418078420232438738529568859434362063148087681950679058394553959043337300506039802632257408775734860488465095767957615760037758342836937878028718337387030853103105989820431794203611789038328050157624072265727567027841432643618658804539508103901210098560240560977013404273339224664079858279768005109637501757966332964687801251507095987589450094568532962696803606855582220842293242910879925441649701523447133490170209733573772983523676267203768214843610213236956005351426984004894414477815898245333896246160610814347893716050324709893744602684928437369119202492580094067361744480360132779534035053565256822129256955163727102491015773426661737249413513031053832091403033383483130313099436103533128703489573702220524276899670445718830019902699193797708845837465417084755258223640155176233187641060096744408108102491445637964834549994983886434254971064128375637204835880651086418561698)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [914746799889189085788320324952079732972034,3971514751468765812298149403140,4040839403409636916887861598725,3921997159638240410497545673222,3971514761209655621493510642183,4011128842466787790290282617352,3852672517438259115103194716681,3892286598695391283899966691850,3931900670211633643501377427979,117293000143173036007795390736507029612106801682956,10225313145530185088350671089631660221757669095337778944525,61388644585836735936119379333132408897312267639310,914749458669699214114196137807873013062159,33183686025096262285889276093864464,18243686595566799798841288312948624033281415698,914749459643373729428114477731924622383636,75530207811355952999785152493060537860115417718559742342928921,4119731183408131160258385900820063933878846633236068768282,2773165830933891100104580143643,7493741914255329007830958923515170754182453789,56377825827973983312414,3486291835015143842081210898975,3050387024349344368883466541600,2109703727635435256167126374947,25962752079892577376419072032872996,2139382853850607218198875576869,3723877189608089100496201882150,2466273990020326920764349258279,1822468994720084232015351913001,111663265045577650314176588846922340907,4040782583748739252703300098605,162184315222353895374032518914072779315,2535592584787124941610959247924,513810151120622790387407413,27156904261108635736631,365111831775401148487539257,1017734208349350511941552503373588402169571861363628604,309522645611279106643565117,11374719538242273586275148848417689588775262787,5575817906910601542046142820508365289637419588,156867484299476013837019420812998089285,308310915688428876219193932,90989450219105611668418170603328744805164268132948,93547211899800236180552425447189015313605111061079,7493731026547841769927169545913301027237599837,159526507990542030893650707602900294239,516750302233213014652623783033191873798468671423727560474990156396,2535609513438434760912161184365,696981374102753636903678039636835883817582,7493731021896760927349556605611320704041032306,297428959638095574791592567,61388644613059327155904885710241736028193162467982,2337507670653596706383847398031,308312833789489389597858449,11419370059213399812906948604405713355138144925,37635645818847963880099,1881890116753464543982989548197,2337478649939951478593532369577,87700268327122479858236223676103478534007220869812,28272990839433059485306197987011587717200635110843488544054385371539315609,4119731183408131160257056591664926414941065382554788633544,28272990824622714117693746256396053725743820860169888839199964019050159049,11374735893067914823386013592729072038000729040,37193103907133142899666,92085665562927098102797919453645247080564551588834,141430824683655463054313065492793452185555619506633101521516522348597397029806695939406137913708798273633407551033699779885259354998016580607]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 4418472373307910884765658354724580254549236267959349038831709053386853255895673094102559316144018036116105248771465724858339877983936502596320202896303744894756511061790845753909701411056437019914511934559411000996867350432455311274408694096810787270047707722339134165623267535815289046215460360298117830918039646712931261016196929258244020311293612615456260803231567447784983729039211398497122859751422559543928859137740853723951728619946943785184764157408244689265845903347795374763756099432503043951868203373891811961258230653831901542551657629282530205649780030510573166834989502584495365501502021935598188173418480865779320459327597297607339006942482508349859064831922093210509416471925997393148923610532413170684993026080994138504666395164834467805128469928031849673361285052718213373313829879705922499973141132769309231577732857221096543794938337996339362361163088465654373144727318804985399753986554745388378438873793420961768915600773399888226167136935138072206506512779175451112670319011717527841012634161412231922863638717615905588346098029578471015501871954112996967355819680382723175536360214134154189088674896074158717252191427273713194618885639764418979024963065538623016963813926610533491192308756770548938735550677855687249683163281033659679629841040974913268255209371099808107916618198474572565966715770376847598462396089775813540877832719797499310648244566485423970097429184874150829738763376916684866154959741335847314385507008425704445919064384335540380683330038032383578812155157977740941227449813758473140977745855785439277391132744684328796020237192065066234858851196640374853811876714939014831150364194515781187151452150599014708483148241780305453118024400808720085965872911227971973921858934880347556756936062495177836545556689853888130774271959021009872443531419415217805589661381968612625950139054096392146239552726421309945576420275813309649492573725017081315338004332545010766374324090536765491169072454648706210188367779097804969663767598502963066816081968193024072111315682451194344952137039346355505416682410647951646540668972627078170687996563321518551007804434693489322860163683254859257983701513038440712216790039425393506410602419310654670637131675386922811947757976435652239657317125114544117503650130719261229659876437634223501175265077328996851866819785481029142759393351052568734702573457832445883902500582401628521335413916339089003290816806981486558706773461947956697985698245074834889977226611119105216405486891135331089814520083307976752298248128118134931237622703040736287270974340857508446996819906507292055670409355929217899954170823801760418649597266307639341024158726049708142811131748392003274716846454003531553446449339726186396911378517140631778855020048457284070873927581364453142034765769941424365150404823085267325455617689315334557968613391170510360832373674442027788551124267212984048886565999774576686677515685944743765762829312196518835442501938184778237161461296685180402679868267929025812998155607676231292045918920249571819379403602974510775106030255898324161044884936032254327690486338501808858762779015475547982126696878681341496372859440562954479528712986762185733304700628944568860)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [270820635972375050818722856,3763492480381408787072150281309,170161387038329267855061061575938153567,165508845674060665912307660524771843168,1034570063735885040519894489866705799748709,67797605765924379523343068978883992679,170161873984513550158314809981844855918,1742405240112920153143686911639165210729584,2802899364124256641988737375440,2466234086612545340366073240785,1393962082942531727809469319878329064758483,914749459156645421378929708885013779389653,23071520204997099436089900531049416116284236685142424014214166053550024928476894469338,914738820788815203550691652900368301563103,156867727846897155285295531647311289603,3050424501049752415786249100548,69428821705722841103953421721856345960000026582278,502896873064084267548001137559416000839960894753676609,67798417171256920748978227516539084159,10304702164991035156720726702824832,1350364063776928972065091447136852527816066,297422908529473087269969327,1045469069742087993027052006165781966757336,61388733761582978870127377274321959959011969408481,6277820178908622767055163452643650669432937515653281357282,86236893438087927687913492638763161068845397188068,19148466643983053983963030032653797,3181629173073978599028571547607190469121201305316652071198746186358246,6228816243121226863909629223116287410403103902066188361197,12750557961286535697874835035587120284159276967866542366675862258493096445769288020265138336701945,51026462663649090469147682595768626466022227363926384606125563,28272909951364730895059186424015325335980365073120752238842293287583489532,270824178611928333387079165,2270512842833176628875770530407060113464831]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 29974696899304031045731665367145973398198078939139167010622334296282121691026570612677348437872930968593564025433569079951732452647235236234593411246324794311132441295258179092414870830950791040267776366271457032489260889293509929071705028707011581878727191959480487626947167350153376892765826078767168289905122859239373401164279737308593639403867944753759997307881407744941839784860549037068265701486327873456735453241022641751759958706946909902586463256423873554661574250575009177961055758853368017748125856589888136843477135395181662996305843227017618164930323700125912118859101056389416092485172707711017741128126738629151419336129260221395816255499702006808691684403492795220490470429621136681508560211259115193567561496765159764209654230311159018024286124735615763024259351844484276490234521456974605457735848337393773047250402992325944912748792416374473147851883894937849052794238260075838238762867161659793985592227592809307545197549793243661180889534815274689286871191208216419920539586395844117807897666632151913148279971976742115331926185547793054844644928316318663544880573098321557675818646600534192343890841483221303168166249994383512952691780130258582436996666440095655324197909012096572944004324259465996051346738822317558861442562327841053983940089543589802950503616408997475361013704766240167852873319155166594316685154292068633692967927789559529739341988520042183021452050032053603469777233329003684920975132031298521186191332070374671664292080253468353292255812968742735355442851450714142828804820356321313504429364655307474106788556856264298091416239078123269980059871955274742775737389794107592905636788500605054724286178441020931476323125662095646361640838442704566094770184216637533615825036612294327617075459857594843224996219744980677087394686651455428364246915137134903728255009909995647693716545706506314012913605737917064584034606145776538530571678391096548985453736982533674344626485008921879275300920868214276998888262417727440365644793560832315552992333771538407226308459614342076745580077182445947002238087494363241770340183951027149968932386406031798717711337628608054680585988803701260040509089412465005711497085381628903124699627255527722634871821110016721248067142817215903500262914185762989778431937538654116264841240297070916803285380692207505835387260685002341619222010339612900048226715703301372352738666934749742213783502120108987538771260811465968654206397967974768446031238166836141203414492653082330105168759664456314367234508944849520737454466760391935123371146693807037888944845857469985731510912765286560230171671401535605886382809655577795352464859430943325323517140678424752392253520590049021022331140917696429054581091729029656309833824427755263618460628561181998181315454250069242142583218707391658764516477977370543756466575358007470922364802523593277637072060166532842617104202027077502135115783835755113857113489266448672742996065973532480437452394607317850213853632062492507400417799004857887772405247642832)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [4107749086650342979,291384330431837069465755225,51427804694204890487617830736146288108625433386696670472052314,37487135018548069375659,1355806588373983868078873846835461120859825,421299188408134225065668629348587077046411813094615524823585267383,81853548121274774400612375929374213308475308515002,204718312676459493344592554709279186621,3424281862337537760031414461871377836983546260849885416340280262663880,670534766448709624611714549365029268352208089643785931,760329427046450974317627281894323744617046528876093136,28051770955907895717544811990409941357142912904282004609234645485689773796,3451282951440244738364096920788825936965629338780446382825325582360315,14273696626683622885529263371116646995229941504,307094609675629017053273972,33059159596418252709749,224884997160327656261295990,93547479525074178317825480814593887551886334369673,3424281857114400536117912367556223457706069179724964602672585322438592,3451282951439435571737957456279564234732978030002995754511238186672127]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1257062851309111100295872651032823047590981142626016779451711134855480187885238703568798720273287254760582762586114002025736989909320459734903842129116523049207725805076349767171881447808670853314021262150516142805873221842651327910207273571608200690380459084571074648334584814609869320417484843993844137617939342241726305809146893375940451500343214592571932689023463685816529335861114359411368135272239005101623264088015624748761510873528329018875498499912732281782321615332304478363457665617789747811902766106239741263935196447795417660245031957938740024404292472968462946135501220420422632961188151538682226732534727874670240623084168405467315736652743496902857515930074274104696992007796105329294606503377246827142302832109132188430803714837772203153640118602115400587314849701579535005361174818281162768663179896524086515936617400412420509281117405021988572923943542281834076221876675177978526700090269762643584390749452263816974709395801611688192647112327230990748872520733505374929664037399589828710368960995786077797052177789248176640925746819845852941789432689639277488391885861273966077857926879845658165784640646532144693103575302136687723286715163820586984094212584639686719858853041432330252106424487725900143500540335752934766414984229193603720908961514390284570980653527528895021465760150331785879565981377824971775619795774019900423114462720860491949861207521544604038068422745134959959991651562565264545142818788368869008092385846331654959598533124702845534924833028497529299491415074994977248888934494782568350428997494571973097650875992492495581390674384835054469700685575440069766392823376556362933915082992333757424750633376331583018090516872224452957057641775480134180611110548793913195079102142858718913628466487379543649198452847281073180258180650988558266658806266067957893835008701489229906795166972043763040109385686837825975489291678312600955958594495290630101582200033569454057769430032627671047865157017112952780950064923738381271004764654292194158158960298602483055064683993217345180135433794117493442585206547026034494904406251620440457823519754995151885442382257159691246361904828374480619788558667059985470158078602981897635513055312740733283404712336133217044873639255331400955219286174690799394400479325380369447714471182534558648871063179713111267828222101234879767593006355831440408995349732429750746182877462904690325104215908742969726512955427346249475567683476371693107224771460675143161164257503701870790553329834083417139739661495806532332138842696909501462285390939841858970785037538263981644726392593618205414351141813187542637910476257888984878703537265489818818048542535056847869833617127322290799252065285868495973431566342129680717177314809423982981449521464612218901277229408876265167139695261090875762791274843586468061827319555096281191924941214896084754068161950991885065862162312949722609235500907930389177622974686070215039207697254920705228307055259837255573404138666183491917)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [204718312676478827893492979559597645848,2387033727768998828933336571950,51025775926029690148203259218422304391265738620425448830705744,31436548886215157981279,2337507670653596726175056699488,51428123584977322395711502606028695928517065442857849653043455,1248207171085227671917806529496052273163764770525094144,287133369458513521128449748148562960653,528257989264625212895852984448277226543191728174032255394111562082,10225552619152137261137724615482729241381639946450656043382,6277862084912408065087583701512597115938608327632945947003,1897367391055282880627813878291075951342108487991506049126652890376480158643397104,35340365524768655305105917380388186625604147656773542867344156901361459709,766340586537148298597020212235570370012782908868403711]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 636916404148868251175535568261709096550953191993184404223068646406125082166192162943543025626541201309183131664069160807377649405788850030478751698475955609691292662945293236045411053393500186431810945078631981862372297360998299167606798633955008404200555528444521016914226095066142796387985398218185373611228925393089578405953803507551013937820666238616939399579243326667994295592849186019582397887448828281515428455044061263449942055070344049149228793191297346809474843341821584326647619167504984935579278781900092288678125802258459423242776542629041726463062787216922564637519736872399043103427832234689443214435884442407138740731798318077199706660038050003472192882965504185354722428420814807604638070858773050539890042612537633330111244026198331488590023156683657801384667461068265767922919197597607465843745134376883090579164703088553004781589008548879530229765351686582219858051558166223037757135831202299939848465541285350954367541244487074122992180414855340527086681493243309220713598523392910743043717989462872811459705490679261885142682761187690706865095177669452982833511943016634151795230175365891687785572127207135794942314337074374013018792079482462248824920877024103087026931616474965462142575353929427482043623832459560534303409737741735923311109516596904123824422905067952748713645684518554968649257116714840687542994525169357782335497590272255838256670509008311421005833808722848209317290966685273781285825734431161884405741061974807036243409131938868869724880924095613991628047086179294409757417952786569769818215949246806315920364805569945745023872436579035759443988522057259783629472942436697189182609924943135593604453239139105708861094202588811774599364683568000964192514434894341162245941331156637254229702183895520790369699518193591723882121077256105383978078865190666002419036105692278051203384084509390197071702698723638240744265187425350997687763146432771215864755753173562094431890941083498394721782755582916066541813834546962370732913390612473721003736277163491909409056443702628806004547073232509344057048781836080733512013248467309438674808371515607241076382025663179250134784579936968829709594366375949856222136819297774404614903026794436240586482941508218096764058018172118567248819923929050455151147248507604341852853954724611871959052800663208940371848007972512892510500621946899945593427706663842154614244693164159884930539082230260788964885519247058779010958707900386107575236829786335414312275926505872468919571246505736802599490213221605322477206859901889796995038147247488580247336052306220457836440873946073986821313696255024182532553857175996643693395509761690912240118498363096913061074528208295360696501398053667149553752778255775954983777342984619477623044891957783740103361652886912586671426073081741047306935273878608077170477220721978110651987436462089502863322970244380597226223798784821885193846147710512340464045373)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1393958760278249887178221021078019966640760,3451261551041957583868438731475780100890634311265675161743027864871695,7552640919702045787658964781530517482934796002523858805522,7552640921163235192771705385036427759156296479943573054229,75533640721094802847203447072975728863329440647897395027452700,270824178611928333387080494,47410288006913465479088675108812122584167412316308922028008294,3451291178962222177768168186469538121916730452700495724165092147995630,88065197808668177099866980635711542198105403565040,11374692324958732846078160469188467371933967347,139218781210906311137775647339311240615642199499767,692833952048364116857238021935834942123814801011401597545028461567]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 69313130489870838578191522630470617609487140227050353871865026997658983847600454240439593642055882843394718861431762431098535502656267950252656404015523155048517968254387903052231008274908378662819984540536107652460613372911600362416403850072542628172126035645345203145426032318166370726329194126002835453138340441347485670047347700354241558205465064380817111529045123450645383507086252970621852786880723908684846264031678789662545832006146342248385469547131080955917026256370349424415989622935543126511398167606423352328859985713983099618410062588277382444689025566760885393258443381007748064975697628579522141367088111193558903995871286750221237434474281859315240500380468108773069194857790965161583928743594994875089296272858505450546780938937177046043187533684777509824886275488368608933831559259782314927053784054379360155379901660721588812973094309423296169959749453408105488684416503493747880882917536358917601604849692315596709439893166622131351918567931355019476399080600038645261775649765591638135442561373529963792822773844876407628657667896262076490393297817574714944262264139589466286509476185448509439916593911874514517810682764289250467658329405874819946534404955098928377126500054991175715389495084178645116266417410031288072171254901780541190113249389078010670547746311946155646038061574397992311524956792923967734679838834385374078632866241822003478103363918703513687150347494443548864042003727743900678018915763126892228893324167166036146496475936962889069439124739722364414640310036912887741061454093998058617038875797115053712989039484619840691414305386289918447328890641404067344937144830929202995311435779009281996606606433023223899873081743324164268069686286182680463663147027292039921377658053233031522375532907284099756908788885689489441146600322955534800597917108245617590284610690716912292442547146222051562229432158614524495245630542028529438358504826851272625226617316843845574079622416042995504080594888890149514158031285897896282868982821904925301855579225659260297389090207936967390840907850690844670090963166180420962646413076724006758615259493478142588213263810306175566598285376403751387468152093793508482643633631728905845088695673639234642166303315949599796642607783184707968871702168000548490513744954213561605834814872776620120028974163212343131085245673477368810034656528285542240243070808335410996954061123899834613532571085006663160760388276832820523217000311042839642395760938747404182166506403969214130888550217697090083268030367755300089901021734102929575799115877606508292234004299851119766018874055879240324735342040278360319280452823140967998347702239621465977380395465562988849345667080149215851550649623130284253099600506728689339751637664171570129002984674715733308828201284824345453010046055235056485491161533728233777504251566119405608860138651091099199975163083996372910637110574745069)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [37783526016212301489367,170161387127405333307216085940023076056,2535592584787088897419703755993,766334007594062246197727780582700492570156786815083738,152369039439114706044654116160754972966050112677111,921953237446683983492639817489986156980167635290498296,232138552528357799176185081,36749967916137334842618,272037974948632716422620411,272037974534283957713118460,20771653705709708188312407660307709,301054999191141112865400062,1257898213499882300444222694656,10304702149267915897954249730958593,10385831787685474004658636735685891,7302192384999163925776390898787588,11419337386788614214197956812108403332202374405,7493747368076821949682910582361219975742694663,83086648671663730686843616574586758408,124235132778921410630245824107710448027714759894282,502896872974625385773728737751551676124745500197070091,1125538955943208975303224281994992502348034689881810188,1556464594883610314681986698680068394062411739241521284994611929832013204557088696900096501005,2466261898843615275038140540175,37635591797640520967440,302264220266747311642551571,3763488853160777663870545044756,28272896440117972497824183318808534231042211968036053920075369922033886647,30507259808879660182792385323640251,75533640978542705362179733591551182680596087556770921286772161,30992789678531565930450872033977794,38483182620876770329972055747877814921805396197470193477283322209240712504050082653360417826839696992746699957759]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 148379701890232415807385467185466300469779328948234912580898878973611687606887031713817696227855232821486569235531202843386691380163661571019145678274294595663734756862975776801255058106530027501005485353369706116195233591456853280542567824278256851608520003726135410472728019311135020208679458373714826401197262864898947690440734950218840253893708239805669723430894376827108032092750409973284005298901305180517734704923978879617401987394971785811561925525002607803577912008194026654916818875452729938176796682310174922101210013350913038711216723479465383041331707807074444766347831611274294967052163030063923507266784390865713588027896505189188538729753586848612441635359302284887408859216362380330432030926055909273864943498259552421070142584300527756191542492793624683028066023952346064527163430560677526893432094748708152699681574549911178926893903205385045043292252415211954919923354720372628200233842674196431414727743694740566902130903994295656998447570965398463185084104120219484791251402354633210324478973284029768367715154651509400899826391910674085060563167511933339298152239364252537376645796873250221009572152699214344335315363208003396933439296769666859578921777544017234411816190573086389832497631353849561303510628740712756118853847182074038120717236007001037494599469126358639293086294971916185180141279235573083481430645553445438846448342090242827834960841896623769962695176133808171668389973800452318581506656600353689713502648107950067796185235900197090441802695310207576869068860515776978058269110934194980368325244910534073111537203595969256603226076968468682143492794554736076929898602052916687894413295338555068959558165087741579675025314806069702588419991734972054632894397042322441006323295530451370125473370110531954430482996984243462359248641534592734704361760725241547078890514212356209126378553032192732600066863057950336433300182282016740596465308400753083119372833359255143956946424512556577428369198831864198841980810911792696861773666755750984083745080903450486087293179041221527145586260206746598959573891302755645400201425386230504848299621276722480598074498454940574344504060245511198901653110186507444912490857288518236580953968203398187423188535248549391244838648993332818206528151427258129903777042700637346087745815185902250885700383612396535209187081654870159894911235597855964725351201249381953344993835074515101383659114724429351180412495215404837148019786423705462923077427359442536763238803626717797142091261115247774959589617919089814449823409192164383751563678706851914380357622267425994399303917222990612577407985675675686968436298074866427185029874298796900966097442066835543904752035863193277438788984410018166201944255870970118438529636478123343907473076256074870327179867523899894477248605225520271424606107057909578623712454373803919810359275345315941542378460411700321148993540267297930319399069242836962006951783928995292582388590673413960478115983927463596019331922426561351329517165)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [297428074212398826846365632,421300191665526045602685238805218565469825570133071127299690342338,421297580391204124743487483116818511080596471553206230261332977607,20122497724708304138037915028826060,28272896385815719430889018090340112707603350666479250522771018642122614771,309522645413041554175535093,4314011115606746800372984891660304349252829870561481210803676557617145,21614474125953678968534223018857836362706787917974048931019039504325980684662551554047]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 55299174815640538246368791454063684874099710330693863471176304938370537113621783670966636612520034626112350872732394547066359387836599451186036712741518554049076840575006794322817047983016422252374223555938498244509223986466823786390830782173004840069449113971154645077652965607597793130596431557858873172455667543659454875554354232188748649503021862815144586442503985971146876815039311702719340583408822280981620857772566655864212206516424026098378931465097793346777729211658832820165675614816601629464923082316355664452518728240353448198672301138244467631319318279757196915728600115568700023446567082025211590683951833111035566220016279995539847245515831945166217375428159024222244659676523417265636154487278099419334815621484151812767325391585786676551186057472738477106297383524480764932366264028161312165682757837440883292942576971225734168371762686897939063492035971626038038466620494549721863058839864771254333316769622395278286876476441122886387137205239592809207489955578701628871986140946772755037036309934992185138865190295885876047127227678594503831860920454555917748432015658888191332699234350831207118849206048792446055588223103045345383483529807367486014767532595347019731651606786800109461845016169756598265464739042444350967600955194498639876098379402015275883799344913153603403602740276952766905753457783367773799971028524743516436404564928564961159571334848327345578306859438654309887097585692826513846266559621287471702073492174651872149607915090295664611223570241934884569869524439256760540094240300040912375330031247280361636338929534379709504519091430755385782652065303689691635051288202535214581210269845103872286790625658991455890147286028275962815012378577849898190825165830088623318801295552260464114904260160594725861449305351470945782980250754419973321815636740347730406236982804881669061245466594303692710876983971865232645273509937100097261383916524314378020822989416269065489307912470709982145537111832407275359859939885412585309580599653939360357604216129969541123248436041554104905103644482232680197239943500189848121579662386836955209062912653638244263714709113476975759462514668176840917272911021096187172326635619469781050254076724785844293173503241942625275039263470297148307573944708583606095627994317741607382274262100733030924912156100092956412077319548884537643267503409636284400300691319955203730283471267964593645750391520599819437359452078412060122196837262664539897435394698480416273581405539817069555347561452520847045614378624641808405486109857615846236418543959551140186351124597145857164330199355098241690081685851600567608865573579842905006201299879520074788136396283486741300850496227206123625341230247239516022126363429090271068066657829843114999105107916526764808589370654123468110633114717451387250727811426155836035441946574615527056007946039723536)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3723878398533872721526152505457,309522645683363088960825466,307104349844871049873991806,2377115707429276911177456429183,309522645683385077314594947,85080734143383199721626390246577940613,308310325320554328553400455,3109856503562993133414639052940,680607938782371800951978289745087764768909,11419027014705997698393054593173994472708778166,369446644590780,305886126866304838099282109,286549217377131292467144894,19148337890964675408824519141632191,291377246143471823606786240,276868808088453382615083201,291386101679556090804840642,291377246269623190708037827,291386101247210526577273028,291386101787642481861732549,305886126866304838099282118,203122709346136952289896647,284123396131972642269046984,305886126866304838099282121,203122709418212138513869002,247854588057431904418539723,305886126866304838099282124,276868808088519353312749773,149555999710235486053937102767277746388,4050742922985383579820468283605,2268127411224274621349735180502,2525681811507373230873046690007,19554471353113633391394306200447192,170160738060650326441935155256257423577,156867484368849013069857356745461213402,13630888574881387629948059094624482,13630789516704225927292148277979363,493266528664461552213305572,473923715550627485418006757,470296938091783597893888230,489639751205617664689187047,493266528736527943417997544,484804047999225539195054313,475132641442308505797404907,1747801902043417616979042687975079631890669,2270475617633979093232008626146389154605295,9612937585881814501907884798376034389366322904086359189745,111665293969911143559262611762645838067,1125487801601826444265025146202155021728800568138541301,7493747368075767234672960195606130459246078199,111665537477668631150650133732850968825,13738173804382741205284590113487606550021056763,111665456209411159274407334344532437245,16771837412464752425301436811286670034275707135,111664239264854285348659116995899566336,914764083017061426386568851604257792567554,61388733837823510565617931183775929344444240275716,61388778450205602554492560649246440999398040119558,111665293811454818530733936573678594312,2416734624242149630103517407498,407432794354815809515301131,17201355312358725054267342055549196,111664239245047244425017193807754832142,170161387127454904431178875342951819560,2535609513290716693142194071873,2535592584787070889605378648387,2139382857244862179753859852746,6277847119133679096921380430736900377190255709996824406488,148888627304638136134987141152580577753,2466261898843615275029819042269,2387027691404276312182170593758,37634672962161467304415,276876482852898336198142432,301058836402119036642306529,25962752021863399948954746429090274,301058836456188620181383651,30505942512520507894598563736070628,83085918386032233683047832667863656933,3763488853161065929439658781159,61388778450205602311549302610643403261761012345321,309521759861331986184186346,3801447146244123116,3783299521305122719464814520814,20771604168764290551527236701268465,170161792696418813031591399460154124788,33945864616756353706487,36750364191111018457593,36454369571818324634107,282920816586794547373419005,309521760077504773130824190,3050435381382128947448821459455]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 453436191818230804902973568145507058151368927953567068036558972624391847717690497399635692440038139718651574915639185225896282765083293043639811137176661599067614444976629483396707235940118414927303074434443245574864963670762215343614231564756492552250249967990899232548382776098579924590951738264547862838875577593683439148792935728131415971189700163966609563750232004430227473499710664518455760124717775105020156455361433022333255233194118093286671581115135870225326201610159311294859365960713468898617069846630855587912642307480146274355655802076515739592972838285003118120753851733985317799935568573899946150009361518315648801919893392807325368692527661172211760257550360065229141992060614587147376511421045530438199920240871858709655542795475742198070086747418761486611548369096752326736704591486152401940116099453903087089255027453066886849267045758360425659467680469995822895702730686581927736782752342053255825498939194673294701029622930425465655173028060876967671396838099343269175251034741514196010005196571663263838370737245625854188611003741368795392738207140657236692446989405538622683624668239486843418827066591098853953926013582312416541955463217257767090064752382160201077890502348463347899622816964030371769273980348359193099816856952844843558626970177974472200473580254015337556130523353769070073823053394703974487379584208133002994315666802606045398291622629134288927357242782720801295447531165262554260912627808704964104397703060241199029326940959028494209057719402457794648528192509359525343590247437940934108473666740400586442504163393124301049916571754781709116475766141253555023290439544512739058885204885064195277392537207468138790155327093087430662763194256351875852947980579937248739423640100516082125840605432726365170880040317317455814426301205986310655643384687535917193699702496081791112613887575712700913601607201846438305766247832036099403347167195452296567758081306747776650642511811057854606407427531975741694166274270977173806891592820736155367743243293101677356556492808621819369553370524324603095225526029883788772701323635469219847314631563574760984357904550620716297495217240124724722830359380714117230091036609284835813990881226894734096633786338271960825163412855732255804430100339680506249820398223826598780303275333825647370878701069768171333111108244198516950150574096579259750493655466012165790884567172836985700025776313435527402053014881703489067738495234226751522388733843997007464308392500034529893721291779177291200126964085883481001408442557228119552112635977199109472993950815315191874072504406253234525391583719684105542658072326425268864002771222430826914611588959989228283416737785790699100533876565947696164241698551009893023890554069849439369270122160844260501651113562628292837887214858111983542003490779805676246476377825751201991500849597661781814265343858648927801927699276324746673859429784437556739160784868599626947558196199130591760899990556056646711318475499733032735588051434251853939762512041582171977751023840885079146146756469840552221264988106388338347840935354485656955336045964128076062903918961316835486857985685084093576972057583408115987299932145757232537076005653405900346352354706750616471259825025689424339435375489274915418316475027674199432574400138746804160647541423871973587831282667912220770397304932233959451201281604496205024316)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [34536232493505190308352,7493747368075767204958772032486221415399270929,301056917940763953852590625,301056475002632243613280802,2278081712621916160096487090733,309522645683349901532932656,282921849910707452722293298,297423793991242603572079155,170161873994417072833907209801005541942,3050424504739119251528302045753,203123447504174285474507325,2416734624242149627904492612170,6277847101230150218811080395697743084226330938402411915851,170161387176932604660361314880172862194,76534544089014533186448514584782549412085209761008377706064700,3763492480381408793662777600830,15335165641597249545766180576045887,4119728190254740628062283557252616779259943078371171216216,308312834077754950122187610,11419370059213562121755787249443218780725717858,170161387176978552846058154226431044451,132938216032259358608152706859912145766,1257898213499882221279117060967,252695751986476219209362282,2367224277700580879266473061227,281713662087026933195385708,20771544757314843635122287049714541,20771544757311301860260134815804270,214004665108158515852356463,286549216710475402314001264,214005698540157809305332593,301056917940662783750450034,308311357329288577345137523,308311358410152487914056564,766338758946249090282930756573830944738586089951079285,272039155396120644710312822,288967659384228521813748599,20690395310649797015925541368507256,20771713111114525105717535629912953,210377887072750523273980794,170160494651914735397178521224893180795,20771713134077916779753189122780028,2218655755032849376381345475453,1742361375101885261485782379882252998781824,170159439798244619835272414693069958017,170160494651914736430610593104367201154,286547593396996915873459075,304674101291027532464008068,2367224278143302737035502300037,3451189148238760115434553547597565263968249203298988317775140783664006,301056917670446806108220295,1393966070626449728893289681509158172765064,170161873746816970995601926929207536521,170161387176995477807532693064179264396,2060125676673878196547737529229,7493741923562440254592032615207009428498328464,1355841817297387687451154293408890480765850,11419027014705997698393054296152572056086457243,3451287879114874723165112943286619762556198351615812233758026644073397,1897311299071433049008715816285574201857161378700408547033542702039605354464947160,231612008904368568173925214055661478665096207535599819924932219918710377327615]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 825871180746564960686549317826858434907228824729025079665453998067513161766976700495571603132771573518242250389229846503154067228081030229779628482552479225312767028835983847966421680230533521543800393060151810281626525845476626107120912394718890183062679738778157890710881200576530624353746049749357750854706685681389468380453165263242494254109259820650648637154557514386800895212815640172363022697781681287976549141938290806232229696038077861699040446649907123314459295573492799265492865647671435859548303905556229794537669434392907378170977793562963255668242543079264098659967855201307718303362113957553771054544399123362726554048616779000841769759448785890560518350238046636440967290545897217170608569888241347250574156623678565990672979024114667125437175512332845722665305996626372334205075529487331327326153750220324273290880281611138789294605336949669166848343285972889976229012771495431437020476904473553711846178993310511126269530457319322203025958668447156521640025185696414010711797162904249081682900074723935948096219115801176668185104571252945844218407041571689600506646308738856238146624809557843903597441779179699331005857017428046168191400030946117064438256948969320359460859420128591430084313807601421082716356475639619493806680407929431260089118113417733746991297336807144320080890292606850761649988488851107393752030185274026686003543307486974264755041491274314910267468632994168428772915371372984947980542231736544409269491761918139594733700285789415980406430211650671642753034373542464004124645217050977396327949043624917397032415310850832847896381230916893815062700845212800317366770491856256271985226973495257023543136635150486643523920403733452822206863861937795248487373489439523951894250777384039345428215554550784575017601051335618732800223048198391736173513412362997091368865006109547384819568573870126261694415429786566358066577399237653923216092992416144928130526251271232176010524577787552225604047443627473173580953940564229930424389364447197083897543920909326900657785890173444130407486334656008452422303721536135036731664997687377023289622599018330490172363488306152552624352716629307186766389250514547403122619711420764472822177248555013335500282435752045476350616572006324355821406759957147808070304686986153406558470244639101657314568617719938277418620252492458815224125417538105423641584851443824994890549877492529635454539575131736791496683333740386476434991151339980102497658402226498570358321474545900647066297182981567554281830292106057096437072411976975855852726031418595538358093640232668463872445840122799384490117118828809717620658329370923831071412641364828052032098978818791608930638792785680318893042893298848218287041845997626004302864482141070177647544496243774219255597456670029293277079825376817383930012929808328893808294341401301593425574575971074366158815062258839882125885461558089359391207000849848889571882881110584057854705188016854356584331205873337619983084205090144065565335941237146193780742474243062258585541406951056014640042761642954283160951820974329009019873715686154368921896337371667942802156662030724022127685749621663614524099667234639738839051105135430071283988816661882870)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [502905641984688963877002289896702949987432577534766125,51426725808363558581986331156649321430369677683994687521467440,2357290526124168016922218376242,1393952113489105085334825085081494171692083,11419370059878419667021023551340962974396591163,231612340970130406380116734075138799629078307231275899511494034866299708124231,1393966071843473553828856822230682791324781,51428197013063352155165567149022525952593336328620267330088047,20771653708127116943552111371889777,224884996043430544452594802,139589106786703696847567753974635011723571139423353,224884996043426149896039564,93544669304471533145235900795853100016699025140878,162184396411400131172882752042886769808,93547167004269316272763957776646119648826070674800,6277676490278754709715128315020667910992299887584804613517,766340584351430235260859647633541022779676943961042403,8544987155879992710799043234311651174482512919428397735316921528027824951957750616939600471371263]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1353263636708661545805148126235447690495143534197191444966730969638755986825594060343146715454049716413508340208903296926192886383463072331040288194871725613846744481335422967605395491667175494583490035420144028837869216263864459838958937862403343871559880977070350078007010695454898614953089128730291186304125059270807994549329811762252091384189048593307803813418533249555293990537449834538833450745986012544831193606913752251293712856969725867171676727172317616773229748188836606374292463588743941423122435488027079965533227872623394517424992350052694261469233739708807543593127727343485456374907079048211570797135493771087548486988328416200378407918310517295171950446970299289945404503035717057318974036367089866542797703840474746908656698389036322949687984060228085985022931516374559169007228767919210447897901776336090558297519316140554834823601394424641864640321493775020419248750622384978057717656948098133183634952968538218373309906011122123559961888709954501816992195854342573586310579164310560058175447838856863619503741526596397802168019767829409200601100698842298616225309429620904967190983552025386229618731803323833376800754507670530437769805602148468990307370335159421393893744758642125336634520169604551526084393822161650715050523852581000205111686137738217843778350803275402157364167760009953209562404235681936424622334971468877050838498156046399720238447870791112438066909114235641608200416999100686337423923786085545976408054131883513678167925946357256313895842421787467199055577730154334763054612561254896051957115058742569522980912690929915144928100056442178311803624548117059775613614758307333298408892648812474673159020586121606121745725696687259881211178476912108255978060890644137667615186703660987734995742185781511720338782635385434894439313852812316830246419798563595000876300406187853810945451243944522328516175472773331891537539518184699017370754438843362411032331109252860699294321324067264870569074600497170863786789238954067606637828695105266438170662937050288283152469054569202183977757433313122586075229058381481192777628161115814971856733492512626850652323504322050960950852537072624442217534362766842208188818326614497038451936073516255388920583645815175855940101010789862048462446375352637298194830792126017593705699696944843432965934416764327569735176269816794583910036445096576363557425505396092378435927413185180821495022776755351364235093454750194766886527628934476265660175912082906019438260393191494760793138920245257569937848883637455967938441535152686101569260590246847633975428515102256258743079890862436016208093884940776321904691453520332391686995428272333661433254722367183298297867396427716539912185505872741798148039110106494113852403142141737990385360673162856301854194610167722197930877397079500183306101341274036337019403671463678182924966825786771766005483444704551630538665545659814691140789304545014493025)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1393924196131103234667120885760812018577220]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 325 s15 11776 (Replay.Compact.unpack 325 11776 8575160038452099068117622772477690676698501544992936877769163152492484080827382122434697246908297394883372249280519607385967597910870014533140091532852277062675674061444235698864875012909694803307424366399478884620745773090909882965537208571486213342195001042719733164200845390361119264143131255881244215398416853657221749701911005922183978847919930371071112370652428727663779540676190772643355573661230974737602841563458752192485052217270532082412226147522917942071922716237774146378593853512799309911887344723651167958026291852930176813701583443680857051850926816421353319040921180229261813811455221428507915596763126375166890283123829497254159632915372578849667774103267582567121101633278368292429134520361648565304660278957906430632451212210809047609229035223273901159028282817271262466337482695536815977104710339199649338897163968543899103182223266204003684419872122379629772535390505327756902304688550079909708235154608277430631235911403979879846691406301418899625444001585749227627066024247501352877067412092065507384585188685459737969837702157651982191134469065234994865447738263098259474700742023762688154288835541844867412163947161803570207835956779320204622434387736060434998729821825717767092000268368368610718800971870884199631927428849041543280256268575777112735040007556020919060846496199654274357547216575204382215342822484830680721454455882786616585132620519793405245409543872194504007649697273633065018936224927028623533028768621504895059510454830992864980305844797304060121505190173719683961371409996325107914700372036473655892991764922411705013765882549408387791190827112726411836526097062151038280572547693431442732202462126393681364611678080190504163040070040310657505564403045201639713410770058994011951431095810738870680007126595125)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430743064514267374571764558677622788798251280534999062806528 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))) 12100
  rw [show get s16 12100 = 115792089237316195430743064514267374571764558677622788798251280534999062806528 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have bit6 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195430743064514267374571764558677622788798251280534999062806528 : Nat).testBit i → i=40 ∨ i=44 ∨ i=53 ∨ i=157 ∨ i=168 ∨ i=183 ∨ i=186 ∨ i=189 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430743064514267374571764558677622788798251280534999062806528 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430743064514267374571764558677622788798251280534999062806528 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430743064514267374571764558677622788798251280534999062806528 : Nat).testBit i.val → i.val=40 ∨ i.val=44 ∨ i.val=53 ∨ i.val=157 ∨ i.val=168 ∨ i.val=183 ∨ i.val=186 ∨ i.val=189 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
