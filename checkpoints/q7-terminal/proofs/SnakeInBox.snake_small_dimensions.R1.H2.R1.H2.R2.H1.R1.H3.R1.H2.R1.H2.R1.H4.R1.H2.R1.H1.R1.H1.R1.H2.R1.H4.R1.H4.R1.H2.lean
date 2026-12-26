import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 738238467) (leaf 1275125763)) (.fork (leaf 2348867587) (leaf 1275158531)))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))))) (.fork (.fork (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (leaf 20342374440963)))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 7231862348606289805445))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1105927) (.fork (leaf 39033266823171) (leaf 39033669476355))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315)))) (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 40133852274697))) (.fork (.fork (leaf 79791760605869319544422404) (leaf 92918464454789)) (.fork (leaf 92919001325701) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 110512261243017) (.fork (leaf 7379382255801213173892) (leaf 1138699))) (.fork (.fork (leaf 41232558546947) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610027925635)))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 24740152582149))) (.fork (.fork (leaf 42334217707533) (leaf 86321394720901)) (.fork (leaf 112710479126669) (leaf 112711552966797))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7527046280383705464964) (.fork (leaf 25840603766799) (leaf 7600770206283894702214))) (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)))) (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 6493974569610265067656)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (.fork (leaf 1204243) (leaf 12645793161219)) (.fork (leaf 82814444134824463330082835) (leaf 116008477155459))))) (.fork (.fork (.fork (leaf 116008611373187) (.fork (leaf 116008879808643) (leaf 7748434236364146507923))) (.fork (.fork (leaf 1220629) (leaf 29138736029715)) (.fork (leaf 29139004465171) (leaf 46732801122323)))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 29139004465157) (leaf 46732801122309))) (.fork (.fork (leaf 83418980732527781374738436) (leaf 86321931657363)) (.fork (leaf 117108257235091) (leaf 117108525670547))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 86321931657349) (.fork (leaf 117108525703317) (leaf 117108257235077))) (.fork (.fork (leaf 117108525670533) (leaf 7822230218758660702340)) (.fork (leaf 1237015) (leaf 30238650343447)))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 30238650327059)) (.fork (leaf 47832447049751) (leaf 118207768879251))) (.fork (.fork (leaf 7896026202252887867526) (leaf 7896026205551422750854)) (.fork (leaf 1253401) (leaf 84628054144109948558278664))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)))) (.fork (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 50029859659795) (leaf 102815008792731))) (.fork (.fork (leaf 120407194837147) (leaf 102814874558611)) (.fork (leaf 120409073885339) (leaf 102815008776339))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 120409073901723) (.fork (leaf 1286173) (leaf 88521223397525))) (.fork (.fork (leaf 103914654638235) (leaf 121506840682651)) (.fork (leaf 6936696433977169445004) (leaf 8117414157133615939732)))) (.fork (.fork (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316)) (.fork (leaf 8117414157133615890572) (leaf 1302559))) (.fork (.fork (leaf 18144022454295) (leaf 86440483642843358226989070)) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582))))) (.fork (.fork (.fork (leaf 122606352326811) (.fork (leaf 122606218076303) (leaf 7010483411371519295630))) (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 1318945) (leaf 18144022437905)))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 53328528744465) (leaf 106113677910173))) (.fork (.fork (leaf 123705863954589) (leaf 106113677910169)) (.fork (leaf 106113677910161) (leaf 123708011454623))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 123708011454621))) (.fork (.fork (leaf 106113677861009) (leaf 123705863905425)) (.fork (leaf 123708011454617) (leaf 123708011454609)))) (.fork (.fork (.fork (leaf 21442960056323) (leaf 23642117529603)) (.fork (leaf 87650737709102135901454371) (leaf 91820295217283))) (.fork (.fork (leaf 94019318472835) (leaf 98417767637123)) (.fork (leaf 8338730055520019054755) (leaf 1351717))))) (.fork (.fork (.fork (leaf 29140078338083) (.fork (leaf 55528357404707) (leaf 55528894275619))) (.fork (.fork (leaf 29140078370853) (leaf 29140078338053)) (.fork (leaf 55528894341157) (leaf 55528894275589)))) (.fork (.fork (.fork (leaf 125905424130211) (leaf 125905692598437)) (.fork (leaf 125905424130181) (leaf 8412526040113556504708))) (.fork (.fork (leaf 1368103) (leaf 30239724199971)) (.fork (leaf 56628540203047) (leaf 88859811084653856798556166))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96218610196643) (.fork (leaf 127004935774371) (leaf 127005338443943))) (.fork (.fork (leaf 8486322024707295297670) (leaf 1384489)) (.fork (leaf 101716705222823) (leaf 101716705222821)))) (.fork (.fork (.fork (leaf 97318121808009) (leaf 128105521225897)) (.fork (leaf 128104984289417) (leaf 128105521160329))) (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208))))) (.fork (.fork (.fork (leaf 8560118009301034123400) (.fork (leaf 8560118009301034107016) (leaf 1400875))) (.fork (.fork (leaf 25841543503907) (leaf 58827026571307)) (.fork (leaf 102816082665643) (leaf 129205167038635)))) (.fork (.fork (.fork (leaf 102816082649251) (leaf 129205167055019)) (.fork (leaf 129205167022243) (leaf 8633859947400709554314))) (.fork (.fork (leaf 1417261) (leaf 24741897609229)) (.fork (leaf 33538393350181) (leaf 90671650296583557193433100))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 97318390292645) (leaf 130303739125901)))) (.fork (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169870))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 131403519221931)) (.fork (leaf 131403519221903) (leaf 8781505959783715651750))))) (.fork (.fork (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (leaf 1450033))) (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 62125695688721) (leaf 62125695672337)))) (.fork (.fork (.fork (leaf 106114751783081) (leaf 132503030849705)) (.fork (leaf 106114751783057) (leaf 132504104607919))) (.fork (.fork (leaf 106114751766697) (leaf 132504104607917)) (.fork (leaf 106114751733905) (leaf 132504104607913))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132503030800529) (.fork (leaf 132504104607889) (leaf 1466419))) (.fork (.fork (leaf 63225610018867) (leaf 63225475784739)) (.fork (leaf 63225475784723) (leaf 63225610002467)))) (.fork (.fork (.fork (leaf 63225610002451) (leaf 133603213598883)) (.fork (leaf 133603213598867) (leaf 31339638464533))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 93694038668630720082395158))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 1515577)) (.fork (leaf 31339772813337) (leaf 66524279136309))) (.fork (.fork (leaf 66524279136281) (leaf 66524279119897)) (.fork (leaf 106115288604825) (leaf 136902151184553))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136902151184537) (.fork (leaf 136901614182553) (leaf 103916399583387))) (.fork (.fork (leaf 105015911211163) (leaf 102816351084699)) (.fork (leaf 138001260044443) (leaf 7010609527555859234970)))) (.fork (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))) (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 33538661785629) (leaf 68723570810925))))) (.fork (.fork (.fork (leaf 68723570745373) (.fork (leaf 106115557187741) (leaf 139101174472891))) (.fork (.fork (leaf 139100906021021) (leaf 106115557073053)) (.fork (leaf 139101174472861) (leaf 1564735)))) (.fork (.fork (.fork (leaf 34638307647519) (leaf 106115691405487)) (.fork (leaf 106115691405471) (leaf 140200686117051))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (leaf 105015911243935))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140200551866543) (.fork (leaf 140200551866527) (leaf 140200551768223))) (.fork (.fork (leaf 106115691323553) (leaf 106115557105825)) (.fork (leaf 106115288670369) (leaf 7121298999747529801888)))) (.fork (.fork (.fork (leaf 9445602264933595545776) (leaf 9445602264933595545760)) (.fork (leaf 9445602264933595480224) (leaf 9445602264933327044768))) (.fork (.fork (leaf 9445602263833815416992) (leaf 55531042054213)) (.fork (leaf 55531042086981) (leaf 55531042021381))))) (.fork (.fork (.fork (leaf 97926090784102505085681668) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 125907840311429)))) (.fork (.fork (.fork (leaf 125908377182341) (leaf 8412670172896167502018)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 4899528711) (leaf 5839052807))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6912794631) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551))) (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 15503909063) (leaf 14430036103)))) (.fork (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 48933703852103) (leaf 57729796874311))) (.fork (.fork (leaf 57730333745223) (leaf 57729259986953)) (.fork (leaf 114912455614661) (leaf 119310502125765))))) (.fork (.fork (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107132035271) (leaf 114912455614601))) (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 74) (leaf 202)))) (.fork (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1679437) (.fork (leaf 51132458688581) (leaf 51132458688525))) (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 130306155323595) (leaf 114912724082829)))) (.fork (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (leaf 130306960629963))) (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 44535523139655) (leaf 52232104534087))))) (.fork (.fork (.fork (leaf 61028197556295) (.fork (leaf 122609439695047) (leaf 131405532717255))) (.fork (.fork (leaf 1712209) (leaf 62128917192777)) (.fork (leaf 62127843385361) (leaf 62128917192721)))) (.fork (.fork (.fork (leaf 132506252353741) (leaf 132506252353737)) (.fork (leaf 132506252353681) (leaf 8855446076609906966728))) (.fork (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072)) (.fork (leaf 1728595) (leaf 63227757764691))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63228026200147) (.fork (leaf 63227623530515) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605092909203) (leaf 133605361344659)))) (.fork (.fork (.fork (leaf 1744981) (leaf 46734814781461)) (.fork (leaf 51133264076821) (leaf 48933972254741))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510599237829) (leaf 8117540287063797563540))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)))) (.fork (.fork (.fork (leaf 1761367) (leaf 103367511432038939215151126)) (.fork (leaf 122610110881991) (leaf 119311441649815))) (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 135804116066455) (leaf 9076798002144061571222))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 66526426882133))) (.fork (.fork (leaf 66526963769431) (leaf 66526426882073)) (.fork (leaf 66526963769429) (leaf 53332287332377)))) (.fork (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526963769417) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 123709622509781)) (.fork (leaf 136903762043093) (leaf 119311441764505))))) (.fork (.fork (.fork (leaf 136904298930391) (.fork (leaf 136903762043033) (leaf 123709622493385))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136904298930377)))) (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 8265118743802991411352) (leaf 9150593986187843141784))) (.fork (.fork (leaf 52232909840411) (leaf 104576584825608357357961242)) (.fork (leaf 122610379350219) (leaf 121510733373595))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122610245001371) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (.fork (leaf 68725987057755) (leaf 68725718605909)) (.fork (leaf 68725718605853) (leaf 68725987057749)))) (.fork (.fork (.fork (leaf 68725987057741) (leaf 68725987057693)) (.fork (leaf 68725718556749) (leaf 68725718491165))) (.fork (.fork (leaf 105180088500219139439820828) (leaf 139103322218715)) (.fork (leaf 123709890977949) (leaf 139103053766869))))) (.fork (.fork (.fork (.fork (leaf 121510733455517) (leaf 139103053766813)) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (leaf 139103053717709)))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 139103053652125) (leaf 9298167940976811344076))) (.fork (.fork (leaf 1826911) (leaf 53332690034719)) (.fork (leaf 53332690001951) (leaf 140202833862875))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140202833862871) (.fork (leaf 140202833862815) (leaf 140202699612375))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 8265145767599913156766) (leaf 9371950412022486253726)))) (.fork (.fork (.fork (leaf 1843297) (leaf 106390194929471084095537232)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 123710025212121) (leaf 123710025212065))))) (.fork (.fork (.fork (leaf 123709622460577) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304))) (.fork (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)) (.fork (leaf 63228831637603) (leaf 63229100073059)))) (.fork (.fork (.fork (leaf 63228697403427) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (.fork (leaf 1876069) (leaf 57731139018789)) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 107598678076771388835266596) (.fork (leaf 107598678076773038304034852) (leaf 9003074085041039229124))) (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)))) (.fork (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 57731273252903) (leaf 108203214782563847118798886))) (.fork (.fork (leaf 131407277777095) (leaf 135805726941383)) (.fork (leaf 131407143297191) (leaf 9076870068535266394278))))) (.fork (.fork (.fork (leaf 1908841) (.fork (leaf 62129454243941) (leaf 66527500755045))) (.fork (.fork (leaf 66528037642343) (leaf 66528037642341)) (.fork (leaf 62129454227529) (leaf 66527500738633)))) (.fork (.fork (.fork (leaf 66527500738601) (leaf 66528037642313)) (.fork (leaf 108807456308923179341512744) (leaf 132506789404901))) (.fork (.fork (leaf 136904835916005) (leaf 128108608659625)) (.fork (leaf 132506789404841) (leaf 136904835915945))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136904835899593))) (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136905372803241) (leaf 132506789159081)))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 9150666052579048063176)) (.fork (leaf 67627146371115) (leaf 131407546245323))) (.fork (.fork (leaf 138004616011979) (leaf 130307900137643)) (.fork (leaf 138004750229707) (leaf 131407411765419))))) (.fork (.fork (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 68727060930667))) (.fork (.fork (leaf 68726792478821) (leaf 68726792478765)) (.fork (leaf 68727060930661) (leaf 62129722662957)))) (.fork (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 68726792429645) (leaf 68726792429613))) (.fork (.fork (leaf 68726792233005) (leaf 132507057873125)) (.fork (leaf 139104396091627) (leaf 132507057873069))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104127639781) (.fork (leaf 139104127639725) (leaf 139104396091621))) (.fork (.fork (leaf 132507057823949) (leaf 139104396091597)) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (.fork (leaf 139104127590605) (leaf 139104127393965)) (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356))) (.fork (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)) (.fork (leaf 9298240007367613317292) (leaf 1957999))))) (.fork (.fork (.fork (.fork (leaf 62129856897071) (leaf 110621361574202983892762670)) (.fork (leaf 140203907735787) (leaf 132507192090799))) (.fork (.fork (leaf 140203907735783) (leaf 140203907735727)) (.fork (leaf 140203773485287) (leaf 140203773485231)))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 8855513644349823500462)) (.fork (leaf 9372022478413690945710) (leaf 1974385))) (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 132507192107241))) (.fork (.fork (leaf 132507192107217) (leaf 9445818464107210014896)) (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)))) (.fork (.fork (.fork (leaf 9445818463007429755056) (leaf 114)) (.fork (leaf 242) (leaf 7986913395))) (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679251) (leaf 7852679219))))) (.fork (.fork (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403)))) (.fork (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699)))) (.fork (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 66528306159669))))) (.fork (.fork (.fork (leaf 68727329415253) (.fork (leaf 68727329415221) (leaf 64329148571733))) (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104933028083) (leaf 136905641320677)))) (.fork (.fork (.fork (leaf 136905641320661) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 134706483732693))) (.fork (.fork (leaf 2023543) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 66528440377399))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 65428660215863) (.fork (leaf 65428660084791) (leaf 140204444672243))) (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 140204310421735) (leaf 140204310421719)))) (.fork (.fork (.fork (leaf 2039929) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 9445854497302812360920))))) (.fork (.fork (.fork (leaf 9445854497302812360888) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560))) (.fork (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)) (.fork (leaf 2056315) (leaf 68727732068459)))) (.fork (.fork (.fork (leaf 68727732068443) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 140204578857147))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 2072701))) (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 139104664527069)) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196))) (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884))))) (.fork (.fork (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318))) (.fork (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)) (.fork (leaf 70926889590897) (leaf 70926889590881)))) (.fork (.fork (.fork (leaf 70926889525345) (leaf 70926621089889)) (.fork (leaf 3162371) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3285391) (.fork (leaf 3293443) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023)))) (.fork (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3383707) (leaf 3178761))) (.fork (.fork (leaf 3375377) (leaf 3408145)) (.fork (leaf 3440913) (leaf 3457297))))) (.fork (.fork (.fork (leaf 3358995) (.fork (leaf 3178773) (leaf 3277077))) (.fork (.fork (leaf 3326229) (leaf 3375385)) (.fork (leaf 3408153) (leaf 3490073)))) (.fork (.fork (.fork (leaf 3522841) (leaf 3359007)) (.fork (leaf 3440927) (leaf 3490079))) (.fork (.fork (leaf 3522847) (leaf 3359011)) (.fork (leaf 3211559) (leaf 3391789))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3440941) (.fork (leaf 3457325) (leaf 3522861))) (.fork (.fork (leaf 3359023) (leaf 3440943)) (.fork (leaf 3457327) (leaf 3375413)))) (.fork (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (leaf 3506485))) (.fork (.fork (leaf 3522869) (leaf 3359031)) (.fork (leaf 3408183) (leaf 3424567))))) (.fork (.fork (.fork (leaf 3473719) (.fork (leaf 3506487) (leaf 3522871))) (.fork (.fork (leaf 3350935) (leaf 3547567)) (.fork (leaf 3178821) (leaf 3162439)))) (.fork (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3293511) (leaf 3342663))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3342667))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3391829) (.fork (leaf 3424597) (leaf 3490133))) (.fork (.fork (leaf 3539285) (leaf 3359063)) (.fork (leaf 3359067) (leaf 3178845)))) (.fork (.fork (.fork (leaf 3318163) (leaf 3408225)) (.fork (leaf 3440993) (leaf 3473761))) (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3539297) (leaf 3391845))))) (.fork (.fork (.fork (leaf 3424613) (.fork (leaf 3457381) (leaf 3539303))) (.fork (.fork (leaf 3178857) (leaf 3309929)) (.fork (leaf 3244399) (leaf 3408241)))) (.fork (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3506545))) (.fork (.fork (leaf 3539313) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785))) (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (leaf 3219847)))) (.fork (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021))) (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3383707))))) (.fork (.fork (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 90119) (leaf 1138695))) (.fork (.fork (leaf 1105931) (leaf 1138823)) (.fork (leaf 9663807495) (leaf 9664782352)))) (.fork (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10603446279) (leaf 10604306462))) (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12214255623) (leaf 12214919222))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1105999) (.fork (leaf 14227767303) (leaf 14228185172))) (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301640199) (leaf 15301927012)))) (.fork (.fork (.fork (leaf 16107044871) (leaf 16107233392)) (.fork (leaf 16643981319) (leaf 16644104312))) (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (leaf 17046757502))))) (.fork (.fork (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 10200743947))) (.fork (.fork (leaf 10201686040) (leaf 10603446283)) (.fork (leaf 10604339230) (leaf 11677319179)))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12214255627)) (.fork (leaf 12214951990) (leaf 647179))) (.fork (.fork (leaf 1138767) (leaf 14227767307)) (.fork (leaf 14228217940) (leaf 15033171979))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15033524320) (.fork (leaf 15301640203) (leaf 15301959780))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 17046683659) (leaf 17046790270))) (.fork (.fork (leaf 83572547584016) (leaf 86871082516496)) (.fork (leaf 95667175669776) (leaf 100065222246416))))) (.fork (.fork (.fork (leaf 9664323600) (.fork (leaf 116557896908816) (leaf 123154966773776))) (.fork (.fork (leaf 125353990062096) (leaf 131951059927056)) (.fork (leaf 136349106503696) (leaf 138548129792016)))) (.fork (.fork (.fork (leaf 139647641436176) (leaf 86871619387416)) (.fork (leaf 95667712540696) (leaf 100065759117336))) (.fork (.fork (leaf 10201194520) (leaf 116558433779736)) (.fork (leaf 123155503644696) (leaf 125354526933016))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131951596797976) (.fork (leaf 136349643374616) (leaf 138548666662936))) (.fork (.fork (leaf 139648178307096) (leaf 95668115193886)) (.fork (leaf 100066161770526) (leaf 10603847710)))) (.fork (.fork (.fork (leaf 116558836432926) (leaf 123155906297886)) (.fork (leaf 125354929586206) (leaf 131951999451166))) (.fork (.fork (leaf 136350046027806) (leaf 138549069316126)) (.fork (leaf 139648580960286) (leaf 100067235512366))))) (.fork (.fork (.fork (leaf 11677589550) (.fork (leaf 116559910174766) (leaf 123156980039726))) (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 136351119769646) (leaf 138550143057966)))) (.fork (.fork (.fork (leaf 139649654702126) (leaf 12214460470)) (.fork (leaf 116560447045686) (leaf 123157516910646))) (.fork (.fork (leaf 125356540198966) (leaf 131953610063926)) (.fork (leaf 136351656640566) (leaf 138550679928886))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139650191573046) (.fork (leaf 14227767375) (leaf 15033172047))) (.fork (.fork (leaf 15301640271) (leaf 16107044943)) (.fork (leaf 16107823216) (leaf 16643981391)))) (.fork (.fork (.fork (leaf 16912449615) (leaf 17046683727)) (.fork (leaf 17047347326) (leaf 123159530176596))) (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (leaf 138552693194836))))) (.fork (.fork (.fork (.fork (leaf 139652204838996) (leaf 125359358771296)) (.fork (leaf 131956428636256) (leaf 136354475212896))) (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 131956697071716) (leaf 136354743648356)))) (.fork (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 4] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩,⟨(m.upC 0 0 [2, 16] (by decide)),(m.upC 0 0 [4, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.sepC 2 (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [7, 11, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩,⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [11, 13, 1] (by decide)),⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [14, 8, 44] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),⟨(m.sepC 13 (by decide)),(m.upC 13 1 [12, 15, 9] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 15, 29] (by decide)),(m.upC 13 1 [12, 15, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 10] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [15, 12, 46] (by decide)),⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 13, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 15 1 [13, 11, 31] (by decide)),⟨(m.upC 15 1 [13, 7, 31] (by decide)),(m.upC 15 1 [13, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 31, 47] (by decide)),(m.upC 15 1 [7, 31, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 21, 25] (by decide)),⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩,⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.upC 19 1 [18, 23, 27] (by decide)),(m.upC 19 1 [17, 23, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [17, 23, 3] (by decide)),(m.upC 19 1 [23, 27, 51] (by decide))⟩,⟨(m.upC 19 1 [23, 3, 51] (by decide)),(m.upC 19 1 [27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩,⟨(m.upC 21 0 [23, 17, 29] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 17] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 31] (by decide)),(m.upC 23 1 [21, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.upC 25 0 [27, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [26, 25, 11] (by decide)),(m.upC 27 0 [26, 25, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [31, 19, 11] (by decide)),(m.upC 27 1 [31, 19, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)),⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),⟨(m.upC 29 1 [28, 31, 13] (by decide)),(m.upC 29 1 [28, 31, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 13, 61] (by decide)),(m.upC 29 1 [31, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [31, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.upC 30 1 [31, 28, 22] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 14] (by decide)),(m.upC 30 1 [31, 28, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 31 1 [30, 23, 15] (by decide)),(m.upC 31 1 [29, 23, 15] (by decide))⟩,⟨(m.upC 31 1 [27, 23, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 34 0 [50, 2] (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.sepC 37 (by decide)),⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 41 (by decide)),(m.upC 41 0 [40, 33, 9] (by decide))⟩,⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.upC 41 0 [43, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [43, 45, 33] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 42 (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 58] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 47 (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 43] (by decide)),(m.upC 47 1 [46, 45, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [43, 39, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.sepC 49 (by decide)),(m.upC 49 0 [51, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩,⟨(m.upC 52 0 [60, 36, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 53, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 58 0 [56, 50, 26] (by decide)),⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [57, 53, 45] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.conC 3 (by decide)),⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 3 0 (by decide))⟩⟩,⟨⟨(m.bitC 7 0 (by decide)),(m.bitC 7 1 (by decide))⟩,⟨(m.bitC 7 2 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 8 0 (by decide)),⟨(m.bitC 9 0 (by decide)),(m.bitC 9 3 (by decide))⟩⟩,⟨⟨(m.bitC 9 5 (by decide)),(m.bitC 11 0 (by decide))⟩,⟨(m.bitC 11 1 (by decide)),(m.bitC 11 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 11 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 2 (by decide)),(m.bitC 14 4 (by decide))⟩⟩,⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 16 0 (by decide))⟩,⟨(m.bitC 18 1 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 21 2 (by decide)),⟨(m.bitC 21 3 (by decide)),(m.bitC 21 5 (by decide))⟩⟩,⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 2 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩,⟨⟨(m.bitC 25 5 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 26 3 (by decide)),⟨(m.bitC 26 4 (by decide)),(m.bitC 26 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 0 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 41 1 (by decide)),⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩,⟨⟨(m.bitC 41 5 (by decide)),(m.bitC 42 0 (by decide))⟩,⟨(m.bitC 44 0 (by decide)),(m.bitC 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 4 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 2 (by decide)),(m.bitC 47 3 (by decide))⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 47 5 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 3 (by decide)),(m.bitC 50 5 (by decide))⟩⟩,⟨⟨(m.bitC 51 0 (by decide)),(m.bitC 51 4 (by decide))⟩,⟨(m.bitC 54 2 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.bitC 55 4 (by decide))⟩⟩,⟨⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩,⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩,⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 2 1 38 0 (by decide)),⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩,⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 7 0 (by decide)),⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩,⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 4 1 47 0 (by decide)),⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 38 0 (by decide)),⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 11 0 55 0 (by decide)),⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩,⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 38 0 (by decide)),⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩,⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩,⟨(m.pairC 26 0 59 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 26 0 62 0 (by decide)),⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩,⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,2952957953,5100507138,9395474435,5100638212,36243148805,37316890630,39464374279,43759341576,39464439817,43759407114,39464570891,43759538188,43759800333,28589718409231,46181904453648,81369497767953,151738241945618,362875617185811,327692318838805,433245435105302,362878838411287,433247582588952,50583172648987,464033908625436,464034445496349,464035519238174,85771840229407,94568470122528,367281180872737,376077273894946,393671070552099,19596021796,23354118181,27649085478,57720213544,62015180841,53959954474,62015639595,57718050860,62013018157,195734815412271,230919187501104,230921334984753,230917037920306,459649822396467,477242008440884,477244156055606,512428528144439,459649820430392,512430675628089,477242006474810,398961164933269543421546556,58794086461,63089053758,55033827391,63089512512,63086891073,34536232497912903700547,204529834561604,204529832726597,459650896138310,486040249208903,521224621297736,459650894303305,486039175204938,521223547293771,450852653797452,521227842523213,486039173369934,521223545458767,21745864785,25503961171,29798928469,490440443531354,477245765029979,543218612277340,490439904563293,543216462696542,208931637792863,490441517404256,486042931925089,490440978436194,230925091967075,525629111111780,543222907768933,525628572143718,270508584439911,525630184984680,552018464051305,521231599505514,552019000922219,525629646016620,31947657325,33021399150,31410196591,31409672304,33021464690,31947067507,31946543220,31945494645,33020809334,33020285047,33019236472,26577834105,26576785530,22281818235,66311590012,67385331837,65774129278,65773604991,65772556416,67385397377,66311000194,66310475907,66309427332,67384742021,67384217734,67383169159,60941766792,60940718217,56645750922,302267762492004626020765835,274910391472268,266113224183949,266113223659662,266113222611087,274909316681872,274909315633297,257312835670162,257312834621587,257308539654292,556419732115605,547622564827286,547622564302999,556418657849496,556418657325209,538822176313498,266113761120411,266113760596124,266113759547549,261711418069150,261707123101855,560817778692256,547623101763745,547623101239458,560817241297059,560817240772772,274910928015525,274910927491238,560818852565159,556420268658856,556420268134569,556420267085994,560818315169963,560818314645676,560818313597101,552017925607598,552013630640303,4107749085576597681,3723878398533908715133967536307,35421892403824187412662,374793864665728548109258938,2476109802223759500190707257531,309522645737434884140306620,3367337155829698736959615799485,30506011840789485172599468301488318,311907879299243541086212288,23909610725211147210945,2416152771,4026765509,6174249158,10469216455,36780085449,38390698187,40538181837,44833149135,3490025681,11543089363,37853958357,38390829271,41612054745,45907022043,120960507810012,116561923903709,116561923379422,120959970414815,120959969890528,411265404080353,411265403556066,391704363136410020340699363,33650680691584670011620,31289353326164871090405,33650536567599693697254,394124871286943072905269479,33945864629959086248168,191337842970857,200133935993066,186939257491691,472847183614188,481643276636397,468448598135022,472846644646127,481642737668336,226526510551281,235322603573490,222127925072115,508035851194612,516831944216821,503637265715446,2525699939344351588937154498807,2525699939344351588937154597112,101210296570,37635807919851809476860,111947714813,295012141304800008190693630,114094936319,473913975381508598435877120,494455678061052546466844930,2525699944067294602927847411972,2297850061572911863455533273350,3723878398829110705291095970055,22068380863841420033864592079065352,295012731600610359648588042,2139382855178826834701491671307,113021456652,82956423437,2981099858849717077200128315662,1911609144309427916660282003728,696978715322273208257674721511243397075223,291385511383846930658562329,36750364204313750999323,295010370147117758516138269,85080409585223917500413821525277937950,278084965896596592349352224,302267613945190947773813025,2387025268239992790898769662243,3268312835528038054057002471717,291386101679666085457367335,2535607094701117628934593089832,116242747690,102286266667,113023684908,110874038573,101210362158,113021522224,478750269027835068952154417,484784271504135513069195571,3723878398533872666537954611508,102285480246,3819501137640591672,3070237586602510439716137668921,2535592580064181918814509732154,101211738428,37783490022612003590463,2535609512110016986025940717891,113022505284,2535609513438380717716632736069,37783417958417406103879,470287788290532664729211209,20771653705709708188292620749050190,32616671994013257273679,470277161668759962972721488,67797605706495997883648211980384342356,233348806820012627285971285,233349544833914953000489302,37783417958408813056343,28484961770008722477401,309522645683402684265075034,2535534551181848309879687385435,3763492480381354750471275680092,111948763485,301056475002715806500065631,309522645611327497235796321,37783526058004213338467,102286004581,3773395998924588214412358717798,111950074215,102284038504,2535609505025620494823520702827,2535602259293131203978389131628,2535534548968130914852006564205,2535592580064181927612213367150,9817300338970708342938067867996531,114095001972,309522645665377284733538678,2466266734841771506305476989304,2535609513438380752900200042874,297430878405763610013012347,3050428136091370625695795515772,309522645665335495506235776,2535609513438380695726400180609,24339961177118580650671964993720706,309522645611292299977789828,1822452069906183584195434549637,3763492480381408740881655828870,302266581756288516842918279,309522645611314291016176008,2535609513438380717717438042505,309522645593277903078920587,555392668548685884668290331002590109766029,16815420743458435572145318164672261282710884757,75729922594317519256485578309858745209281148339661022053994913,2535582908657625010577205105059,23203690671332491853376231406244263,101212262824,3070237586602492414317411733931,24501695551654658545891650421952940,2060145021258005580073207796141,3723878398533908730519077163439,5397395638355251557166957296275062692178432433,301058836456188620449812915,24989077542822864908519858592584116,70456386216624323759461067773664432568,372358007887384040822149562,2535602259293131199580342620603,115170382268,3050356800613450082208637424062,116242420159,1938453072505124126963317885601132298506689,30506011840789780536677421177147843,479948568225676996370371013,479958604479581744309408199,400169500385016218778800584,70457359891139638563532955323616924107,110873776588,115168022989,116242682323,85080734143412216007620653001469497813,3773381483992360453135567294934,37782661267910314365400,1938453072505124126963317885607733932200410,30830530399284500837764636974944732,2535607095586705433272448356829,114097164766,2297850061572911867856532836831,2047375332365407694500056957029573159162336,1911609144309409902262846525921,101209379298,2535573237251032055952574288355,1911609144309427916661356007908,295012141268698634814329317,3723878398533908688737902825959,309522350517419321306485225,2535602251470738844641315820011,309522055369566930322854380,3080101211478870072072065389037,22068380834827200363113491885986286,28558900509164714133691705498046960,115169989105,4248750463800889492696113746418,3080135061402197639036995768819,5709671416650001142840271284790201343992959478,28558900509164714133691707108659703,3733773447659456241663342318072,30506011840789780536677421714018810,3060318349957280364977865232891,295011403236850093464883708,2535607095586705459660727423485,302259497341767517109326334,22717170333585490824875045145940479]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 305067715888501369794614785606875430699612098711125487469112727793678864706756236548881208983404165559791095923141430986421669343372058335497936594708747622719724584481286474772435734863832378178819976780510138595347730036132291916532439639089963084802723811911850094600500405855712091598895518001291396705077280515268204591835799276835742119767481872689412176346521808467283001578742341737756649566600736374007615904059506167987923227782592311018828717553192889293918346922821459950497972262816655202469083863361211489251118888105466018712145698464550473921092151599178116895268740621223618317296413680146892030452423499658708814544158449079020634791222856665148614703720014667118918656424714988930517190111848821810214981186173010829616255353274310237544611414106717471491426490981256131646997974131457454490108240302893030614488298683164587549217918683271987766411433520411328784350030391283375306693346132000165701357221151103675234030556069531201643247739278068216446570144977119377027963259385754205587442280570311419718958153776362762109488328448644458644075560255474742489633318702784169386527038651645792995246989269209356031506178336378180107538031332982524218856374334599513612249110420310669327233321875239650100887781599968047213366478969046583170046013983871460160312710122991235469956524889317785767822765741451117668305457974344709833367737352997154180979288553457601624678059797847962636185061186783718838679454755929597372067064521834495528772856800283550495237708703193504382164325389819310143755877297513462093018607256708875087913572101790431695690916221533096414765472636034525352865730298781951686795484322680307350212818872581908373434439747506550435874048737909687355332067409850120459894006341040232954392271683037355783481256588249635347197241405408235220325579052662557573716767266514129860768458103510408563562630447193694528290991393852536082740869183151641997946712100315513324242819661450196367858556499572982148263979546848618720462428442239802374525071720317178774647060364709193370872780740889764011310773973649114957816514553366723270312556358539542984724853769392086420938280538097293252014843681298113411264982201461124269145087298480555902292747930556952140941366730430260447671359502132780629688608039568794464492458423728620729686023878083059745269102841998750519675478601350300519864703911125471217263006537189504058407656598712164662825520607308609786042224314030552411880410077630501417874432366927426907903226666184459903620654563432786811538935949279147027263414002042274198194116459659613108021471719457270050171797654659451673591379490186652346791916643593155766211755034734711738686004019740538210991365211065234073692842267372009881230396649337446320798567384405785886727498442219242097982790499807259059346279404972632641349409683309872547352633974845723299914494074017824816132765233042189102829480520300253250890470963491983877607224055610210092892703863428550147948088366776088404913218279228387084907440533289353583462909990400934512005736450715355436224358188652338592718651753686918954293194486836984498303943755849026711890401600500542565333760461378500597751594313628005725495085650671651719342430612335928935903328646403062973573873658726672123624547999963758436364834884873292903794992167207207988497175604284603148494320711230072592558704051721359938202966472748471714535221347174940079376050974611280586943096545314716301455482475491906283908430960432547326548717750655917902355937742518484034578031829465140485624822576919354590294843854244163392999125397026728052752415214061935042693439995581021815187053803814480687629675399121878229733032553878608272504110762379770248168039613631616303354157707311195131309191050378238875405264574413898432924980916628886178879173884593368702183788455202677413666260513182285605714908051983064881533865917926667516315017085184500077450308497862358605733274735903588792338099687956750607327974584079129502067507285146579926616840497730673730444273327394963042489274407234071679514240844697450266906963773737309622119281221203087846153845419175641808324071226633781224610411322754579468031829671937695455531484093696707986857988859024261044864443460932220518836139350366568412751828758425880355568546215867664587260042727788218614894549646535600017848969386452870900595685353435605872196845319780281649447813286365967161934354201968642)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [111947452928,374776154674522877107835395,3723878398533818651929728487942,114094019079,110873252360,24339961177119318538449306784010762,4549820300882864046527025410208304708802712075,372366714822651027402134028,309522645737434884140306957,116241764878,30506011840787714231125196656087567,2268163677375189243215510409745,29207779150485870011063814801494547,309522350535497500080345622,2535534550886718419098844041751,2387025268239722568324058223129,34831632655246777520667,93546988859677820255383094604062749944035518911007,3050424501049698372594478256673,2535573237251068064956504904226,1393962082374554890738085538628724955484709,696981373615926283982748220930853237166631,111949287976,454574557099129818909020715,2535573241236033231813224600108,680645824944624516937202231289189549871674,3723878399124258614864468775485,32470161148251430588991,454574999821002989960434243,37192743583977506771526,275668146031837441188991560,116241961545,29938104371886057809117016161915472,114096771667,23909826915584906826325,37487062855415949398614,29856974733472189105270564448539223,30507002266568192810809319411683929,33649779844097590301275,85080409535713575534448343484636205660,35420667275173707649630,36601258895891119215200,26861378024972473799266,23909718829193849737828,2476109802223759500190170059365,166172485690399667443894345174160052841,34684040540910610682475,33059484033738884518509,20122527447360128641001240997892721,2476113429001218344082526769778,32321614270791040504436,256314707179050564649095797,37191554706249824998007,3773395996563116707419159270008,37486702611429177889402,436437274973455094019986043,470287197922664710911758973,459410703171527897864082047,680637185043761743939122031412482794525312,33060384698677232177794,249915471938316952503988834160990753411,3773395998924588214418801169028,170161387018506506468527514338818200197,170161792597375149326935478066162373255,170160656643771133405919205163714679432,170161792755850819529761228759163146889,170160656940913015036217487713091129994,20771653709331762704151091460641419,20771713130453648402404286618604172,20771465502551239279066544028455565,170160656792329983339684835651437400718,170159358708222711126484604396008051343,170160738011124260766919615715504755344,170159358569556499699012072539632374417,170159845426626029152617287241512718994,1393964741479514243244484241958446994035351,1393962083267060166849601011191379905352344,170160738011106123780464265921203999387,170161387018506509420114727290194039453,3763492480381408751883483222687,33945288098829181194912,34535439789602838221473,31584104809011551474338,29517529023204852634275,30108185121534821667492,31584104822205691007653,309522645737445879256584870,309522350517419322648662695,36750112020318482076328,442485446296811935570006697,319167042423477278177628842,355439244338615427194229419,233350725623694065024930476,308303831273901288814711470,2535607094701117628935935267503,454574999821002981101966000,1198400920284492276967687262897,3723878398533908715125376586418,3763492480381408787059264885427,3723878398533872686328894493364,35049271596843900279592537636475573,67796956609947007405797159546214552246,696981374102595161235098419262847787504311,493256788495342665231176376,493257378863210619048628921,4278463445251997265129083441850,4090253029095270880087980479164,4090272371908672979719595070142,4090296556919147956344774660800,4090301392622498481251604566722,115168219843,113023029956,475112864947218479671546566,475123491568991181428036296,489619974782594029768020682,109799183051,20771505121468789985504221842051788,20771505121468789985504219694568141,20771505121468789985504215936471758,20771505121468789985504223989535439,20771505121468789985504214053655248,20771505121468789985504218083955409,20771505121468789985504218620826322,20771505121468789985504226137019091,20771505121468789985504214053524180,20771505121468789985504216473342677,20771505121468789985504214055883478,170160169955082000591229137609690845912,20771703211219954993690114300777177,170160169955072327561250561140793545434,170160170014510376031845078579897438939,170160656891376066814765675305858765532,170161305928483383668219241617900180189,30255578934535570723550,34682797512225863111391,2535534550739108413518328566498,2535534550738820152355851277029,2535534550739108382732002988776,37339633152164432024298,1393962747962237240716470542422683080921838,2505892906980683546669371757295,170156843332851926594407139734223000307,291385954105665107338072820,20771465502551239279066552886825720,3723878398533530386369204687609,3070237586602510439716138193658,35569448322215824233212,285340734711818994744169213,170158384855418642042712603099751125759,3819512132756706051,2416735833167861145145346495236,2416739461273719756116578145029,34240472021809630515975,170160738050738342614347594878767010569,20771505104542205089272963247575818,34240327906621554660108,504140958497269177328210701,85080734133505068915752721102109676304,170160738050738342614347594874472043282,37192960029468036305684,249913038346299138246847887147439756055,167502525477800362327216208234809529114,11419255706391426855925035618404719837772190492,295011698492852656843920158,2179007819572222628763344966432,696978715322273227600782983254887592301349,27156778182317086839591,30507259808878185001849201125790506,2476164203885642158507327034155,162184639830051325739460439622682809132,308309292086678227889591085,2476109802223759500195002422062,93547479514187135850669459976066832829884290503473,3723878398533314149815147074354,308303831273901288814613299,2416739461273719729718365950772,411048357058066173695497014,277154422952952319775224271699651990333,250569863037254002317148130494045098814,2535534551182082530044854178623,2535534551182082512452667872064,309522645611320888891642690,85080409565402373451361176314947867474,2535573237251068093545686405971,2535573237251068093547833758548,2535573237251068093545686012757,2047375331797450698324241863148879224116055,253227345304788505297110627480798630749,2228539928991595186434796557150,28485214011174031922016,295009337021325854985065313,170161792706317499413933833554864575331,170159358708222711569206462165037290340,2387020430027524740010880537445,2535534551182082510253644616550,2535592584786602458074896569191,304682365432396758633714536,24989077562165678022353925388538730,2971262836539134603908104983403,299849025048558531348534125,170159358708226337903943448283532170094,37192005138780329481072,309522349868841601067815795,277153449228916991009307096971806905208,82955768697,20771534851375054705658910715351931,146231631894184049878747856996625683326,37783490024808610927488,658865095573719212305854200108931993080708,309522350535433726526886789,95841588102,3060328028448395935792596390791,631635859755516942798992979050554796413832,19148892559436573398894741836927881,317309547632615659758158690172641915485339541842367374,3050424501049698372588841571216,317311739751245410837715791247498266083292263993185173,85080734113691976573800178541722211224,696981374021624002115110838920198847861664,4040787420632753455921579234210,1125473186273193690495435806302118689965776031868654502,309522645611320897482625961,170160088934384725669878530812390871979,295011108088942715088802732,3763492480381354743863736439726,275661947511497510402855855,85080734133499023252970383310096602033,11419293828651806399838936119772158503942034354,37045314008291889779636,2238421686427551918456736682933,295012731672674566862410678,29856974723800044570495395249558455,2416724951802412882353000190905,295010370201160965587342266,85080409585200949090504828480282989518,2297893588806168727225953850319,309522645467177112707240912,11419168582140414724256453762281799987345953745,36455018197933184127955,1393956765543701414879889606129627393102804,277154422952952319775224271699652514774,35126023839124121129945,309522645611320887280112602,2179001774795568621825156584411,24989077512599129068293971209982940,29517727199182522192861,295010370201167567220511710,1725642299276078537164299474747181734411302363622470973814403716223967,309522645467170511610942432,696981374102832883206426034821534257517537,4179298573119835717876046533221207588850162007390247218346514719249381,309522645683378491520422886,28042438110221288936424,93547479514185142739070309301389168495304684016620,631635856185367139739608831080037912548333,680641837260320210849177688211651086849007,1361287663909043520254777381361671472124913,2535609511666448367955760550899,11419342831306566177907544961805239809073943543,766340952180204689317571755751972772217706944569218042,168822178809387606603971444087015478268,302267909669627256764175357,374183153276951384485983427567277221326271256574694399]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1024620074174205507418460803994805016555872638152401017964763535609924380029948695680186636169629585020021081703563976555233328563599776191590590497464153154440827798351845825298425966075289786520417758652714866651657551042882674566070391398712667116199828232775972334600032792340107362024113774645647357777354769521936054765963871445881312210103186158616882289869548496992112044995482217321675296595733277784522483325391539486752932942041477402340071798315388983951529361857300208957907127928522985552750516667828193333085403223173550350082902427277115826155187150342638803469122243364120167102309568229539453549818726613889994436920405343802701001588622004967690648732711211729574369793793727306034594406743098122892219987824894304323432980931222957713974086925714885175406003463306428727126251426412732831681686993377695134636777160913261184739787792111261159748050482104658269072023514233634330083322971901842735672351236701894637251617868021225594363392271562726888019058332097805664795159052380452017068200996213128895360894595504332531746371014767881306245088619876954821159497999059385664879874314566981570515356135503644217586285218673863599750255126860235138424087343629462320919510166341434451507285157922806589655438244228306298880462445900518250764222236559857753581260846596305746608459909964443490095097768828774510904230947771975015918427917745188789434947047327183633660563428978713879989500780667129226598488690848009788822297381507826950864648232359384024518252747293460524790686439260647691519554177462784063119160583834646757834354351619604010257890654088323297686623532412459816518000961236709300004352944784391284624764249317549105252455578033942848793826381605701747648599821797361906733013137104165997972276299976419109338541945801061858568832888430614912316117735793773059977557708282625741386582946215381487771725766701395754673997352821280548626596933657131186756270283820013655556793813431770659092631067833809567255708866541438543288193586316449218154052428780987307994592923410403771640724175164771558507632378313600488272896579536539839590001348918643643353401982500654135334685614010638729845720078001558684401364549599395370981804824245966400239289156868183862318007861393715548162292669592175034667582720138394957595602333736986574771012273886270843199956211068125856963509598132746161273082187104031728223430622728833368390543331466481245120791829124971791794830783536728285130934788828384372189887362077570771440396110578598391287099007708103483220132938399048939547274983925115432196952611625159162092435492223743331830206738292822754473422044825447299925497903226897983064380007812320981278955974263986938254765889647703221264344088171898623747568948301857904356834470738010010796987034250681733405114546885772994001655373653703057480766889413255677193818819052698487684878218197518692752621239349048304922968287313222217316376815937631256311580148341273260309600805570077668885325110813570896401776172528096708805817541991213572087762470435501992893970382247692689828579632453678250507901703030385838060684081903975458798322716809429187719964330166796266568565036853815904917817674109611256794464691346663219387181765179949054564425586634120697233840621728909982864529766112954154545634376261019023055476340275606928721159612705078011810384228187714867460702148963283987924072186014212130874574471801916996594412745108893036252147668591513124461521006415873665645162748939959474872328436872682343628711262049916540711498178453851544195526681790752644065757185513992472201038002140412455801672216251840869332987673610323119112992464402128239243379854934782765705773395513857200810364921879738758853541275722551147068321640582735776978408979559681934571704339094328751912710699498350639999216847853867745822347679492139674214272965344663706950003984672396996364474218479937694838577469960891953800503329308573229681465551192641089042872334767278890753820760346510)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [10142403264407387126731452154549252,93546632004192519030004283676168683068594646356997,295009779833293012843762694,20771406075384281760882436652078088,37192905966481298560081,85080734113695610434880810926968804442,170161873875573619103637418242358580315,11419364606718619570752907144349345586297640032,85080734113695610434880810926969328739,276876482852898333780481145,2535573237251068091348810634363,362693684952231313743910013,2357324384901914691888170341502,2535573237251068091346663150719,272038565550731833475994752,304684728399065841694839938,1393956766192629576217369737176564964988036,2535573237250959980765545141382,2693894148418124077380078539913,2535609511667114973284484846733,35421784130496021435535,301058541308287839143498897,34093618750726335108243,37783489989615648609429,309522645232919560387007639,167500902667128020416826783050263827610,2535573237251068093545686471835,85080734143402544010713867017989526688,273244834714925284021343393,3050424501049698372593137063075,4050661917871631396599383659685,3050424501049698372587767829670,18243686561005654557808087485114705637470835883,80427868191265314913304215336900891824,3763488853161210035830299432115,555407955725550533873889756378362844353717,2535592580064145890017490769078,11419288380809973328594639043777596463593231546,1393962082698994216233997730823125417792699,2535602251470738844645611312318,1393966071437894677935985613802884036498628,2416716488878863553430177354950,34241282748907394602184,11419370059877527023106503540487201587063624912,1393932171823616309698592853864449583289555,27599554059083795338453,2227012519653604516969650643044061765899478,170161387176957995793777766193579365595,6277850115214444339893331074479496118398593695822504727775,302267613945190947774338272,2832676409492885720764097434869,309521760167585557207356662,11419032457893910132220075645854965584854160656,696981373615926283982157871077299003069713,2476169046524950453928337151250,51428270743460630399497206266799025367751633305628859631572309,1043089252366004055660750610852971940936504363979923668374256215772995071595367736284778337675,30506011840789780536712614946051469,30506011840789780536712617361970574,3451292822056396946526606306572076912197896532468727499459161862084094,766340952314036373792620565183739138366289254398498303]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 55793003224076173497731318028057356508899649616425943975867602455010574821732052804728634526438845266226583477609791311005759594660317484608604933187495017154256285212349497062952768444147574509994399398495432981591083598821369738102191515434319180321333180610321105115235036425765022700808198050367693648220681181721285692448153686994094079674804203775442273317835488561664230334352372455943487961916876025491214857588866015623682459215449876975875656298248082156719286021755247841502652634774848825241693444200316491447388023146555168603874611010375882771685528357604127122398173155520005040131009365438253601724044118502749134380282623548969003131158904399402357812612698754902638407144394356506292191311202942280423486058281045789795501005240406181387150431031545684705263898007547410889644949861267589145899727196162411097311685337012593528598572028775133933813294933477620502708930794954831136292426722594135487544725319907588968640865778133381815286967712429076301697637362435784633476610297619391228937118369758705881399875810499675884390642967826945710622299066164090581424591022668061725569759913524114950215474404549541085448982309104965581998954980167021317417421679242353957173946160979901375725505965035652109648150293753346761370555415327264626404595398970663701033114005270322358423053096061290737082397435362292893278159506833808142686298537521960177480706092521311452077672888691048692835569405517982322074714097981022818037493908543571927309012818174877022744312919781539728168994855830380611380751195242174596522393218380093618243641555043223818895412504192786624846700661722941316627889822806797105597682162027821652097389624857886906198279846808577446473914187844291874289427566151851442648463772538352286756110985987325058545102049819462008250798070763152878922723067574448754300074367714124608258833581390151525806672584091320050429565479327928706927615877299939238693175119982548074029385424142650103570975793062736220358264831336356069247069954452200143200796339556273413274717127390669935000869253439112995485535042142810802778272897410939912944882303305148622438142056983215472113643008004810131600063254207322631124677938914011939574632888060255238574177692092144671693701287725469277991123864311212647721661058477047523781756946145780809182273088263006366236276049033184586963904114679935622620072992891638455247581332694655743426923902730931921996769527006523206687498623727463657744663795677547308851776798333615276905451112422092095596742799326009915696674825045000207981834754298191911921931631394473348596229251202384517190506060642501874591303274811611027748487016038931112898729189586498377646536297639994242352874285803635730261152568652054544849899482315994334635513803171597100885093015936241299927074290333223972514909526566367249312618075080592510045067797234178162129388545783521467442115796873168911824713077112368733098606356615967006967959994343409843076072394249151591767990253181130799640767592177463536084825259143993555072116738242564123246004380100331744315605533925)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [421300393317431267886548621407724232446032291561123933734256940582,309513494747086293048268327,301058836456188616423282216,295010812923025336249751081,309522645683402684265076278,3050435381382074908655903446814,308309291618259886177228590,309522350535497504375314258,20771713137714582828477245588117332,1393964742534457034162690667656388179597143,766318296228415371392298131804380781113512551043733420,305895129976429699126925229,170156843332837418451554100456051382191,309522350373323924439930802,44214974365898902536844484252674918008472383723444,2535609513438380704522493204405,74445287386268799915788224592718534582,309522645521213711166445495,2535609513438380717724418381752,2476167837747515529981718927289,3050406367162404153156858976186,3050387024349290319090063022011,2535609512847994848568916416444,1393962083753946910672370235007760695498687,1393962083591182547053130796918479765051332,170161387157126775763051379316098013125,2466271568626570575564973414342,302264220284781517201020871,170161792894503730560059084006079010761,170161387048213440633917832233245153227,170161387186885694624453100976266483660,35049241881443712377145271124760525,4413800345921787858,1198400919546586452236937336791,170161387176995477069626962895728023515,36158464879360094443485,2476113429296366249257584203742,36159095574643086366689,36601619197035313534950,166172485720110228386743467371007907817,1393941476419576870361520518161533683832811,1393962083591568815778787635445256813484014,550804898609266247932789832295062168526313796029454324,3723878398533872664338930374646,309522350427347330101254136,67797524626382444011397843746247809018,170161792775661485164898725968687863804,170161711646023070558217030172703397886,19797969284462789789188843412527103]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 34832988506869426883593941786109138710343916083207252893923879642979555578726023166827544364556780759164742563148617692288602164052245863669622361009687363187706975839557343976020410644505072505492060767335731816710449789404524272441057815232085152132734171322662301668503807561329303681592870442136844925486371623624091182515922175935813789159270759578534317854421222386954973606418094413877482109714452793948206069420956830923351950677631227314413615956632535279964516593642292465489228180754968504485831920595065877305653013185266227924429101048856126313642119053348538063030397382242835312846613832467507491582442782600504659356262539998704532716760503384259367169207208388158968331764110310058581838996193331294012899065253475773581117865813442053526282707188847594837446003662334667939017282468232206238101786459832635863203125517501550309191433563449783842464079742985615127686729392365614018594562448504741713369604916439627357990025042073109209856281165564506030616311772924939113499107040856583515458070900477526094997006075337637952318708733662708823720534466155668168588427385001278045303328808667358269779198568824897530065620784753036907535906756345245570827442028583171532655371594212562448614603132107231061470628656253323516867474194948912943481370924669125203104460662932037855027670828561250113965387960506479263020489919188773260192322997735367989864336892902943593043986068931231884965122710192814347807902088090988216316482275069430681551917031161612427411513187962318112200701384546828194078820837594715293269155999123345018238161827213250957585736260338281950475103761105547937905777871735974130653995497807885754048219556542388622938631633526301844267577086587805071504515165305304690894285418071561562649124562426185708680557487210719118867337918748534845582613286511103770731283976923435133120592800471074958104040759142059303476418078271332399624738327549658069570538382692364693547612703592579110895908029239864877813344190829322741917450185088021835876340759776423419158903140444330149211124367101492441453101023849229693050881526538485125101654991890497381091225500654220772325538794984153893373610248120832665806645504808393639960668870532234484456925166240182949189994538829250780782286156237264865003760582916306708686944577877183864935010405850869816782878121767438437319907320874160669604879421016682873729736078790997777921280455121932408676968918629035532134988292234250735848597272701937644645376993770290464524423699278423412364545242211665239001637459024874103414352691108641630523390454822892343786012684408576899083832735123981304396860840917752550151559799158263778063844115720345690271851886993583348857584375269541534987426137901704454515997036159188708074631531913531030862218325095393813673097645066699367743618145994996191767850415661991987569256486253058157390629560210723684639471742032705025053455784745258941569237326530315305746112605487542890004619948601914095225589727490020866019907412911606685956316497553082827156)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1393965407391744840515654610134176555276289,3070196483124643542324197758979,10385792160306032874741118528526419,307094018911426702230722819,249915471938314533914389743569137834348,766340585198880331541039254184360826422487740231096685,93546988799779482234655068405513776207818032879982,3723878398533602450560311925103,2069166696128345225447508863867476994955632,33507511276721658901699567054592369,25070207189704084920671892014930291,2535609513438380711118757665140,1393966071032088002940817775366160452098421,2297850062753611581562071128439,2268149173217337386396398393728,24339961177119318538453712347699587,3723878398533818623346989603204,3723878398533818590357076351365,2535534551182010439466004027785,362693684952237913229597072,247857539806734889492552082,37192960029470452226453,35422018535405181606295,37340624060618604419486,170160088944291875860781547255788149151,35421856179289668884896,37635411574486292732321,309522645467177113512548770,20771574466666418249063059442047397,170156843332837417123298455156416256422,2535607094257621028876032186793,276876482798848542256011690,454574999820961199659194795,2535607091896852204378498439596,372357417537512892522469805,284131661318247369256573365,2535609509748077056287077996982,2535609513289851920638067120567,309522645611327484350405048,309522645521233511772428729,170161387038308711393815208390226287034,233347625940143951204358587,291384329711228145885452734,454574999820965605759785407,411053227052551430178740674,11419370057882954753714450782570330484371298755,1238086335987229865071686883780,1393965406093581474852616584827186614049221,170161873895369779399808927992628844998,1393966070545290390801762326558089714538954,3723869935610413561351290264011,11419255708385593536515913197298928770934053324,3723878398533908750318340184525,3050424504739029172934121658830,1238086335986941628096317266385,10142403270453049909069244167625170,33832327020622881016240913838643667,10385792185693475230774514389129684,33832128924828120053757393903426005,20608176124192823071773857920719318,10385831800987052239343518724266455,10385831800987052239343518724790744,25070296340730316931745904729922009,10142205168611741242949953351457242,85080409565416877166995646704291879387,83086161774936595842370646887915395548,166172810535768285987940306368754325981,80427868112026271033429461185101339102,93547479514185142738961370577489134999569914862047,249923746557302365637018589203313105379,2052663664323876836022251746954880496638436,9244375313765968602896380110397918853172734368122965006821,276871612173775768615229927,2169128477774349893546155842024,170161711606399317894527944344681257450,101210036715,1393964742534457034162985833611156588009965,2535607095586705494857716996590,2535607095586795520659501717999,2347418440094894324720991672816,229723652998932800272767473,307104350925728376260303347,20771693328249313410588765516143093,309521759915322405422930422,430393531643407235837729272,3733781915305984529824146790905,11419255703730942464931255694349325187277593083,275663571978020650780596732,1851340786573205404646491160354512563902974,2535607095586273087709563951615]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1310110546207138201873112708639528712758472242668463091687654001965628344203894752156238427748065513987656992572081324360004620355501780221345862164345511533703217998631691738483877763847817738076743218902310015637429888440160771891215101578009077604213383553227496954042688769788862765559030315046070986362631357688304314358768029814353962670568163401250496407981453509886608957833479562952766190666851813797768340321835107567254248600301220120134925398213364795616621369066454024159955760292184561260766956315863507242999702659116544389208234712469710163112189346519731718129753162180813998678904396949843093738622640803478903266818174326598740728495654771582154755984988712621932616356606503799642122982188269186928117452335913977029909746721560686798875221604424506303103662395540330440341558814055633984215816004703638993690207867419897989952594677535341792583902380247412866284721389686548279624390421801356693148968956500719928041478114704225276030200714221153661226458887009481888902748153066649009885401211871822055880564518408657757872958696286059690227596652714240028331431335707357260203531830692266143478699467172364374062681548104294827771524955417275888935181404675233270828929315230971370278072610426151403824213819797405514529946060110631426450269153000651434799960523455736390148893201544303499348551173402512851127136590418080467842044878676561644906916450746384163372202974470769398438972543471972780100950327429156046828622057948336254636747747705924851202226722118550352332837560954108393970845544838252480205414072503766130794681585839051549760707984508322314680422316127989821326512738062843653799089966249823064475782387837127949783447124669306556022222507279919799806601360997109830057235952904652730649161595648843029459560706485371011388194717070187470759954432210026969594273702764405615768843779828993793878161578070459375654604944815270923770925049563968876400103739443429694663674477702590482440973391733721237209524802888107167804455164116255286417490220931302231755495324564435703181653522622449505470294971727493917302086075452861772189076526620653982556745947805203307880557586682848470828896208058870246438504540070097453100636666931684716591443125369149182721865356391861089569275458397130864949633935877471972574009001602910179547654059216599197114810326192184348215405017383548667486890068377190861221334743591005097656425622013497770950382546576291934110898763745379130930779621680183213385415807997457527124880624196959451884317090940547882473939621591424135031000417254788332090706338110719267072682788207915827037126516934344019015318224409796683551042124926339063908207825750181393894585667075721495644660512083614055462976102897360062757686734727875453737876902711573375289821539219185254262132005567595349080440517516888347837352334548773344289449398884673900898816894911650203425805761615598455351999524275905594824476190656823789627217117980970425336397938297370435830534185219737382973459545863021779873841840086456033567260160914125787813379489245220928625070969960960652890815143841168359698103169910295231397001809437092891452020031819475974292171966869011720160363455959631323077504701050797691687387449953693090724770895766873920770436176123191343907960816667459861)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [309522349994986372710898176,309522350085058365258308098,31288920899224704031236,2525695110135119790055116446213,170161711576679081855664964396902193671,696978714916476429529413804364936370362889,20771653668227251711459598310251020,265992165457110434103040526,93546810366580681424229666022802958994801237629457,308308849382854663074552338,309522645611292308568742419,309522350535486500937538069,3763492480381246611295070231062,3763488851832612105955277445655,10385792183276066169276841876658714,2387025266911683102404143880731,309522350283243135798516253,631635859755516942799583328910709858900512,309522645737434879845341729,1197934844983480790348695737090046016690725,307103760846097400227469863,20771713137710154799146068446353962,32322569069099636365868,249913038346299138246847882733287086637,204721233600970220444824428248038513200,6277679482703178722445706295791007381256536557119960685105,307088411101351451642337842,307103760629918017554520628,290175847388020042164214326,309522645665377289028508215,309521760077484977357625912,2535609513438380717723344640570,1393962083591380624713414367559169716722242,473913974660849086315436611,1822452069906255648387078724165,225993748123297664182642430146966755910,33945288098829181295188,93547211801765015217582101737951563690252707470041,3723907413343929319780340046554,83492838108,11419370059878419647169246911380425952542530275,279811905220486822755186775288039217893,82955967206,10385792160302638583755159471168233,2535534551182082512453205138155,309521760077504764539869933,309522645521213707139390190,305895130102515090966092534,302264220266753909519620857,1951220803582507877129393445626,309522350535444721643166486,5709671415985143756002345792452980166776691482,11419370053894946049728383273348213288334203676,2535592585820268684139981970205,309522350535468915193944863,1633525522932239720116900512134971477302054,170159439540719244544148420036414249786,766340221161689939287100247795409643251068012159408977,309522350283243137140693882,2535607087174017274570175191931,2535607087173963251170957302652,766340951912503160220769813575795987504933081792748424,3050387024349290323488914840457,1393966071762423160502168835539854260378509,2971192717808453193098156415906,1393964742534308481357976421992606170717095,170161711645969873394827256431328467895,6277859074216849418139652115521704451925999545637430205438,36600664348163140066303]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 10707142980593289064950385049208331085368579993328625813034643548988737039564273744264087156380353603776828275218969823949422038929874361277613994709385687654106604668283856955724874192473870498586073994315772463369027977294040368999221507222726830036146951303488704209079832358339061480578226627367240683174457630819366697036379677112111288797781543000920165825300039855511819648748338061431610170432322255867024013220544770314440546676777136019629914498002212584346286210617117906986029777439244628198950262772592574981469418253565747038844218822302977871788473055914513718179005038275609735584394816678463567665414389364250546148028219722945153336245912144236748518513603322425195411539770790393978964307244629610122314255615368571424701021507581595941508507531440221712130635527026299030565853180823341493669531603840681659567208602880981428484830652108979576148237499868860076436004580925916212098881383722309694667290938358350749269427022804460117499957316092527432772210213774011771574966707028087924575421174415857949447774993745709578632214306770206466702979277944863630560125976184469669385538594680883801787833530791528329113936704570485804758123603852057020327909218920002000469443515093985537494050700802225534206177173521686502962693800753747035156505743459880799413482710554081880741812317480387967142213241793453402181469374993699999024933148642831610061009926602572461905766610317468142993040166217880816590543734891676573403649833499903333863720414677631736824269869449747623697274886569472280101616061849435595017173375287447349009021232048405812857091406718592414156262788471428793836370654950550877898761621160076999501186238862121339165926078094286256101244371154123057361510196445941987929974320642551004254166383477035871817822931846584923681603488538457293870647660698816021182578003991238956645246728930774185968380009454443161169878833246086613730670354180443571439524218251630818489896864385719069946195930288357022683606311317281996781403751351405694804092742783147220857666516551383046560091691244845661968027210343480480013878403218020137004092278229942353573578222792646556398602236323765702055305968714338809494752601579042769364831734516212421199846983429764422851819590162308728840136218662515564348194622861540222544669930577542497068072536080755549023237642843993767892409893728058594863712043687956782913421888480472068979064744861719185088869474539331788929947439827285985681426063964886350014855395570726916978207932221327046259955995949332814693798044627936418478817974171067107443542625171011606296223316405214722806422715070537571982324876837245972956733031960919766050799499413059738048762547702540766013968270833843824921267401556048249446210735295365678638621288868016395158375183168140461149357688777494558956264278040121646502347798353597238923863266442323024014956325350784311023168187899940283533058587624053018669495545158693900087694649818907481131208892522775021783617347681192369058324322646890280098297508659179663865015378457854304118870312113370886807287020079511026393439666351711019733990525306810799973379741104247947944)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [309513494963272268764453954,10385792160301605530045040577780882,2535602259293131190792571591883,1393966071032097906460984268269787272912076,2535609505025620501427033480397,309522350427345129734839503,309522350283199155333405914,1393964742534457034162690667656388716469469,1862055270388235384555915582686,4090275999424091667344141688032,3723878398533872686337485446370,45749042318667342388452,187009079671650654648002903675634446014231213853533332970845705680701461559103181075651814,28272411108420813444094159469587082822877647613239407000539323723138866409,1393964742372098755980995292784589402807531,2535609505025620477231066160364,28272154979053443783738425608609804392245010314671533997716166447334563055,28272154979053443783738425608609804386927611385341537523199074677767150832,1536052452622831135048976678287615736213535417254405862281841299104817975351454463291704941809,78947109103705600464721332162353495757917491192106259071507698,78143640081576105326950351116182914456656389695214862653857011,81357516170094085878034275300865239661700795682780448324459765,81960117936691207231362511085493175701726331865651967719546102,79549710870302721818049567946981431797943027374977778466594039,78143640081576105326950351116182914520736099755417834735705336,82160985192223581015805256347035820962961897179671844742110457,79750578125835095602492313208524077059178592688997655489158394,15542781570877197579178372429761036730150969069507062837474100493370397708971250228475,671417286137374369639321690812360095536736806483694644650977959164,45169180346472129263819394335277638433208281512884210368481651789272390909,231605493588405811476385182585731517662943545343735983850787111190656405183742,28272154979053443783738425608609826172974949285917108656630824997832760575,28272154979053443783738425608609826180951290915353010038031958948486257925,28272154979053443783738425608609929631444106461177836698093283394587925767,504138006639899615494806792,231605493588405811476385182585731696009015437010705268790146913727998219918601,30505942512520507732433790361705738,28272154979053443783738425608609907848719270801042302932285664474461052172,32765309057824266591502,307102579966246306665241872,372361697218184384223157521,642511599809138600658772494793726065515794,31732093114755835895059,79750578125835095602492313208524077059178592689021848771566871,3070215825937757376390993779994,29856974723800339790458168908750108,45169180346472129263819394335277638433207064568304364048075478111390735645,170159358708226338346665306052561411361,16415341244740042831715561625322480512411409700,37192960000856573123881,37193104151254522699051,2179031998088632935745348803885,1822452069906183584194627411247,225978171361483540854559363726930713907,28272154979053443783738425608609706368988397499511264434887287703764868405,671417286137374369639321690812360095536748896332528874873110830390,2535534551182082530045391183159,11419266600079141881781095960329970849234754872,304682955638128525574446393,233350430457776687796886849,28559841361730819590242289916091714,30830530399284500387288126004829507,127326466628626002568629226944602878819937494175376183829545154318546509694706029756095824,3763492480381156550302202994004,374793864665728548914568536,37635303532075701673307,2282725268539565250000907641673841772147198727184622690041635199489006197138464099,309521760077484979773545828,2535609513880634130754865798502,2535609513881066546688106077543,170161874024146981902586533279420063080,301054999191141112865398121,1267796893239991584389442706794,3723869934872273547237672099179,11419233922336389525500156231229261503008808300,10142205125085246017967721440157037,5513815960262711091774828410068071097803596749061034090363304536120686,10142413177598518121249085675249007,71786750255154611560057517348058439024,2519867467297588818228381018971634606404817814522791849597929759483474613555633521,11419255703731834940475048701272807862268009843,10385792179651207171816620146728309,278652986882271148681751421102763888179781614688057891393314078093279244787063,309522645611285702908026232,307094018911567440793738619,2268149173217337386396398951804,307102579966246306665373054,11419337379476075236796293995525942451961273729,286550102550648480237821314,307103760846097400228388227,307103760557867024076676484,307094019379952797156547973,2179007819572727036320462282118,25070296340731054747410672606911880,309522350535431527503633801,309522350427358332196887947,309522645665322302977318285,93547390322092719419214415222628681355654113795471,265991427100954327108984208,299849024291916392299142546,170161873835935359330112956862360919448,170161873905285388972288083497683197338,3723878398533872721526152502684,295011107998866309462498718,421300393440126701627375161613808275955275488989494496872950832558,276868955662447781113241008,20771534832029732834630823716003249,309522645665344290794282418,2535534551182010454859167210931,308310325320560923475484084,154206675261193696308501428277889605047,2297839181240535336194228264376,309521760131525973862292922,6277856099698006229785938342046887930827328088126716321214,147561671156641343425593460808686706113,2297893584083135722607916260805,1372178030095919432084833139194510875663821,33797804220431612353998,2456293086350975039905994546640,2109692848188682590625582423507,308304569143664237196778964,1393966071681323180664252037701420472802777,2139382855178826843498389609952,15254075620891415865506705872920034,83085918475215905487503445102160289253,696981373615975810048128034555024592477671,1238062155109366094078000537083,30507259837898603319098197885754876,1393924860582802219288297202086384030621182,307103758792297621410848255]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2653435100522888204758430154631552152039265420819054147954693760097065471256084616297513572840974880393409213988054795313112577399359947064620199963172762774277874763817367639605246239422574261951066042584123840136848732938373551963916592032170688834586129294139791293432781268713731339541132982059274262680076322219255275320659987795595779624590480424025350447567701244538908385561101439298188385205998003061059993440248354378884085992738598073833352704380977926864767075662113783717134509637721858007530109901695208427496434499301578030794103236905522175914567578807810043146413507287038039462288890564382997545472631157349725293078016669625086308141306254580294910210184392911410755901795922747458577530946912247455984469759924579277675675746007994768943888993049567292560852697989212648761273135367441528464875587112571467076869779004320139674996659676494767530866216080189010206912590391593507914856671920765400247088602002780863456769639858518751774433450695645282188046760232713760309348936067650936878979098954156073048763445236378505018663978140248780587946389962552745207935774182704978058084731373611435949017796707371829015373271536803021579814743063001103245953334274686605753529299060191686175789263518695656490189702122577686883841107215829678366187401304535858241135861162584461562372844844153391779940717944849933909401857893618411769375057208760693040784938821836355199164708082242967375954503323729226298491262091039744815217436079281616203918965045830809331491788577888585689057686920105322029631419924637224044022683093550305824517629149449010061862781438837965503623991508238395175425498945185597866099286784520938017829991586230194495345501384260594030873017696077902382966866408919057991522761353566512007652213042743974286558240761684791607314417076356955017686777104085986949084934806849720577684980091518358267459979596969457690833081789178433353008681795549884357122854040083643229963976281764997752172984358962003906462873237365358251047966003583547342169453592134187544623734403219853291006601401708730045627532101081060389223780728497770150443072271329915496653518318600379660306764910071248322719805329162021074487442686732101881876789783757662037175621557074707745667183397216197653371145979398091047074826795973650407664293212662801114238727833343994428774310645243411638676763555576482188092278037679702129510072545115531156558796623365933481958277472285690511954797473028058341321460815979833050326471304379521637639615694104523122934357631912451976138435312025008600329048487722497987970691262892345537893644732091078094217596292838871851853144411643804271084560934265104551590054681219140209605408726044009076127218623909559489779071897279058178523893637521567138082758621142482737251166064208640233252898437338516544398602377511115288176913038058979507546978889551493675771521595929200767208459380272544741433421232060135715525103952353012757419717164096031345254914693244120451675947961660963915688948331519405475469291563961904597108837273943693760514002106328999376006276694800588403260727048183980261667791769736683247701490883410991487879582284448002386241364200990388657169869061152700565862822768510889178869319361259331844513575376237151007822313062850688164736312993503316591774401778797629960166569133855995475017479458920100384563272870235982195725463480081771132375290718377548101279241575442631173686791986008251081836746597285242660134221549829392733617199932714004154369961102174850962293624011838911947307461628661661)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [307103759801312864211082753,2416739461273719729719708130819,307103759801255671084260870,2535607087174017294361921756679,256314706512429849740221960,37783526007417282207244,85080409535713575534448358878604598800,2535534550739018343728563396118,550802340579949393653063058530078807986977064938446365,1897312203476220407614547415748307673481796672028137328198885421113889879237008936,2535592585820304712929216011817,291384920277302867188096572,1897312203476220407614547415748307673481796674687566875429692447101853467859426879,309522350535479910310223433,302266138205665051009982028,4558181610442858062,577740738759210812852592736577330068018700266103184984,309522350427382513131167321,170161711725198035761193373468083560026,307104351142116666948656732,265992165457110434098880093,170161873905246702460382512645408202334,309522350157098365767032415,309522349724715409822096993,2535609513880724202739897114213,309522350373271147880816231,11419370061872180362655401104660843210934591084,2535607091896437827024165183087,170161711527127629475622614668760489592,170161874024145765891703795730550791803,302259497341767516307955324,6277859090294884075464369330588588090312408024304444186239,276877220794718876200476289,3451284588306651862201829104703565603309720796973921087649032233721474,2179001770811017834515887464068,299844891680778949317238405,33832327020621847998572786104049287,74445287366444833145047757908405853844,2466271569954772120498770583189,36454045257665012637334,2129479333536252114007060913815,170159277558772417088797217743051890328,309513494981273472060661403,295009337021345648611597980,37634745028551598251678,2495990595001978371718526410400,2535573241531235180188105875106,2535592580064145857029725789859,93547479546852249963371494502930049140911589236399,23204007592447390921342438517284529,170161711735166838955557700529509310131,20771713137714582828382686780792502,2535607095586705448666953326263,2535607095586435243684427374265,2535609509748077029896919752378,309518217960358054099689148,1393964739451144531069569602507021226876605,2535573237251014023961610460866,18824057038719933631408865756585667,287759176754980183470481093,20771574454571847300551545187180230,2179031998089119331102979890887,11419288374827149055442630814741086735488196296,93547479530522019421146005820229386001760449928905,170161873984536521077125154014953938634,2535592580064181927608186347211,2188942775204784866470868393676,20284727257128865654763462301916879,11419370061872342770534601728761910898376777425,2535609505025620501427032956626,3080137487223749159026731196115,2535609505025620501427032956628,22717259503954093588206726867984085,309522645665328900048002776,1897312203476220407614547415742320997221425001359793431162653900621884392936251117,20771713123199060358900426298793712,85080409565408418376039506800398016246,12133042815827785082950561706269047261133053692,369129250512924652881944954912967382908955481231352810838324684873099363393278,2060165572996939028769177804543,295012731564574960190136065,33832327020622881016240913838120706,167502525477800362327216089487285264132,309522645737366702875647749,4120010747443595235205391851270,2535609512109260299920655523591,25070019017977687357384608017161993,528176726389724575761953505603520090119947,2416735833167969238120587763469,2047298245255517245697725011632884347084559,11419370061871369016753653761594659882068287253,85080409565408413800796561580231368472,2535609509748077056289225482009,20771713103856247245088349739589402,2228553227175538874366638169884,34156647478486546852604745595625245,307104351141907758933909279,766340221607753861865642525365586164336886781367492385,20771099039653005019914100090838821,696981374102832873534429055931778861932333,2535609513880147704604198346542,93544713895070234873096669208328926347765429280600,93544713895071565155896633235299411358039440334737,93546319755641467067874049692929914564629959221158,22717170368644487545941054642724791,93544713895070234873096669208329322664532637884358,93544713895070235359993379417179735680456123981814,265991427100954293017681911,766318296228415364080407914154636173225729542599188472,11419310156222999989850529030803202317203251197,1897365582687487385433006992913210678116482028067129382889896848845784906494582783]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 287310686644665322475361598942505526214531653538516548775636521115175478087599472212129034055768752627144668039759250347347836600897974020648278619489518873385668582259813025974662267951039618815586749782631506918794576514045750147955948358981108630697475513303668848977982235742272281719682580196519948710876631752880069736361677358548033004678551181277750822423271427509311662060904333250837221590388776680678561134779348823018155653271477734885479196190659070758362710316482771265067882306330483825347998999305725615661574478494323117106220268699230907220645680984201744030878075369313611200738019937633206640576743990392459034304931185885090887829151192373009320455699235752977681614659959944688700766223171947930074192810533845906239102562948782744938853624318144747055485593669872673970525224740870733174312292642491928666260764015469062330632397739300357385031308086533659966394244197788867010651368532270889830215069164629153263213922067558339163483885368249982978039295095164635467254268184773919576600942285535748779682166763104431007593987608547361795360827180265383248855411379230950156182772751114908971339648638261935873544394475512247621729541290909662296857919143296652301811582975656069065298447178506649090535124320201765118734548683269473205199300163434765449690624820839091471406722242882073439821339615946007657472568437381562085596092526186998234095696915380995713207457184983851321258963520858406687164250038090960889648702923104232735837652481636325589675354247265768629940712666928900155949638269573431612223820094786998471888558750349849011357013565414450636668141643544579917419843657974490170049666572992408199226533771083363499616434780600700740694394391476679171759798774514284066382212090061631056040893623454891371631634566710570612660454542567632321294563910992686689591631391814698453927179082957140020098439307547225326432084582541643180370802102310515007699895249397048935463027143784142337520329640123548342297182675332563012252659437082735300837147042636559438480861288002499297037916993873434233707535769836031286326645514736994815808330208046176728247291528197202808062990344472168853452670057187071195846426632200743232596440119828219723363507112072989759176982577796714449299143678808322337957634633525405500928815295871971743313664016904124241060356825455603417866109401340848996786282367361217878905248040509995464988116695561130327854875818590194848168269636150456092400824317863849561576897810088478364569035062902699666455369907908579907477449388486844588183812889560711534149435911204796668367594485399992159122188529594715520152819846492895175431750164574261056410067214983048613886350743382749599685987599536835701021816411186832179633393835620584090921360268297978735493329340119045824760002557268250108260607119826685378186657049492598450028171617819831276298554487879592343471472269789684057228628420132802136453672253123057089585756968920621891147169361206510330156789207646946203250192965494544830762106388890051252936904567304134627904376626548433298624408851614573091971005975168449330596270129231388323665275498579705671156544473296819689741705813568835143705702705637428296378398244936539502813153079016355151287130647451231005197949281025135925606971090721200060972033681548390301821)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2535602251470738844640778952791,11419032457894315889360543394801259663415550120,2535592580064181885826744754409,2535609509748077056282514596085,2535592584786602453675776188685,479174069358306724394671279733439860449655,3050406370851734953498916987292,3050406367162404157555710796189,85080409535713575534448354480558088641,2535607087173963251170688672195,1393924860582802219288001495631495716839904,290177175950145438522712545,34535439787401395216866,30107680711777067639267,3451190793341484836882132032301001512725220985677677489955586724471268,187506402908060441290158285923781217799503835114063215610576330457131100506769343663546853,166172485690399667443894345171471868390,167502525477800362327216208232658149863,81960117936691207231362511085493175696890038291374296222048744,79750578125835095602492313208524077118422009174922956073509353,9637098279260937556728678242474791962636412499036408521194,9539018564645520669793744032737172174884813195216657981931,9931337423107188217533480871687651325891210410495660138988,10029417137722605104468415081425271113642809714315410678253,9735177993876354443663612452212411750388011802856159060462,37192960029468032147951,5513815960262711091774828410068071097803745301865748335996295384441328,37192905966481294402033,3451190793341484836882132032301004171505731114003553302811380004561394,3451190793341484836882132032301004172479405629315552983158198113837555,166172485720110228386743445378624299508,3451190793341484836882132032301016800713391901999247643810215258137077,35422018535405177446902,5513815960262711091774828410068071097803596749060591314462338636653047,9735177993876354443663612452212411750388011802859112407544,2495990595001978371716375028217,15253956775020424180203468629647866,3451190793341484836882132032300989546995653991639558646836827112219131,20284727257128865654763457466507772,167502525477800362327216087286110659069,2535573237251068093547833893374,2535609512847922799760768999935]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1135644114650472877773011565680865354301621813905262349564078381054541923926625910193319920744875859844569345226387950164823630237051699184685293524151148716120237465522950572040805552542384647268626576095067174616451135416394881252941766081283704914604137529688325980384832908705286781782583123504384960844215529948322326339341923947582602423182317384043327742488140220141612789872641498519426948705031426829041034632041182330297324127918893975272765447904225425714786263855772273933375566601799906602768144942255141852581377819908180830165863047913787375258143128290303828430663457343623053822281608018935084050943290727466609614525648818440234096838911887037915580931279553589343183260903469852433442982413635230423201160654712915258784064171366580364285742458868967716860518773057421548889830567242377919745454458803890901186365595093840659554813649738537135660150433427504954766661880867555846088289293084317922622232577495157468867918504272990310770916617363897662949584157716984114921179853319341667800130065525934907739925210916498509782132363938629304325394757893333267739289893172685496351041205989172005275463203344721686124385428004841230191574234584751918420252692483739369846059880165292732365001542963434704686164818127288009170726513177996890314571200850976475432086633965150471687363319062727480592101443432666593225562850178332457469688565102357016650549034912725302741645291475463321796742317771669003353789554477686009872073931538117278361319208321295521608282754305115946673396270615073742952376892963505232397248839330327471796271838974133728651240592279121498653534559827404395074583496590223246178139065350013132926291600956605500817779750241350117717733378837631294336088298652719963148868864830532696778492314589714270841647381650259216735922570513807450479969358874960897827908815170099160563884387861789438518174257332439724105378454764232883243813016084160867111433599926953599286810520037169588523364322528601283372906324290213224057991953580798686571497218109011367809834460432380967731894030514707689012571722104624265264477824366410785431638159090178157905105002184485904901422031132083049344173632765931639109543354836838068384023019194785031693744346873888325719148488243427658695619215290799969898446947181177837888684011843943858968844963029106505802284066468560332218354295667002850829200315669354861081408140681306597139793021319103785459153803400098583095772554264276375527221725923849229405511479534495742842308684124662525798578501008388017160597055471665834865068791951901783900983500605846825124451703449040672174783919378221619989452338861836961494114675898348334079861510770599686992005907821589068471256868479617058499734505688265557815973578598102494393263095781157087579974978871739763034518367525453306162046053752502202549546473045952176831252128880793166954167443353542758457264343035317826485201504217771362169967296445753858255916561668860966304908962815055055275394316164209038453802525775525854216806091603049576726257750123209636118557921)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1393966071437864954076858766958351347556864,36602159508052907958786,3723878398533818651929459991053,421287938640317973252213382849243348721333195994265189112566915598,3451190793341484836882132032301001511589178243935184073780308150985231,22888965198737846837177525137180324438415995497322169874179467385274204930386808513040,10004897209068750882734681528990866173936772239165786333713,10004897209068750882734681528990866174527140115914622935571,9710658065222500221929878899778006811272342204455371317780,9539018564645520669793744032737172182707043422770807874069,231605493588405811476385182585731696041687862120654161921402671634554341106199,81960117936691207231362511085493175724699317197716624715981336,28272154979053443783738425608609804402214788160819163380846506875342791193,421287938640317973252213382849243673279505771381402599582058291738,421287938640317973252213382849244890342939955011190155237994963484,421287938640317973252213382849243673398364944984772676166215967261,421287938640317973252213382849245214930833972412017521445561606686,37548951317334008488481954022819319462847975112837431573386571306039386658,28272154979053443783738425608699138067391465187492030112902580397288104484,28272154979053443783738425608699138067391465227120618479870124744156553766,45059722963003497666253046254024338734003354642499122416787641674625360423,127326466628626002568629226945004637889846300007892885221578119875090539271545102135173685,3451190793341484836882132032301016800713273042825644237704834081497654,4090275999424091673941211456055,28272411108420813444094159469676454616959708377546487903203821501222920784,2535609513880724259922824274516,93547479546841614029836514556930553979641250357847,2535573237251068093543807230553,766325238628828859482838914613484925894424114381628102,3451190793341484836882132032301001510047625972702684237579130811589319,46493614582774579156997397620419716227354720092214487939919193101046686408,2786652440900365332484288568431652277920115200483535731284282193393779806755234509,3451190793341484836882132032301016801849206848267255086636981363843793,2535609509748545437240830894849,11419331910365295841804399101320293008140575499,2535592585377168517397398987532,3050356800613450082207563686670,2179012655275465051884344222485,2786652447636550655019805067759596611503068701217230367001711707229433231638143772,20771703234191168681674969263842082,33832178442429691468968392284316452,309522350427393520863945509,20771703161649420750135956752966439,37783454024602115384104,105021344610109529284384611768929821481,64474454409112588224182001187087491882,309522350283243137140695851,20771465502551239279066547518120748,20771465502551239279066543760024365,20771465502551239279066551813088046,20771465502551239279066544833766191,170159845396899752174113168263488480050,26861197825991664902969,309522645665344293210202938,309522645737445873887748923,37783489987423336538940,265992165457110434102780733,309522350283216747520435006,2535609513880958389928035558207,276876482906941517497279296,280504588657459513487663937,1393966072005841783889080108563142901965635,3451190793341484836882132032301016801687046611477477659520125851444038,85080734054259980406329507454762230599,249914336579042632531460572692985193288,41525058275366711584053843239995368995644135871934591782226464597684822857,43734587664419709419065573128467149847132741719850869940937875689930400589,3451190793341484836882132255488159146403905155196020002927880929977198,1393950118429849884027254059390477394715524,1393941478204488366830260139557218557043590,11419032457894315780413357752657049133736993671,11419337386787721847617069911067638701655335820,11419370061871855794584140958710711487670166413,11419032457894315711082669004665892964381926292,301058541290275639657800598,20771713132875189390448296274600855,28272990798286003859523707411543871426384291027526983356928430163977741208,309521759915375184396985279,165506330457177641579229992759609926596,766338757518974170333939803350987629655666198930957257,11419364617353985069472246006808174557195609037,14929656102436279525083733486216144,2535609513880958460305370588113,4192692994680564806043973059414403144274751074180077227440522723632085,3451292815829389425379749851542776992330277032796118890378066314830847]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 7018626187079850766856777006664639441443328803613555096823796901846061018246548997631045834510974960084276930847174969278909201948758945266903279873030938242497516999583037284887011399871331028944133258963886568273782205229465406794053020335484387240715196039348928797207789073628846311899635419954012064024884167796049968046198900347954984380902816923851023308261083586389964353819731662957421840471328977924873065367103771887461174092659906794637895620921662172207173552496531528040484870152983415482159326689910948477351977612613144373275962618785782939807952333407272762239992572255125099999700972493767957959589139753488475610619504363495179970769321022261764548382750780679527426998682308710773389039535436662705000943175183877895976874183613048866566398927563554246667436524654287225635672721161113130968848909775402610110319502146299750091662400728415721058072383467616027993915850415520467734098942611182440337636817908818608029312241579656973170103903085110492991075754343348820088835442511853477877040570763028482277524888345804226517671682649740714341518130776108557266049914418227362709493353006880284692012588185826869088943882268806411522903211783392261805794234486514991332562786784023058328788450018436199177785843027889809354921386295529146613401852862393409870402180443049184093725190790910807669476780367427776335673621582536418779417447025284164702953338514070549046098378046564267892426991743435877626328093573847805582837127522760842284821195097958136608660111019338347044309499437284986472156513852106755019724675109645387397005967104717504015965113169564383855608759565299471471597553732478633801463987699230022525967826369534257332648635170489477167407466817109141239196700031644198741996684750419707260668314215496316494870636115442426248031304672602897135763827942719941567333347858849722758195064936910085839166603362536278518741306331641483778934572889315871154192802148546613714867525166297189408526485149936958639921247930373548775060590122593285392544065216641728113544848253478066341825522646905456911441658790516306825220959106560948153771806851463747270107399690811838950078980817877756889057976251370603542183583288681944103115656301503316055961782575736224512470320531538594784027008423179298381596186228905920870370862290339587487406695754437989985454252532884974059117728209965535993435733676311336763342950884279591955693886984537557318217092396505341598498223666232805502354757706849568600951636882918985584642655433087901662924064733498559977133740010601893862455000077393573922141051251253763067624246110757524188255066352958369535557945898912340460315528270231252137286028723825161441498841563434236645064334146405071455085141977011593682357003408904055663029778735296303027298950029136834502946299875251427514266552688777865806062194132696812198211738852502045119217804052557424046975123735672371858220174327318399085751484682561255659394252208676037846101287434206179608590687405219755817924670817898381468308880269907372797261779972719756005574327174633819508001908253598070644194814888445268218931009285161772520305647432852612381623903113127278380958312513171070822438949459826363812092131438147484657944498342799458241017135798340989517394411031448056144623201)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [9817686578681407316623455865742369,309522350427382514473346122,85080409535702688561225941883231544584,766318296228415371392135803202908039549209076066329865,28272154979053443783738425608609929629450264536833569340595845041581630730,343786037078261508607510100170150925577462657792320341317917613132826266739981,70524992486200782791893515200403143206188139226382,93546587386357268458116617646848098898250269926676,20609404267112320910197603803014421,277154422952948685914143639314405401878,499301269460948690666628375,2535609513880147702404637828376,170161873954822339850755721600625976603,309522645683327904588473628,305895129976396709213676829,309521760131561158234907934,11419342828645432660675978266443542568665818402,11419342828645432660678396265818860600346748195,6277739348002719270572592869709760997837035732844798190884,421293362693768419977295130267112955592147550097426335203711165734,36602375933722696131880,309521759915348798266418473,766331816322898932927898571399647972085612838097691948,308312538155138272394716463,766338759927525437819781166243960780424748063171978547,20771703234185855911229370836067636,6277859091757099336641624985294375265693775360284922651961,51428221697634551699138091285784994972185419485348657622328637,28272154979053443783738426340743410844058380655744851106284983174495511885,36454243479822439195984,309521759915375186545485137,309521759789221615857083730,766333278002964003490544700278428090524695019243611475,28272154979053443783738425608609826180952183380999324703457364545358964052,1862087911828140880508190336341,10347352517146838166268234508821765164017384381435672322017731421146439641668516193483151848809819,51428123567027525776498059901193169088893905175605537100178780,6277859095045790350871593628275929586597917407357072483679,309522350283216752083871072,1881894952456743002498342298984,4129919103461084667325418218857,6277790238952303303722600225864583834082371694499334628714,6277859092853403834485120580567423500945066321560934458735,766340220849457728436188603572588515487007394068079985,6277859090295240887387545577120425861485129966844894422386,51426750322304440094264330292832785769526866383502831501714918,421300393341951196540402859475011234816297090583089352639448360434,1897368297558592141689258452194446294658350530340836352797598322800437758388512246,3451292827882945151553488201882208006090724653319766257857369712895487]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 4558984279182941665333099326143879551483246164090713838194831286627647343547914956671095196409835844513647133749020540298083411226351924855253880777130868904018545951612199977647296676894939758027755830269400075644340942850715899060724874851599516282198093718038098893056022429058848774869440001484144306970335712912154645307058626564921380745184425131122051536070552528828165754396803830205294695513060473610027058162506222663549574041814071153846508740939335389251323998479584433629864690001174500792851967775141214566959187666262294611750537614005968941272283153680675395273743352271549676318491277792250611333152682586828881876569071451994190811885625582048501184402183488264419910613690336569162058100497218406127285406975841413499578066606400875893104388222181408399905073055503112623207130848972455219836285913849363675079095181226414550685444521237338748066064865592332332186790318563828644721331259803217263766102615018548356507525586810585948898150081122403199828600895320970676921950838838229185253115560344177297441873488965207337641804857551918278419812753155592621452123721892430270207791935330773944842615517961205123636294903988003380641918993671054175835229056758358971237634176758834181100870325306273551299896943957550548149216965259149010273155412395666507212970663434066553395048386852719630742167692228233870208103369038198351843093454231978698016505307722538764773922580196978127131920573305822624588480141254141658037532088644416196593325849965561412644313211587797057027390934419480547651801382063615834793056096261938842601471513773721170858970389942553074121420401568109296115390175408292435305464999576684056900952556730671111245911464437852105245108032832381796973681134082158562386042466998475289425043178099079387160786233775791454829695125493053167232792147767974998180235621472681826256448312249028218338128031256343073665392513386944205866392607489036587023951540668893960191100911140971296153687818704672183070682550866851002611584815159875582871762922591156574228708600181649223380092944826944055891832899113219087104294700718399140842354350567302852756493358013555262183674016989989970113169932872708202670745182904213108622661200280502472001706129330860767138405380106677522235148666269010071885509939362073023511297238772595152521310291499632397997817370012749574735080611344622703783178728305446696077093843021341416309860898084761703922971047837229731507985427382334024611049186333273030265356473662274903482820684258137479617659863908271161292853834840458789330315229384016680040280001498432119586994441387039301967363358548663434170153789097861159690038821015923246711965511398608714661974238006092827982852353688664765770890577721102357019490790894019524671197423479170469412305377948316669546776002367396237605255628357089535401305523506740135678476882693555358469845095953693691421375017264036609492876296531089893934205627552941244151325683684398910126381508547585669561219897327902023340311183057539441114665370217999500488)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [766318296228415371392135773492347982035551094643107382,231611788749523075270774429496107910587923007241413235799831561517168607012416,766340219020611501237750502383024104754103544426800793,51428221706615114063533118580662072480304545751566341163624093,1393964742047491036789079199651282716403358,170161711675719120701773816318228637343,766340221295581522764215766711611160814352790015354528,51428123608937181843806093625708472641613456879493665323919010,6277859087371746860215102228639094735218463173221912323749,3644650234838872595242509936295,22828256795855792803711291952592095460721762155540650417370468946363680149562417653419,207399332364451906976373575849654100458351377537883704343292523761778247388953806715627186,6277679482703178662548697990084217234632436933661866763956,276875449727126210991498933,696981374102783342633197795423546388784822,5675490061373849994750658889211391141034511734843092508074882207491769,93546274979904563365920310601871796856342760040122,51428270737489301779716229007763341428750783607962478377871044,6277847115115664653300059952691678388617089893548862908101,28272154979053443783738425608609929629450264576447650007414182484068705991,2816295215745118278512722740593875651535104932802180173518492824402235657825986251,766338759303180795511114008496776464702658657083893453,6277823172431001843117427803361977026113638902646718244560,309522645683349901532931793,51428197183692209176084186837926760663032187568030996621600471,151550166658251634968401382553807136472,302259497341767511475594974,51428270740484649385425914538865202215687106693935710114326257,309522350517443509487970037,7870416797987228882221728076179190,766338758411036648706676271241632601172118574869161809,11419370059213562141519300940710970532082689878,3451292822056396955508265064885726492478521439046721481239249118734167,33507709397909322960942432741173081,170161874024156646963355395964041897830,766338759615276889427167641787391590503984982637586283,421299187917798509712548766418422482256313583023968388436307912563,766340221518452861802753622741582993697863697790576501,6277847115116021595895653429957680091280962755247281186678,766335469140290175803266340407313939659329550167746423,421296577035843346936215538569033865311379606883581480901212022650,6277739348002719270572592869709760998427385586399032289148,23071090407384008937576224690945035324052062939643435538011359178603830969587822143357,2582560206466790470226437173231452992175227953001096333123459458440265903039773892549637566164754757846328248408898709389,2816342263238412143849928106832392682968936025360607849997080795363111263678310292,51427902776911930328517491594172135797627929712212767298463672,3451292825270273035044586991460469629120884176067469737353079371573242,2525631030424843409910659852284,18599872411819310331445149331754760210973861887]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1044792040789049169373430915680189115865640885334844571707929860356344599105980404134690917496531107825835486616749063848959057216857858922481702137833484653913047366539958855103694758314196999737746051523326184087350502679330920043829425845648368947432585021482919055186876261721395222279556934793054007624495824325765856705529960098993307905718565128239659246286129990169331436488270571818022551603859672535747963123397530478865861043564254187115303567873431003755511929718023564549293531002750795538292412033649042715730569366018334540043383360541422769781965165169183053483025562744563332192064360210712578261937721831710981139472357361845135336832469836794758554020181546817845479615562044950297369205715906404934742388261195237327234984668318611614033029717660124783895614390124880640869405304038550397260280514093604809962239145831869743602326976008357551103801106008512918867080183338686013109754181203494751546289818915924277827960014342693763991328211517343915673382177665881494221435300240202388802721383706485995889499573645052077169917798605587043298513221758763290844275273046660555818063205039474569643523537708255112226749452679344486946941967903510341619984721225392279273241994336767526801519473219691113558272752402310924624608162230198896929768748713790035472625980601006252106169861851211361914922124095505051956778081316395690750298902944794411505488359996298694729322009678375026357634607392376820460342220440675969103054285139186415738163971286412795376936248927034017577053974772041413460662676158403636205234568703977991679678907028292878445749387040517432805595094485660345439183961071891045073092400597142332703984466272602841100814405070418987139236574636585431055831075146040920389464992565938110462143527223473146974923261075100740821778677659581593452915032421567693494046942446065865797535618228187235938918275765621114443641619027801312269266793560217275481484456688062821278686678866679424542954459594382247185708404683165355697496348735364381733302746516768807922766358891315751423370653084043907677888639076509114236590246924998134863928530073494873878687184628427582521805167417968124376931776253021409874309471669072493484170263908528014619077123534331928271629512044351827460821701294697626123668219120162172249009449545831003739280084835400702092599585953637949266496257213928872655067617102274634431251220584229573600100384332310023181731148657932501547999065699920024917763002245192604615639429439501504398407537217526064815775549752203588159850397505718383354406372218343957107563771070710041624523385617082173212858318472126279314142218843062484472846015193042284882707839040122035200212411660291442842928853744524564492423865937768099675917556777362488651765444019091823368228168571948523341539987154041076656653638670674315131501471460271002607602314445730986852959077017955808150475225682877460795310084842371064496941091742326256911814951900987630573470075519766071331427325442836654551253905170072857861866777976054756599662536)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [766340219912673979609432195829295815770375436719532117,11419342833965022030828092307668297326356539481,93546810197789328100984660694252189899819427735727,3050424504739119251528302045361,167502525477797944032098395521333766323,766318296228415371392135803202909072873121978462415028,20771703161649420750135955948218551,137392573273682346831527014508574990079590219393208,3451282950636873798941641713131380896732993165375908261763468313929919,6277859094678139976939924202430767375039526112921478670529,51428123516135114557072113778781833373657300085759875736840450,51428246055913084287621763863906217452375293152365294960519517,233350282343354756218890638,1159804610209438575586468366589166977460625,421300191690039986484197489573119733488710323766238107996288461242,8544983077328913094581327489231033048501844415252650041946017967064628342202446639860371944122879]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1140448032098599603095547909426890933421113170540955220681790436783851316006707323413356042564982511412017916971016245371993382077533571286537509310917811026089304470391217093823695845828075029403357984856090559077654402374666677361612367481126970639063657649780173932496259232135436331932279042924230441107637704548231524518758931085142930122625212488179903988599328781346304559554384477454652330744231566266224653859751400380087743539045517976847763341954886872896598506436909176988853980925713345684523050127010087904581289231122902844979999832952413980397830535040680127254996350616978823015593358209227705018767164699175012822898012927933131539252492978438384123609234048539149692615046465405269834265030794393586736434838465650326009880321468934037532620547478904369795880953033677537588417100673397020045631850588112479620020821110294846614240863460991047983826066256956864776747694266554374423899945971123569496163532762772826162731695830845162196970467229851136799875971905401862479642934611670917917677348654563620091780364435134105596120430646467029505305903721113771166735598415300117124607913415730643051210541525250657476749670892305084983208011945749483012968643819608703290527232462786558612264294300183073714290588450940756663948607308780940109417173697952475494230646161564153774624576516436614121434988848886529572622185532664783348411651636416812898101011453840076566887668171402712972243683896969635980736664994630441420111697859979284347971575398769860639295198843275421864832667044283694978180037914077819838991992087734132605472608080768479271977794989389024502732112215024408875638155121834974957859279581573981330905265397166014897014186412975313383971164171059372624640117418836033082557217887788779147961662806589490993358401161653645423233861221755509850778474422223161312993476705967310582732083552210823480859715325934994657774352410259125872643066170132060099825524999310483114702352463420639373909755273101709489346335376867544037699023523998822064830089795532489247046126686656822983425935649098312790432287691139398545188670881938138509771561184908829443183032058382284192703114289231181109253369708311224773312555395050548848534111077512816526549419784047253678504697034534329092774223217032324182721667905884469083176711012983117547606675409755896940148676205924008165001206644937607624568463078027733496117544658176745144375891236580921241037419553310448239859976836660589803885192437536441931342859879480143405427220672171033956750051488524949991798134093042139568274634429731364505985910661771824306577442862640568570848258839373908170280955133804631532574438127304558469066630110488365846400656534239422381153178474783519664527077647286631534221695914419589425931865090915381865486255268797360686757268725577663885453351779294334915508169575308992070736329992873228835103614183890190057302786720)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [37487062855397693565450,6277862067372202671828828596668239435104405893590100486672,83767923236482571291347218439377003460788119884007883322337831,30830530399284500495442688662481448,766332913118111171447821117934274923373642405775845929,5338694783254359059944527969783587627823821010722506993175103085652523,10385792183277394244725372342643309,2297896008576269410524477958790,205376111180572908448973145806877764257,51428246220538821192049013257522123488253809122659846199388835,6277862067372202671828828596668241854874866794484433103536,686226827153265224018716413455376412350776284140378697145246329530,421300191690039986484197489573119895757905179222695951041949379270,2535592584786602451478363679447,83085512767594247349213178063123262175,28485141916205460663008,421297581372121008805137752295341578538006183260452595146734086882,28272802091830602048787283716840536711826342926209586602774145963449035491,93547211720097247156556883806697119602153774033636,6277859091756028764755825677018733876184585748574650149606,309513494963274468324977385,51428221688655085104159138991606599963119338069021931934755565,25151356591633120091309050243623663,766318296228415371392135753679258887412597421777890032,83085512698250257613679501540418431731,77103986350752824675209187641657502453,7870416793151525603732425051777785,64474698045615839901303112747602193213,151550166658241963561844463319507184472,2268180606174307294660212992860,766318296228415371392135753679258886133557531392093024,3070196483124643542324197960545,6277859094679567257301731390994692697099198357665503161187,85080734083962077393206224299293125478,3451281303524961594689493671636885634490369748760118721299659162561390,25317301314020008175826852520709729059857345918084180682962071302357990455397835484020,1393964077109093446215409303023435153582965,20771713120781208719706352862014328,93547211611202901652201208337181097570326535383929,3451190793341484836882132032311906502367122240659236234415523263982470,766338759124834723619447108534060272452379756241267682,766325604004238192208568465540742309306234775920880611,421299188236497716913202303815518185944088801455781029684417309668,421287938640317973252213382850574524214736601642973166547208285157,766318296228415371392135763588823830811727165354093563,231612340821758543018099102450949097874399078169795870249710487362880502541311]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 408145225881612005860488959219945022444748515782957773334645176454740726027964296413157370810761407587714246708917117960380637578265049048601147937630076951001152553871846683295747139781487787642777192092556869639154387324579988186242159894927825440196705985579910758061733065705049542448048776331985793553169226682531763661907970618259980653486214355139080118299954792307266923047006677609176954081947802074898647303342298881970339503752699612798157461192996964642949175694748816190380440358881587726827067393265539357772683847024934155702658493118093227027284268556520217910752710313934186771876177164798727462454560018221201505111048768296471374073225885021485613721851461698247469954619615122492725561426432254142379563214063233966154706109283196179607701314368180473916070557869946368602272226643684234556826206406488083334292392161224373345161527562466732816130461002021805514099879428048436857503322327701870905865275110801023076624132443443125912892740360070209373327724878454036307927058665053082037009051723197728565534631454113922509031039008297343729744954121690586398121222901740943868136211939225541533862087859679345258708663087766213948672844023893349231898077834092985712147471017254985457803628732219561130766952609789501937966272474149492178217180400966956903742014137256583644209683380814131525636996320980154048060431211793263234934621740648856260909990150341550013239772478533512626686090650951735381693148681362185351799462879121764594877151531216990730694185289070846251621697720688262912515085385943810590477483887591201628760157673379459023219041680512054619027726354637881871127558299525592583145978506271016103277389440516269533777059517680606837944213671331892855020903245515416228871969264726576992453108043773650441904523567608292807469587815980158522220104761883835628149206349107320029564148453367146817575826640212256750512631456574803771067431009009682121562125795056941225507060069529385021561308313974843875216861356738711889473695193368536898161659445296622595557652628919587506200278953950094221250638420578643265223504710342694347395235948962717526191976984372420966009693333828508076918268576403110309481290426200358107458599870071150327207733579907140686796138290176447891649835310727956734324036611610616025730802122019129162721900539903713164981689216265378819839253689921092869519373026362888703316673804076842398057133641537081360691073261308674907298034937300602487828378799403721019857600552681112267988262024443129648296650739824589228821843699810349777635662309719209605981308933553562316020372036099995853541265631177715996308756943464073958432941740989947646155203999008335820142362665422753354084313391823627678568214915865504959672676026946791319077789309894003244529238861565567802551573045574770059870942554151886723505380878612400334267695411823918440285767285117370795658323623455652992495475902515389114835092242768287531119570445690243135131099085869163183581686853268962475403935153077258119473448335093728323658740176245764517772292795826717415970979497039436556660248475664425182822525)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [421300392557295518857981964993466464984195262630184916336482659404,2179007819572186580172700560461,170159358569556499699012072534800116815,51427633057696738021292297666687228790657382740336758394104912,766318296228415371392784969070497711723060836770950225,6277865077335092390989690478910050752485898245301006150738,6277865077336965686256797507962288965771801141341932923987,93544713895070235765720814164412126604561827146836,51427633057696737932078420525825900461405069403473321729109077,93546988854228649924393608111350762415269638351958,766340219020611501237750502383024252328185878623464535,6277787242873143877758427164309321565221953448232042802264,167502525418376822147102688461461040217,6277805210574273223878903560470090611742705589164214496347,421300393317431268252147065422336511804140712745148078977239657564,421295170008651677870426502490154481975670095323951979433672748126,93546096633836659788725222978113408120801247931487,307100217071630415029644384,51427804804954196498101876179466866220929370633348834628381794,51427633057696738021292297667174056146003248216414646642846820,51428221706609631826712250146140601489661520202830050818960485,6277775265867002943557027178880704519493294975660376632422,6277775265867002943557027178880702101051359936043321568359,51426750331286098718762619646269400756701335213885924429966440,307104349142302925969206377,6277859078601621971746503814918927004383275906658851007594,51427633102600645478906261870061775722399345941367569329335404,6277859090294750134876243045380559529097141076523067288685,51428221697628704265313851713778958192619961047044345342372974,6277859095045790285534720642245379284120777980075536985199,6277811196886094801187613510628591416502586951613633965168,766340221295320181918330830604510052968191530617973873,766329988509150184917323136024824824176487391055752306,28272680767130871832442532388807522850020186381126263783874852306382400627,6277859081524625246408309651326296669815841945970716093556,51428221688644853700640791475580907525912969325219328000699509,421295773493228504942860202663845415366908222418885688478188088453,51428221667685458585873841534438124490714444904443430365998218,51426750331286098718762619646756267722500352197715414838848651,15542781570877197579178372429810136461162878440718952162767172461044594775731427126515,3451190793341484836882132032311906502367122215265743472437735352741158,93547479220145284019678906766096075732984079494454,3525793483219680904740319931704,180784175798904427588505267738562014521,766339853645202168512020951463025589372726208000634170,766340221518501862463590237880321719641333872413027785,93547434923551875809248854118783619966467323637225,70000501422468746722635453428932939357785274285105442124876788377080326880298657125062522081351839225,2967264598913228077995720267649678962220391928816603377149,97343004483107687164492163035334036656457126250589259758991137810685790883509140890117255113728830975]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1475869028249793213820549304535849374617928788051570966622606222950484275887005575308565288046121695948767589337056272923020884713486804260447165871982598997618677305732698809247424612895443108123333967028273325933395188900729007162260413408703325945072042011222180474634608113349809429128811159877517269144000987321147009769207300337826337763335194036758824636388939693702229089390716685574642711682748674653569145069667909188582656241772418965031786560581444772205064608003745629708151216270541686794197700582917368024868881508745217770540223626027462167709366047597971413389372310691056136176655674463449893260628696651654543463751924493185571554994969536339606140624909502857682093351846516602130169838529321541650176736364152738953044527911276066634223992272591888158061515254620744784163418296904313050501328414720554403574288838391752245680726991406649489398711841086525966033131956903575018415131339256255096018560363138492623556808640710201352155578902079979298467187522039646457184704290509778114904769439485214174807601321890751306327799885825088294848449710061453427657812365605128129718191194139316325280952912674606939809394729841774234227693051548910230966497845944310548218822943225997498938846258760121863170260631816352656731923578215732753311032213164293862317634229088973776767087295165879712294275214425673174470187365051240091416005567914108124673309256825263888212757709256671437856330478033073092933247208636494075854179112989219167570405782320608651122818744529137643223446638709010633939958399242083822524590008261640051820860823540852650800300498250466405110846317036523992806615465188654112402429944694322622256748434576516020903925795945036522787825524364036833748897008364453048925266882259762275465260246711725867015671989700950313278979142471405816341110581006057475482702897056683475419678571325267228060331148227776444323520148975759223445571427755721209836519533410048901160963369206002388849820089257953859294334085695437112807364065647340731274532904973177037184599762676001549197475002214121802460436119130151671530289333124472119160913267826181305522189213295292173749323334077166414294519460662791998783939440379273785269510912239457090691005799507496716499205930110497274624748428737935448820479551308053657309707412648758009163005806280569050346766682222749593643739778416362535691189244914232601257162130954893943569372040775594698685984615782083637769187989690004145454511461357199775668268637589721586849525860621471303245122039767184036992087910140156192590501587167453570984057611639760082198362135421045892276619857337834458985569955294956700658618326688559010821177976133238770482424639917266485813869722928389359197246107099759412339351047854319367571248475292312193790565018061456990223961977652083166505737549460902538221221339050578013630163707906787945331566793136398088841924962234677256733670390087732724789427454865692080846887133278761544971211630211525930061412878795056895405981983765353691162905300147504263869588085048300065707330526544599145420600477546216533)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [6277859081524625246408309651326296669815841945970716094003,80427868112026271033429461187517263655,11419364577472520380668044884565896475121725372,80427462394501090957596725452319895488,766340221295516188549766946526626192889725890518757314,1188376219955609673298780816920460418748536597833658308,24989077542822864854470062235627461,275660765694750343681978310,3763492480380958378719895531463,3763492480381246622294750408649,430395450176852902573912012,766339853645202168512020951461812088724552502912397278,93546096612058588305785161316457433236371989376993,51428221631767594212992428464903318752053295517697547515113471]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 711291778378372894450478041010016954014723235732758090606836361992654038830528750320736223130483884735074111746541003872626171436076820230331489749794251857883655467503748062528899899026330085415695087876025386930104784576152832129928828963285745059385428504800644539557418708543239959277249687206530020031683151882899338104063050371705410860787644072957254040634905401742543133151294527050695301675891937817461788391949963167612929601517516170898493343398405052135269078284765958954659031427618983182978992744666272584426714387287089638140674878765923352123614161704862711117179481013209503135453835795519938437016253688991765131312530032344445770761901387697196203296598246670901123719592230815313119422227610408620489745428607146184902259946832063222697321285383817480877912028404930379517792012825192264369470549039977288564563189116400268308275735119951305939737986036175937599676681392115314503841758218247569186394101584985843353470768217813034888205962218689557233250363886788647380805583371210268034630209754347090505716588611880650257077564098637479815246384158380830815609336343252996992577767120231757779987690024184664844825962442433456006814556777755961006547876681208720440616838659306845025433757647656274514130713002113349282709953756513958427118860696550312525372018338646227760812431518649013137201778676628708900828170292198949074950581392631865000597464042164580695594821943117652820156066216414407363574972402609079545594980566585020797938676634068526010298542920416875417358864188983716444750316314182081201773013250262752466502480657782208848264122188412512117073228804268464582783214858771987550625985570393383537001494188831308877956673805228360075988755217311238611801782949871452726275186336616567180823681142089043968993812689012199002085330864854802931417244417201838664760317531842371892573956267081482306330858039448444798187833845567218936190792441953049086514774190807700418702151705782525784566670462270312386004686345022701544513511973926088182713577020181716959719430186295489329573607745290819839677074730332284334827654613914400281211818414282676737613745586744397516758612206157989905625382399997278612236958532887584610152226352351329618532640140051528761280716470718618544405736807396070465324769768268289460421038857774510820434829739591005862943938909094858558046214095861805125541988060971742358318799974990078901282552242982427759617153075467409989355498575934249413501941741242832017974153805335061088031599409036200342756267240926899242015536045771329023825669128141390395626960885497793182726188651020745964233878297644261267006375380601725698541773740088863114963830590552039235320044252965617855461916055285519385231542436182417489468110999116654683374336556231359139197601758102277226599716522925437582498013248210972840731513414646987541224092784413004)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [6532578449208264075276450198204059060549196023839080680433815186429601661158592796235996720696061985128853578,5397411973904166317178726779304933070694133837,167501227245102799843663762148797362303,93544713895070235765691103603469583753525234937996,372361697308260779380486384,459410260233473153438724337,51426750322304440094264328961089503790246040042596557067694322,4129922732009502920716380975347,651696140533979377434634761936473099099587525722962279438440902902,11419348243918908175621798642584739750247575801,93547122615117774707294595141275915949056995012858,93547211905210854761547407930772906045035681067260,11419032460553177548942788758045236009067000062,766335103764880843077536848921739331167056186819653889,766335105638176110184565901159952617069952227746427138,766334739682947404291287810248603189702282985598267651,6277850114117247463766827660546060267038878234662409777413,766318296228415371392135753647817517700610417004818700,766318296228415371392135753647816337072943304482205965,766318296228415371392135753647816041780896548774261006,766318296228415371392135753647816041816951731924742415,766318296228415371392135753647822535178952073039098129,3855693661341181808610635370826656426433340416934514581255158755701012,3855693661341181808610635370826656429029558170844423866994553646526741,421287938640317973252213382850574524175093496868218586772072608022,3451190793341484836882132032311906502042554144005597720444599116902681,4179213021346989486146639551870891999060255807162322572278711576211738,510157839519896177508134710921739746008752947355621256979720810780,6277850108636616323775941717282242144352816910952662741283,30039851292025875087752939644661915777889650511771824417475628568930726182,3451190793341484836882132032301014141039990245758061761235654795637034,2786652440900365332484288568431652277920115201812763816241989095636841663059898675,51428148086959102009573591875972224590293590312840206644326710,421287938640317973252213382849242943063218260128751878463069925689,4179213027172287031123910433809767504781971695032792191773037734703422,2535573237251068093543806972224,3451281303524961594689493671636885634490369746341380467355187963932997,6277814188213455954620346220324304617953131993604103254348,93547390213171121333302262739067200291578484011341,6277859095045790345403811265411971363055097328645973651793,421299991926303978249683551806564463916621818312679264945719128406,766318296228415371392135753647826520522368520826564959,766340219020627838114595065121620547176901932133822817,827662430909742889703281677490769537806691,421299389005760348234604181566281849250472312335110639939321508197,127326466628626002568629226945004637889846299829269138930414068862761271440778852865454452,3120133657903835975304173005256673452537554537715539291925328727142949430890672515,11419032457894315889360543395287808954017952135,766331450902849994191922973727554548729471172936642971,421287938640317973252436455656050194585725360184736928435153580446,15543218858804423799612373572823600058369280450110003863960287202535468603014917829064,6277772272711605061153534162272117348446854026490472215027,93547211807209533088317130453321019104686436168180,127329927467111190645979125589234258145489010398134572477113307910217287047005615315268095]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 28932033716316590685003031149328860911350163295910878357389597926657569103090894353781390800943467652710311309876319327438806643646320442610302892369239151521737205596089158658864282831893391706132126041327581816546535150397714579911456545152018124721026112241691975259145307796094852151920992498824864997460529885481490901180982571284590588951663754876673345695295424060275355013090443437196917294142242845362850927963946813952205663903040559948866314980105160699880869884585539076519799649889556264483047919619699135402234958054779475231879782188680247705217055624171583233932486468411347556902617452970604170828724833961937752411074939179173539469213847156990549946223812730184158674560614614921040793753187092218275285400487488644802433791488420521036137036987597638664950526750407122674203620775383842812370699930979721836319681081222398645920066938170518860927859624202387441873168684423676678791099553931874317392771790445314559131285266801418708247856115045440485616790546477261813897754641048624040095787323195181055236382422798424348717614352056096523925701599640171305564606637877407755124378629012123370549255358231904770146623783226870485248112574670024671032085947263619475045144780786330055228362130284696240395432480543959955932610884930658249007500265823121409640728018488866965756150384750375058983943084509733576698545505693188335579470211825098105767199104569955960774977485218139736090449430374317658145386934324031229997532661038433328947756762381879965914314994378824442621222953644734641407381647077241674749582263847588276404571560134194885394954381668368182735635096263906720296475424396547323504515664989310918162745397987882185539432454898822639114341384078278313125325494384566638558567862860938616290937972024395574365794571489890846608500066026624993469159300643272615072087601846116994514313359009342985541186233089264672502360901231858490727543261853680863259762868072340605124102688400274126642191615245418044864177304437927749381997574151579445752473336507037348501969683012657661278889558139869489679127001977145660908956421021178991023576596454867483827414879216968018091378887926168515326942826875936471206132714556426545551624732847047865187171738351343245163794330195416642335689425658106110402575256707103911867123313320165718819246672880814030090038407825387017333464860152988825833129778250803522948620626645654119063371040025862194039223539548477611912689635678165303418159913813686556910031906686735610048834332293583157407237053059177772363420535744309374864569871799787119443400948977770462903677229610378667243726786101305020447030488443942145736371163321624212179384701426683879920753840473425352127071516259314727495575774857119372794649447720801647702153379259445110544328158426297450096751944834949238959177827393806266572234076141602938761153652791467858043669661741145273064790011505650336826260694844833997381173902801242754091726798895623896371458065328162156824816853400774311291449951538460635389547713848199150735665600227741185823406380551066773490841432575238082357220775243314909363464939978996241179180775821487698205599104800832592197361479859438172893612430469968101302778456969939462826697512236800950538451380887621088323186347311219679056184399035474029231140257355833277410626687982559573320588478028477009221173113)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1393924860582802232587956957373200642519984]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 433 s17 12800 (Replay.Compact.unpack 433 12800 110096078422422007421121387085145473678359213752860866392619839430120639024091549839827337278373338041087536431136303875238398978848692046633794766245349694444691130777520057807635165801854783928271931360797242532752876130483332307086817693437854133074099733680004096880144101798058868411275106396601199501534960780971782454583995445318778149312236553195529792321028346603881107735800661838285193123565870927765146339202231203400697792020851336361716075436341619303727831470324234399470988054940908331966407467140068562035461300510757738798032413728667324630561366627238980308713964429073350612753615709316340699433593719408467741909914725045016335454240822463900705832873587893985867951922386180136434333139992131339763947134687916568958066682534590704089235478826308430150264030399723261271115824830102281553133894809089551622664916179220066663221997524928171210584562049531536439295237651899087967292786400647881497880497798135206239498407772190015690661728432842856322812480823425948953582846219838515269205355743137019006647690491278006500264253648260372086956527598047950016788025382685652505793710681428466953056256535101820555337399860325054659013870070199536444908385663000885867124827392151622886756984882466940799743136647221246126514876433918458387253317061163385630979344528334443273736085016414530079267152554027235687396455346013661965519316911857113150403594035724018163175450410027609146113597741397826792734106117194227466111049779450727993858030381105529271715239020861726496106855849037530884621363060237555471581271177645451267586325809315328649898857388526826703531435639931278305704178102741131146131957195637531200935362284215899496686026389482460938757873871862223155669764689670401387372253936739785457252402615957013576356481635777834394061906299532128240734695027150158064023683211810669232934609376021335243938942402064473100117955559835558329549664167233378423203464263286934801537313668959553027693251552099597617177235044913649059641030332104618414767977049127649912497648553358027085534694332673001901391455501196792672215019507214954679370281542348075636111525116623660572516366831198757748908798054694612258380036968421345180232300993925733959511837492129297482462528520415485965401817783626880636022317911465489245964257856163451547636142202781536440905757541650172140020149195518132416771438992682677279886457512131083438836580621081309613960)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195436329011134867958617276951243459217563775881335627640209408 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))) 13232
  rw [show get s18 13232 = 115792089237316195436329011134867958617276951243459217563775881335627640209408 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have bit5 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 63 = false := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 93 = true := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195436329011134867958617276951243459217563775881335627640209408 : Nat).testBit i → i=45 ∨ i=53 ∨ i=126 ∨ i=157 ∨ i=169 ∨ i=180 ∨ i=182 ∨ i=187 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195436329011134867958617276951243459217563775881335627640209408 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195436329011134867958617276951243459217563775881335627640209408 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195436329011134867958617276951243459217563775881335627640209408 : Nat).testBit i.val → i.val=45 ∨ i.val=53 ∨ i.val=126 ∨ i.val=157 ∨ i.val=169 ∨ i.val=180 ∨ i.val=182 ∨ i.val=187 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
