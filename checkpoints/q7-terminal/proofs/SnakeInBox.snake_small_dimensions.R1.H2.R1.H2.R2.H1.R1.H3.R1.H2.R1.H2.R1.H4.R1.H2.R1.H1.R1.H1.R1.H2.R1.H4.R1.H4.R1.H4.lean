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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (.fork (leaf 20342374440963) (leaf 37935634227203)) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 1105927)) (.fork (leaf 39033266823171) (leaf 39033669476355))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 40133852209157) (leaf 92918464454789))) (.fork (.fork (leaf 92919001325701) (leaf 92919001391241)) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (.fork (leaf 7379382255801213173892) (leaf 1138699)) (.fork (leaf 41232558546947) (leaf 41232692764675))) (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610027925635))))) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 24740152582149))) (.fork (.fork (leaf 86321394720901) (leaf 112710479126669)) (.fork (leaf 112710479093893) (leaf 7527046280383705464964)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 81605370723237347941498886)) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759))) (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6493974569610265067656) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))) (.fork (.fork (leaf 12645793161219) (leaf 45631141994499)) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179)))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 116008477155459)) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 29138736029715))))) (.fork (.fork (.fork (.fork (leaf 46732801122323) (leaf 29139004497941)) (.fork (leaf 29138736029701) (leaf 46732801155093))) (.fork (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)) (.fork (leaf 86321931657363) (leaf 117108257235091)))) (.fork (.fork (.fork (leaf 117108525670547) (leaf 86321931657349)) (.fork (leaf 117108525703317) (leaf 117108525670533))) (.fork (.fork (leaf 7822230218758660702340) (leaf 1237015)) (.fork (leaf 30238247673875) (.fork (leaf 30238650343447) (leaf 47830836387863)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 30238650327059)) (.fork (leaf 47832447049751) (leaf 118208171532435))) (.fork (.fork (leaf 7896026202252887867526) (leaf 7896026205551422750854)) (.fork (leaf 1253401) (leaf 48930482233365)))) (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 119309428007061)) (.fork (leaf 119307817394313) (leaf 6789122479188201341064))))) (.fork (.fork (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (.fork (leaf 50029859659795) (leaf 85232590957988797898440714)) (.fork (leaf 87421711769747) (leaf 102815008792731)))) (.fork (.fork (.fork (leaf 120407194837147) (leaf 102814874558611)) (.fork (leaf 120409073885339) (leaf 102815008776339))) (.fork (.fork (leaf 120407194820755) (leaf 120409073901723)) (.fork (leaf 1286173) (.fork (leaf 121506840682651) (leaf 121508719730837)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428)) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724))) (.fork (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)) (.fork (leaf 1302559) (leaf 86440483642843358226989070)))) (.fork (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)) (.fork (leaf 86441664369572614550765582) (leaf 86441664369572064459407374))) (.fork (.fork (leaf 122606352326811) (leaf 7010483411371519295630)) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))))) (.fork (.fork (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (leaf 18144022437905))) (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 53328528744465) (leaf 88521357631633)))) (.fork (.fork (.fork (leaf 106113677910173) (leaf 123705863954589)) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (.fork (leaf 123708011454623) (leaf 106113677893785)) (.fork (leaf 123705863938201) (.fork (leaf 106113677893777) (leaf 123705863938193)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123705863905425) (leaf 123708011454617))) (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 21442960056323) (leaf 23642117529603)))) (.fork (.fork (.fork (leaf 87650737709102135901454371) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 124806046703747))) (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 29140078338083) (leaf 55528357404707))))) (.fork (.fork (.fork (.fork (leaf 55528894275619) (leaf 29140078370853)) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (.fork (leaf 55528894275589) (leaf 125905424130211)) (.fork (leaf 125905692598437) (leaf 125905424130181)))) (.fork (.fork (.fork (leaf 8412526040113556504708) (leaf 1368103)) (.fork (leaf 30239724216359) (leaf 30239724199971))) (.fork (.fork (leaf 56628540203047) (leaf 88859811084653856798556166)) (.fork (leaf 88859811120682653817520134) (.fork (leaf 96218610196643) (leaf 127004935774371)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 127005338443943) (leaf 8486322024707295297670)) (.fork (leaf 1384489) (leaf 101716168335525))) (.fork (.fork (leaf 101716705222823) (leaf 101716168335497)) (.fork (leaf 128104447402121) (leaf 101716705222821)))) (.fork (.fork (.fork (leaf 97318121808009) (leaf 128104447385737)) (.fork (leaf 128105521225897) (leaf 128104984289417))) (.fork (.fork (leaf 128105521160329) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240))))) (.fork (.fork (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (leaf 1400875))) (.fork (.fork (leaf 25841543503907) (leaf 102816082665643)) (.fork (leaf 129205167038635) (leaf 102816082649251)))) (.fork (.fork (.fork (leaf 129205167055019) (leaf 129205167022243)) (.fork (leaf 8633859947400709554314) (leaf 1417261))) (.fork (.fork (leaf 33538124898341) (leaf 59926403964941)) (.fork (leaf 33538393350181) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 97318390292645)) (.fork (leaf 1433647) (leaf 61026184060967)))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (.fork (leaf 97318524510351) (leaf 131403519221931)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))))) (.fork (.fork (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))) (.fork (.fork (leaf 1450033) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 62125695688721)))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 106114751783081)) (.fork (leaf 97318524493969) (leaf 106114751783057))) (.fork (.fork (leaf 132504104607919) (leaf 106114751766697)) (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132503030800529) (leaf 132504104607889)) (.fork (leaf 1466419) (leaf 63225610018867))) (.fork (.fork (leaf 63225475784739) (leaf 63225475784723)) (.fork (leaf 63225610002467) (leaf 63225610002451)))) (.fork (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))))) (.fork (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 1515577) (leaf 31339772813353)))) (.fork (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 66524279136281) (leaf 66524279119913))) (.fork (.fork (leaf 66524279119897) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 136901614182553)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105016045559979) (leaf 105016045559963)) (.fork (leaf 103916399583387) (leaf 105015911211163))) (.fork (.fork (leaf 102816351084699) (leaf 138001260044443)) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)))) (.fork (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882))) (.fork (.fork (leaf 1548349) (leaf 33539064504365)) (.fork (leaf 33538661785629) (leaf 68723570810925))))) (.fork (.fork (.fork (.fork (leaf 106115557187741) (leaf 139101174472891)) (.fork (leaf 139100906021021) (leaf 139101174472861))) (.fork (.fork (leaf 1564735) (leaf 34638307647519)) (.fork (leaf 69823216672815) (leaf 69823216672799)))) (.fork (.fork (.fork (leaf 69823216607263) (leaf 106115691405487)) (.fork (leaf 106115691405471) (leaf 140200686117051))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 105015911243935) (leaf 140200551866543)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140200551866527) (leaf 106115691389105)) (.fork (leaf 7121298999747529801888) (leaf 9445602264933595545776))) (.fork (.fork (leaf 9445602264933595545760) (leaf 9445602264933595480224)) (.fork (leaf 9445602264933327044768) (leaf 9445602263833815416992)))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 55530236715013)) (.fork (leaf 55531042086981) (leaf 55531042021381))) (.fork (.fork (leaf 125908377215173) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 125908377182341))))) (.fork (.fork (.fork (.fork (leaf 7822338331541218279556) (leaf 70)) (.fork (leaf 198) (leaf 4899528711))) (.fork (.fork (leaf 5839052807) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)))) (.fork (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 13490512007) (leaf 14430101703))) (.fork (.fork (leaf 15503843527) (leaf 15503909063)) (.fork (leaf 14430036103) (.fork (leaf 15503777927) (leaf 69521130762156212991049862)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 57729259987013) (leaf 44535120453641)) (.fork (leaf 57730333745223) (leaf 57729259986953))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 110514274869385)))) (.fork (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 114912455614601) (leaf 128107668906183))) (.fork (.fork (leaf 119310502125705) (leaf 74)) (.fork (leaf 202) (leaf 817072465783336024931681452042))))) (.fork (.fork (.fork (.fork (leaf 13893214411) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 15772278987) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155)))) (.fork (.fork (.fork (leaf 70730204155725631133859978) (leaf 51132727140427)) (.fork (leaf 51132458688581) (leaf 59929625469003))) (.fork (.fork (leaf 51132458688525) (leaf 114912724082885)) (.fork (leaf 121510062301387) (.fork (leaf 130306155323595) (leaf 114912724082829)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (leaf 130306960629963))) (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 44535523139655) (leaf 52232104534087)))) (.fork (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 114912858300615) (leaf 122609439695047))) (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 1712209) (leaf 53331750395977))))) (.fork (.fork (.fork (.fork (leaf 62127843418185) (leaf 62128917192781)) (.fork (leaf 53331750395921) (leaf 62128917192777))) (.fork (.fork (leaf 53331750363153) (leaf 62128917192721)) (.fork (leaf 132506252353741) (leaf 132505178579089)))) (.fork (.fork (.fork (leaf 132506252353737) (leaf 132506252353681)) (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360))) (.fork (.fork (leaf 8855378520966094717072) (leaf 1728595)) (.fork (leaf 63227757764691) (.fork (leaf 63228026200147) (leaf 63227623530515)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605092909203))) (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 1744981) (leaf 51133264076821)))) (.fork (.fork (.fork (leaf 48933972254741) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 119311307530389)) (.fork (leaf 121510330785941) (leaf 121510599237829))))) (.fork (.fork (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))) (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (leaf 52232775721031)))) (.fork (.fork (.fork (leaf 48934106488855) (leaf 52232641372183)) (.fork (leaf 103367511432038939215151126) (leaf 119311441748167))) (.fork (.fork (leaf 122610110881991) (leaf 119311441649815)) (.fork (leaf 122609976631495) (.fork (leaf 135804653068487) (leaf 122609976533143)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 135804116066455) (leaf 1777753)) (.fork (leaf 53332287348821) (leaf 66526426882133))) (.fork (.fork (leaf 48934106603545) (leaf 66526963769431)) (.fork (leaf 53332287348761) (leaf 66526426882073)))) (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 66526426865689))) (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (leaf 66526426767385))))) (.fork (.fork (.fork (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (leaf 123709622493385)))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 8265118743802991411352)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 51133398278219) (leaf 52232909840411))) (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 121510733373595) (leaf 122610245066955)))) (.fork (.fork (.fork (leaf 138003676356811) (leaf 122610245001371)) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (.fork (leaf 53332555817045) (leaf 68725987057755)) (.fork (leaf 68725718605909) (.fork (leaf 68725987057749) (leaf 68725987057741)))))) (.fork (.fork (.fork (.fork (leaf 68725718556749) (leaf 105180088500219139439820828)) (.fork (leaf 105181121517887267174711324) (leaf 123709890978005))) (.fork (.fork (leaf 139103322218715) (leaf 123709890977949)) (.fork (leaf 139103053766869) (leaf 121510733455517)))) (.fork (.fork (.fork (leaf 139103053766813) (leaf 139103322218709)) (.fork (leaf 123709890928797) (leaf 139103322218701))) (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139103053652125) (leaf 1826911)) (.fork (leaf 69825498701915) (leaf 53332690034719))) (.fork (.fork (leaf 53332690001951) (leaf 69825498701855)) (.fork (leaf 69825364451359) (leaf 69825364418591)))) (.fork (.fork (.fork (leaf 105784551419033653416149022) (leaf 123710025195735)) (.fork (leaf 140202833862875) (leaf 123710025195679))) (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (leaf 9371950412022486253726))))) (.fork (.fork (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (leaf 123710025212065)))) (.fork (.fork (.fork (leaf 123709622460577) (leaf 9445746397716005191888)) (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840))) (.fork (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)) (.fork (leaf 9445746396616225063072) (.fork (leaf 63228831637603) (leaf 63229100073059)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63228697403427) (leaf 106993846205060452603936802)) (.fork (leaf 133606166798563) (leaf 133606435234019))) (.fork (.fork (leaf 133606032564387) (leaf 1876069)) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)))) (.fork (.fork (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)) (.fork (leaf 130307497681093) (leaf 130307766132901))) (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))))) (.fork (.fork (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616135) (leaf 57731273252903))) (.fork (.fork (leaf 56631493189671) (leaf 61029808136231)) (.fork (leaf 131407277777095) (leaf 128108608413863)))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 135805726941383)) (.fork (leaf 131407143297191) (leaf 9076870068535266394278))) (.fork (.fork (leaf 1908841) (leaf 62129454243941)) (.fork (leaf 66527500755045) (.fork (leaf 66528037642343) (leaf 66528037642341)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 66527500738633)) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (.fork (leaf 108807456308923179341512744) (leaf 136904835916005)) (.fork (leaf 128108608659625) (leaf 136905372803303)))) (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 136905372803301) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136905372803273))))) (.fork (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 9150666052579048063176))) (.fork (.fork (leaf 1925227) (leaf 61030211084363)) (.fork (leaf 131407546245323) (leaf 130307900137643)))) (.fork (.fork (.fork (leaf 138004750229707) (leaf 131407411765419)) (.fork (leaf 138004481532075) (leaf 9224444023324234498218))) (.fork (.fork (leaf 1941613) (leaf 62129722712109)) (.fork (leaf 68726792478765) (.fork (leaf 68727060930661) (leaf 62129722662989)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792429613))) (.fork (.fork (leaf 68726792233005) (leaf 132507057873125)) (.fork (leaf 139104396091627) (leaf 132507057873069)))) (.fork (.fork (.fork (leaf 139104127639781) (leaf 139104396091621)) (.fork (leaf 132507057823949) (leaf 139104396091597))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590605) (leaf 9298240007368016167084))))) (.fork (.fork (.fork (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)) (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292))) (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 69826572574823) (leaf 69826572574767)))) (.fork (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 110620845065368920025317422) (leaf 132507192090855))) (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735727)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)) (.fork (leaf 9372022478413690945710) (leaf 1974385))) (.fork (.fork (leaf 62129856946281) (leaf 62129856913457)) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 132507192107217))) (.fork (.fork (leaf 132507057856689) (leaf 9445818464107210014896)) (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288))))) (.fork (.fork (.fork (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (leaf 7852679251)))) (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330451)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515)))) (.fork (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747))))) (.fork (.fork (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 66528306159669)))) (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (leaf 64329148571733))) (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104933028083) (.fork (leaf 136905641320677) (leaf 136905641320661)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 134706483732693) (leaf 2023543))) (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 66528440377399)))) (.fork (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 69826975260727) (leaf 65428660215863))) (.fork (.fork (leaf 65428660084791) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391))))) (.fork (.fork (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 2039929) (leaf 113643749955258445950943320))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 9445854497302812360920)) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))) (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (.fork (leaf 2056315) (leaf 69827377979507)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 69827243696235) (leaf 69827243696219))) (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (leaf 139105067229371)))) (.fork (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 138005018665147))) (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 114852675792889672658419804) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)))))) (.fork (.fork (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (leaf 139104664527069))) (.fork (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)) (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)))) (.fork (.fork (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884)) (.fork (leaf 2089087) (leaf 115457138711704186634747998))) (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318))) (.fork (.fork (leaf 9445881518900173848766) (leaf 70927023841401)) (.fork (leaf 70927023841393) (leaf 70927023841377)))) (.fork (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023743073) (leaf 70926889590897))) (.fork (.fork (leaf 70926889590881) (leaf 70926889525345)) (.fork (leaf 70926621089889) (leaf 3162371))))) (.fork (.fork (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3227907) (leaf 3252619))) (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (leaf 3449251)))) (.fork (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3383707))) (.fork (.fork (leaf 3244303) (leaf 3375377)) (.fork (leaf 3440913) (.fork (leaf 3457297) (leaf 3490065)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3358995) (leaf 3178773)) (.fork (leaf 3375385) (leaf 3408153))) (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3244315) (leaf 3440927)))) (.fork (.fork (.fork (leaf 3490079) (leaf 3522847)) (.fork (leaf 3359011) (leaf 3211559))) (.fork (.fork (leaf 3326247) (leaf 3375405)) (.fork (leaf 3391789) (leaf 3440941))))) (.fork (.fork (.fork (.fork (leaf 3457325) (leaf 3359023)) (.fork (leaf 3440943) (leaf 3457327))) (.fork (.fork (leaf 3375413) (leaf 3391797)) (.fork (leaf 3424565) (leaf 3473717)))) (.fork (.fork (.fork (leaf 3506485) (leaf 3522869)) (.fork (leaf 3359031) (leaf 3408183))) (.fork (.fork (leaf 3424567) (leaf 3473719)) (.fork (leaf 3506487) (.fork (leaf 3522871) (leaf 3350935)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3547567) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975))) (.fork (.fork (leaf 3293511) (leaf 3342663)) (.fork (leaf 3490121) (leaf 3162443)))) (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (leaf 3342667))) (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3490133) (leaf 3539285))))) (.fork (.fork (.fork (.fork (leaf 3359063) (leaf 3539287)) (.fork (leaf 3178841) (leaf 3178845))) (.fork (.fork (leaf 3277149) (leaf 3211615)) (.fork (leaf 3244383) (leaf 3318163)))) (.fork (.fork (.fork (leaf 3375457) (leaf 3408225)) (.fork (leaf 3440993) (leaf 3490145))) (.fork (.fork (leaf 3514795) (leaf 3309923)) (.fork (leaf 3375461) (.fork (leaf 3391845) (leaf 3424613)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457381) (leaf 3309929)) (.fork (leaf 3211631) (leaf 3244399))) (.fork (.fork (leaf 3285391) (leaf 3375473)) (.fork (leaf 3408241) (leaf 3441009)))) (.fork (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3506545) (leaf 3391859))) (.fork (.fork (leaf 3424627) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249))))) (.fork (.fork (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3506553))) (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485)))) (.fork (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789))) (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3441023) (leaf 3473791)) (.fork (leaf 3506559) (leaf 67))) (.fork (.fork (leaf 195) (leaf 1138695)) (.fork (leaf 1105931) (leaf 1138823)))) (.fork (.fork (.fork (leaf 9663807495) (leaf 9664782352)) (.fork (leaf 10200743943) (leaf 10201653272))) (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11677319175) (leaf 11678048302))))) (.fork (.fork (.fork (.fork (leaf 12214255623) (leaf 12214919222)) (.fork (leaf 1105999) (leaf 1695879))) (.fork (.fork (leaf 14227767303) (leaf 14228185172)) (.fork (leaf 15033171975) (leaf 15033491552)))) (.fork (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16107044871) (leaf 16107233392))) (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912449543) (.fork (leaf 16912539772) (leaf 9663807499)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 10603446283))) (.fork (.fork (leaf 10604339230) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 12214255627)))) (.fork (.fork (.fork (leaf 12214951990) (leaf 1138767)) (.fork (leaf 1695883) (leaf 14227767307))) (.fork (.fork (leaf 14228217940) (leaf 15033171979)) (.fork (leaf 15033524320) (leaf 15301640203))))) (.fork (.fork (.fork (.fork (leaf 15301959780) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 16643981323))) (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 83572547584016)))) (.fork (.fork (.fork (leaf 86871082516496) (leaf 95667175669776)) (.fork (leaf 100065222246416) (leaf 9664323600))) (.fork (.fork (leaf 13892714512) (leaf 116557896908816)) (.fork (leaf 123154966773776) (.fork (leaf 125353990062096) (leaf 131951059927056)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 86871619387416) (leaf 95667712540696))) (.fork (.fork (leaf 100065759117336) (leaf 10201194520)) (.fork (leaf 13892780056) (leaf 116558433779736)))) (.fork (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 131951596797976) (leaf 136349643374616))) (.fork (.fork (leaf 138548666662936) (leaf 95668115193886)) (.fork (leaf 100066161770526) (leaf 10603847710))))) (.fork (.fork (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 123155906297886) (leaf 125354929586206))) (.fork (.fork (leaf 131951999451166) (leaf 136350046027806)) (.fork (leaf 138549069316126) (leaf 100067235512366)))) (.fork (.fork (.fork (leaf 11677589550) (leaf 13892960302)) (.fork (leaf 116559910174766) (leaf 123156980039726))) (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 12214460470)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13893025846) (leaf 116560447045686)) (.fork (leaf 123157516910646) (leaf 125356540198966))) (.fork (.fork (leaf 131953610063926) (leaf 136351656640566)) (.fork (leaf 138550679928886) (leaf 14227767375)))) (.fork (.fork (.fork (leaf 14228774996) (leaf 15033172047)) (.fork (leaf 15034081376) (leaf 15301640271))) (.fork (.fork (leaf 15302516836) (leaf 16107044943)) (.fork (leaf 16107823216) (.fork (leaf 16643981391) (leaf 16644694136)))))) (.fork (.fork (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 125359358771296)))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 138553498501216) (leaf 131956697071716))) (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 138555109113976)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.sepC 4 (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 13, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 0, 40] (by decide))⟩,⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 26] (by decide)),⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),(m.upC 11 0 [9, 15, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [9, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 8, 44] (by decide)),(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.sepC 13 (by decide)),⟨(m.upC 13 1 [12, 15, 45] (by decide)),(m.upC 13 1 [9, 29, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 13, 31] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)),(m.upC 15 1 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 47] (by decide)),⟨(m.upC 15 1 [13, 7, 31] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [13, 31, 47] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩,⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [19, 22, 26] (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.sepC 19 (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 23, 27] (by decide)),(m.upC 19 1 [18, 27, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.upC 19 1 [17, 23, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [17, 23, 3] (by decide)),(m.upC 19 1 [17, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [23, 27, 51] (by decide)),(m.upC 19 1 [23, 3, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [27, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩,⟨⟨(m.upC 21 0 [20, 17, 29] (by decide)),(m.upC 21 0 [20, 5, 53] (by decide))⟩,⟨(m.upC 21 0 [23, 17, 29] (by decide)),⟨(m.upC 21 0 [17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 17] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 18, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 6] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 1 [22, 19, 31] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [21, 19, 31] (by decide))⟩,⟨(m.upC 23 1 [21, 31, 55] (by decide)),⟨(m.upC 23 1 [19, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.upC 23 1 [31, 7, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [26, 25, 11] (by decide)),(m.upC 27 0 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 1 [31, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [31, 19, 59] (by decide)),⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 28 1 [29, 30, 20] (by decide)),(m.upC 28 1 [29, 30, 12] (by decide))⟩,⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [24, 20, 12] (by decide)),(m.upC 28 1 [20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 1 [28, 31, 13] (by decide)),(m.upC 29 1 [28, 31, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 13, 61] (by decide)),(m.upC 29 1 [31, 13, 61] (by decide))⟩⟩,⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [31, 28, 22] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 14] (by decide)),(m.upC 30 1 [31, 28, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 14, 62] (by decide)),⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 31 1 [30, 27, 23] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 35, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 0 [37, 35, 55] (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [37, 47, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.sepC 40 (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 45, 9] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 46, 34] (by decide)),⟨(m.upC 42 1 [46, 34, 58] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 40, 36] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [46, 36, 60] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 41] (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [51, 53, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [48, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩,⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩,⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 51, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.sepC 58 (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [57, 53, 45] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.bitC 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 7 0 (by decide))⟩,⟨(m.bitC 7 2 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 7 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 8 0 (by decide)),(m.bitC 9 0 (by decide))⟩,⟨(m.bitC 11 0 (by decide)),(m.bitC 11 1 (by decide))⟩⟩,⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 2 (by decide)),(m.bitC 14 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 16 0 (by decide)),(m.bitC 18 1 (by decide))⟩⟩,⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 22 2 (by decide)),(m.bitC 22 3 (by decide))⟩⟩,⟨⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩,⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩,⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩⟩,⟨⟨(m.bitC 26 2 (by decide)),(m.bitC 26 3 (by decide))⟩,⟨(m.bitC 26 4 (by decide)),⟨(m.bitC 26 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩,⟨⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 35 4 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 42 0 (by decide)),(m.bitC 42 5 (by decide))⟩,⟨(m.bitC 43 0 (by decide)),(m.bitC 45 0 (by decide))⟩⟩,⟨⟨(m.bitC 45 3 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 48 4 (by decide))⟩,⟨(m.bitC 49 0 (by decide)),⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 49 3 (by decide)),(m.bitC 51 4 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 55 4 (by decide)),(m.bitC 56 1 (by decide))⟩⟩,⟨⟨(m.bitC 56 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩,⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩,⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩,⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 59 0 (by decide)),⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 26 0 38 1 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩,⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 55 0 (by decide)),(m.pairC 26 0 59 0 (by decide))⟩,⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 1 55 0 (by decide)),⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,81369497767949,151742536912910,327691245096975,362875617185808,327692318838802,433245435105299,362878838411284,433247582588949,50583172648984,182524567982105,332092513292314,340888606314523,464033908625436,340889143185437,393666775060510,464035519238175,85771840229408,94568470122529,367281180872738,376077273894947,499224186818596,19596021797,23354118182,27649085479,55572729897,57720213546,62015180843,53959954476,57720410157,62015377454,62015639599,57718050864,62013018161,230917039886387,178140479787060,230921334984757,230917037920310,459649822396471,477242008440888,442056560644153,477244156055610,512428528144443,459649820430396,512430675628093,477242006474814,398961164933269543421546560,55572860993,58794086466,63089053763,55033827396,63089119301,63089512518,63086891079,34536232497912903700553,204530908565578,204529834561611,239718501879884,204529832726605,459650896138318,486040249208911,521224621297744,459650894303313,486039175204946,521223547293779,450852653797460,521227842523221,486039173369942,521223545458775,21745864793,25503961179,29798928477,21206896735,56109797473,59867893859,64162861157,55570829415,32174977212080062009448,208931102888041,195736424386666,208930563919979,477245766996076,490440443531373,477245765029998,490439906529391,543218612277360,490439904563313,543216462696562,208932176760947,204533593116788,208931637792885,490441517404278,486042933760119,486042931925112,490440980271225,552014705430650,490440978436219,427975384820241810414702716,244119770468477,230925091967102,226525971714175,244119231500416,525629111111809,512434432610434,525628574109827,543222907768964,525628572143749,244120844341382,525630184984711,521231599505544,552019000922249,525629646016650,552017925083275,31947657356,33021399181,31410196622,31409672335,31408623760,33021464721,31947067538,31946543251,31945494676,33020809365,33020285078,33019236503,26577834136,26576785561,22281818266,3664450022650534889795930886299,66311590044,67385331869,65774129310,65773605023,65772556448,67385397409,66311000226,66310475939,66309427364,67384742053,67384217766,67383169191,60941766824,60940718249,56645750954,302267762492004626020765867,274910391472300,266113224183981,266113223659694,266113222611119,274909317206192,274909316681905,274909315633330,257312835670195,257312834621620,257308539654325,556419732115638,547622564827319,547622564303032,556418657849529,556418657325242,538822176313531,279308438048956,266113761120445,266113760596158,266113759547583,279307900653760,279307900129473,279307899080898,261711418069187,261707123101892,560817778692293,547623101763782,547623101239495,560817241297096,560817240772809,279309511921866,274910928015563,274910927491276,279308974526669,279308974002382,560818852565199,556420268658896,556420268134609,556420267086034,560818314645716,560818313597141,552017925607638,552013630640343,4107749085576597721,2317670402008590994683928187100,3723878398533908715133967536350,290175846307156131593326816,33945864616760112255203,33946116849130403926246,35421892403824187412713,374793864665728548109258989,2476109802223759500190707257582,3367337155829698736959615799535,251482546378130106297258225,30506011840789485172599468301488370,311907879299243541086212340,23909610725211147210997,2416152823,4026765561,6174249210,10469216507,36780085501,38390698239,40538181889,44833149187,3490025733,4026896647,7248122121,11543089419,37853958413,38390829327,41612054801,45907022099,120960507810068,116561923903765,116561923379478,120959970414871,120959969890584,411265404080409,411265403556122,31289353326164871090459,394124871286943072905269532,33945864629959086248221,191337842970910,200133935993119,186939257491744,472847183614241,481643276636450,468448598135075,472846644646180,481642737668389,226526510551334,235322603573543,222127925072168,508035851194665,516831944216874,503637265715499,2525699939344351588937154597165,101210296623,37635807919851809476913,111947714868,110876397877,20203726429766389912307142815322427,295012141304800008190693692,114094936381,4209126706414113260082641113406,461828554846755158853521728,473913975381508598435877185,494455678061052546466844995,3644784427818549221701916823876,2535534551182010454857556201797,22068380863841420033864592079065414,2535592586705838546643873730888,295012731600610359648588106,4100197654363700845708936089931,2476152119350389026202514690380,2139382855178826834701491671373,113021456718,82956423503,1911609144309427916660282003793,102822875474,696982703006230876627884922821027457634646,1911609144309409902263651832152,1911606725867474862646328332635,301056917940763964056211815,24989077512599129068293972283920744,2416744296976998214624686018922,696978715322273208257674721511243397075309,170161711527151808877710874955302506865,36750364204313750999411,295010370147117758516138357,85080409585223917500413821525277938038,302267613945190947773813111,291386101679666085457367417,2535607094701117628934593089914,102823137660,102284104063,116242747776,2416750342639168027681126224257,102286266754,113023684995,110874038660,101210362245,30551231273664879989129,113021522314,83493360011,478750269027835068952154508,3723878398533872666537954611599,102285480337,3819501137640591763,3070237586602510439716137669012,2535602256784031652815299187096,2535592580064181918814509732249,101211738523,37783490022612003590559,2535602251470738818255721337249,2198811231504886504404969623970,37783417958417406103972,3783299521305122794240196153765,470287788290532664729211307,105505984941,20771653705709708188292620749050288,32616671994013257273777,470277161668759962972721586,67797605706495997883648211980384342454,3070244840157428127491185906103,102283776441,680645826161727554313344698854611398824379,233348806820012627285971388,2535602251470468586882500366782,20771653687573164220604610439745984,2535534551181848309879687385537,3723877189608053071708579172803,170161387157184808187556202357419348427,102823268812,461828407236833154376339918,3763492480381354750471275680209,10304702164991478401066422056653266,111948763603,94768894420,301056475002715806500065750,309522645611327497235796440,10304702166201142054406405964435932,37783526058004213338590,111950074335,4129922732009881355041239863776,3793203041324257920268678074849,102284038626,3783299521305122734857978089955,2535602259293131203978389131750,2535592580064181927612213367271,3525797111177821447951515521512,4169529558678970041954773570026,83493556715,9817300338970708342938067867996654,114095002095,696982703330798930958198791397331092312563,299846219936483630902153717,3723878399419406515654096589302,2357267556681259363553881133559,32616672055589132177914,2466266734841771506305476989436,1733320387077744279796490441214,2535609513438380752901005349375]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 587021788722984434908198218944223608718226077512551789321930362991879413010278971762441220933809043524092411869126375339315773922373250665736969140315889152918964838651203967404667735159003193457438946629907239433809262079651104251000295199201840882360376224008758656735505715919796573040100961382532566035006364332179152526629591811897331250893959143316545991430272034587625293691384946500129760784863801209478896880686232751898197027762895097318756828943442512756963639898901110973209466417342145117996343466118531169886393202865711091325754735665008080133961010201419635103231768580448485135187835774957322189593281009204246754684544811431945077707708832789943941485845596246847923713458223918363016104873409706507499491020876091123959892144942298289940841439908055338059039084027250035623780403527717626368745948501654220701343871174179812322440996963380159739754234379599299303802974514453270499138618146311265540756195813402286802148315555759458987033297569534291741676050108583160960523346236802453953751305563049242704392662777997156846668296668181616054200347951305770320841660199724767777843311756696010746507007901166645375487609792383357131521222351644082373384143618745999533330729355418499415920072988873350186920726877391771172549167977109706007953616185950386225608343476894719214438389260546538969726590862787692904224317008890274799629319226008145035180080054560490197814323314638298550826918400611253179128789337197029668869996165309461973105223546572388161242854457508870332523188695131008956910829275530764508718558642362121775390342040826343729314658174762048890788901469077903609305227107462429145538455922837601536518153551651799598158110650462794839329792902941031297088672337519721119337341641247013778695259605254554927882695070994223902311982223627751164557905014945730500251779045018774493124237516542014006740446213966581449741475387085384238168628769872663689940365674690662763029851096174551994072726472384002016678338905899170331299066208821389682882738512274604478817634184444509718771663581003900238569693631962588660085316726525559075741749169686462432289450205578461120842024609084490561519400081796066392846540549231133157550969633954163037709517073893763473048649886450191598117184359980904437335267306955534914924246429157626808422750254760236568234026020566213316170504235475021930274945637625351138262843686879505678090693494679505551732169862962896426776626169771581545102294036178218519063545912266070153738202556877903516613644058356536647390256607544080876254546607541749383708935218354412974402104765166034117395887056683213245514451572044198632593217587587207164327300213643147865127430860828322855371220708880620253637853226524569095538184446635524457562244019096444971657460718900012748420310945289455768467554273416371096689173358540379047668983455737165798430902333932472221185677374358950220106214421087326585007310884896884895679596324561620213556782106999753442993332171430009481668588575664795158899016848486763537101822269841462332964525556242729946845231618893866507464116351678944726106314980250212761061000012033717679528685817651988505566322519092162761399543049972592175197818469528046915980294954673715984186422157518914943922909209725412589145070457897625230657417174939995617722589140789690328524500838647823346111041634738026543781320773593450890206382124480627943565252595087986160778530964700585506805659737698987425101371723521420518520683061162676219194118576110216215740534885897512501723223760942955131049152247313783056732039878981409888482587787894673851655511800015345180824663519609195441935286451021233888658261022465752804978819950735336160612805663075878208072030847397033313811843964013402152604474515043929462343636836330381076911493743541744970429474480855491090818501025843177145428730409277440035569848752563450058404681023513833142177947439381388888032922721433644520249989579414440848016672408753156247526809945946134522247860660577991948622235831847175733048505543895784011694112471776794082138559931460432815987344185136234403344832704406674013706147790820759203946670751125411899517819709595926395579063318387309893175666089358297138636060047321052855644929289053941021762163374625144909770555913686907789147003373234096944155749605722660306627112984441458707897813593307161759551801970659712754120372556571759891443519240273922)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2535609513438380752900200043008,297430878405763610013012481,3050428136091370625695795515906,3773381483992360453135567819267,1822452069906183584195434549764,3763492480381408740881655828997,302266581756288516842918406,3733781915305984538622387294727,555392668548685884668290331002590109766153,2476152119350389026202514788882,75729922594317519256485578309858745209281148339661022053995038,2535582908657625010577205105184,23203690671332491853376231406244388,101212262949,5397422868257550026249611619783533401472406058,3070237586602492414317411734061,24501695551654658545891650421953070,29856974740725743986936139547644463,696982703330798953933988280747377105998388,2060165574030118826483498029622,251485055297462513474933303,309521759789234812412006971,3723878398533908730519077163581,5397395638355251557166957296275062692178432574,309521759861312195243840063,4159629665732441675994727584320,301058836456188620449813058,24989077542822864908519858592584259,70456386216624323759461067773664432711,372358007887384040822149705,2535602259293131199580342620746,115170382411,461828554846790351815905869,30992789678531565930422283925426766,3783298311641415349487571767887,30992789678531565876414272769593936,1938453072505124126963317885601132298506834,30506011840789780536677421177147988,4129908215306549972306515071573,479948568225676996370371159,24989077512599129068293976579412572,479958604479581744309408350,70457359891139638563532955323616924257,110873776738,115168023139,4248716608564269051576838656612,3050424501049680358194627777126,30830520495764186410572067213316713,116242682481,303476392731346522186846834,85080734143412216007620653001469497972,3080135061992547499192057729653,5397411943328352264340736648421506170493899383,16795746725904468094788148013994647,3773381483992360453135567295128,30551285376234841641700,30506011840789780536677421982454501,11419293808045283623312562676118817276664648422,696982703574227489305465605738508566008551,30830530399284500837764636974945001,2535607095586705433272448357110,24502240263406274219370601326875383,3773395996563116707417011786489,3783299521304960605267365434107,25151445798269497118827035401425661,114097165054,3733780710070000138491606799108,2047375332365407694500056957029573159162629,4129908222390964493305439720199,233350430241601706659713800,1911609144309409902262846526217,1257898213499594034883698889513,195868859424670205243167530,3723877189608053071699988222763,101209379628,2535573237251068093547833955138,2535573237251032055952574288726,1911609144309427916661356008286,261155133526676654000935778,11419108685132595834930220471417472837987242903,276870283918130469516972953,3723878398533908688737902826395,309522350085045171117790110,1687938130685033388180969422462994838262690,2693927995832334109570004095907,9391898997837918706215803880992202258099885740802585301987,20203458989981597943791423231267816,309522350517419321306485738,3070244839271966393151471260653,7601944206106560519655249450078495197948554703062726317045,346499914695512979248069969420148307975381114944275091351195805790742039139327]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 428156521794960097512988187078702980573278169372374892980672118415689971131688626535262107714159296413666364621294681112758739260507775401546733364199326511982107928537273365340601547901326108767078729512731676159128025713482683792513830229697289524550414190132328130346252320571744344094592825273398413637330311720806305421336205233426150151364714509576147770081026640125559429746388259642782775418850631657357869027149233923084654267002323200224638968171985005221096714191398644399164058229064187509853622556474145048176370988335035164916406327046192904888759819929732452137860146771680970547159450153743953141867302862355227010643297141863698988073650981192199614251302382392792683902574020195645481467786862555589267728960324067273053084535991172911855398280761968022062681017582034195166991970943709835256603380413294100007535503493083504222025192789378405565975745409733630090563136093942332034566803362174568034123181043511134956792295037762494060923935811733486751301658054088234634297190179139081667815105097939525250578272080416977042340436157255902577292226806337328960670708313378873191686348688055021475638675166921775502178202691878894543804904452285294297002299547497149773173695895847374480982404825311455785433278683033200983683598521463051742656435459035071858981251971719186999304785620223390391114253873292475615339271103324493876859083342513011853893505129983892448872308020696375774718986289466674740760694344666110740860865714918156380701124202024442106998476209093476070852493845612651111635286347449255221977039823278483158315390769634072971853463218139468039685120292061928530823939619164126742602333674411708197443675456556818156157951671396976875631322961337228336924265767687750010806909152579611966108006789584931696106659828727430153286159998622877420938597494102532726545901482087723858214157698626378731902210487532919573641773943171487986000634181315256189891099215402243791277905623965639784829100156027235482617776180605655613416302959257147126666695933725780486905407446391839464335969634541422117900165014189600115512857572150882027499356417998912477906552787334919207049999561341658947113792492811410927186963883787673158091031672017294292893747507748910901575985368913085875522759422742397347800271325933075429784831829935737368130306832394406281346367790690072590998109106444705754440471449908411175689290564693263681853486434750079485809480364597369821452136056344689714104521415809750551922667560332204703548601399366544931682485950254457052073334809376542270067546306540571822114653118075039969486411652409992156719731548853598247959094341114611579230532874989852708674929006921950122246705061779680445215797533884542557543041764164604382446513777419753191419950883833904050086140573634812032680225127833456840282007290296131722207533479497713734622475400704265519211133411492446568678630255412605683179543965171323314537946029296623776427903504086452854289902580235985054352991327513874852699272673339267098097924697848149701704048962380456571970731039828002484750097147667723579496617209064775177797374134524346241624991584410387684757169772592419649667217763919444695156967856240174446682056)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [309522055369566930322854985,3763492480676610742045980365898,3080101211478870072072065389656,3783299521305122734856098256046,28558900509164714133691705498047664,3783299521305122776637540635827,3783299521305122741453168022708,115169989813,3773381488715303467134850045111,3080135061402197639036995769578,1393934165665600077506130428639809973425393,3733773447659456241663342318837,3060318349957280364977865233656,2535607095586705459660727424250,302259497341767517109327099,301058541308290038167606525,3763604910925408868345191470334,22717170333585490824875045145941247,111947453696,162184964378319173067663356096038966529,374776154674522877107836163,2476177510334501825987165656327,3723878398533818651929728488714,114094019851,302259202175810550217938189,28558900526089675536221329599468814,109799773455,24339961177119318538449306784011537,4549820300882864046527025410208304708802712850,461828554846790343225611539,372366714822651027402134804,3000909317625070300434263119125,116241765654,30506011840787714231125196656088343,5397335743342004957008384139956039195459458328,67797605706496000835523644320311874846,571731539559820266956078559138598772413727,309522350535497500080346400,2535534550886718419098844042529,34831632655246777521443,3451274724721270553205731682666914844100359983479446800098473520043303,3050424501049698372594478257449,2535573237251068064956504905002,6277847114750646055890510875390105621771968717022714828077,696981373615926283982748220930853237167407,111949288752,454574557099129818909021491,2535573241236033231813224600884,84413117695186279659306161701256828216,680645824944624516937202231289189549872449,10385851611652834860714722671236424,489630011036498777707058507,3723878399124258614864468776270,3783299521305122770042350179663,32470161148251430589777,454574999821002989960435029,29856974723800339718409370964759894,37192743583977506772312,275668146031837441188992346,3793203040733890052314860623195,101209576798,29938104371886057809117016161916261,114096772454,23909826915584906827112,302267467254038449236809066,295011108088938300936131947,29856974733472189105270564448540012,127895220419994674564521869248765150071068923041133,30507002266568192810809319411684719,33649779844097590302065,35420667275173707650419,36601258895891119215989,26861378024972473800055,23909718829193849738617,2476109802223759500190170060154,2505820363166608626787749041531,34684040540910610683261,33059484033738884519295,20122527447360128641001240997893507,3773371812585659403318149387652,2476113429001218344082526770565,3793203041324257920268679124358,23909772878986988361095,32321614270791040505225,256314707179050564649096586,302259497323733320948094347,696982703574187872805471228394173193688460,304676167290359179633464717,3724005336778040008708384888206,37191554706249824998800,34240472037204135482770,102822352276,3793203037191682791817545258389,270826244341085788651361686,3773395996563116707419159270807,3763492480676610709047746139544,436437274973455094019986841,470287197922664710911759771,459410703171527897864082845,33060384698677232178591,1911606726310358863196350616993,304684728561435138729612706,374785156793719442012575140,3783299521305122770040470345125,6277847115115664653300059952582725157459502972076280944038,766333278002964003490544700265128135279231649547982247,6277862078334847772246122687904877602660461276604342375848,6277862084547166471115746995892175700671184004502028457385,6277820169044021992850682690402278230831376774302159771050,6277862084181568032528373272420398769386629156961240126891,6277820180006622480879902536368875128119889582063367919020,766338759927525437819781166230660825107227099438421421,766340952179981434174158471757909899531756583337235886,766331816322898932927898571386348016768091874364134831,6277820174524876162076278207650184384929584776137120585136,6277772283674250161570828253508755514231733616108901930417,6277847116212326213521865251390516455367057529192670729650,6277862078700446210822862587410381253214197219295202022835,6277772278558369933823858992057679783669388688704591533492,51428123564033273360352405108170685120268801982908749300798901,51428221667694593104906183026864998791514853279596341566903738,51428123596964925315584275277677340249019251644172714305295803,51428123608937181843806093625708472628313501561972701590361532,766335836299906133705277601113811076819098381485249983,6277847115115664762194405457047340558177307984866286409153,3763492480381408751883483223491,33945288098829181195716,34535439789602838222277,31584104809011551475142,29517529023204852635079,30108185121534821668296,31584104822205691008457,309522350517419322648663498,36159672105764133967309,36750112020318482077134,340930363831955191593768399,442483380261475680100226512,355439244338615427194230225,51428123617915551242121278213065916051402640537900019648730579,285340291935918021595534804,233350725623694065024931285,308303831273901288814712278,2535607094701117628935935268311,454574999821002981101966808,374785746963422407639733721,1257898213499540007081870235098,1198400920284492276967687263707,1257898213499503969488221246940,3763491271455336935668464653789,3723878398533908715125376587230,3763492480381408787059264886239,3723878398533872686328894494176,35049271596843900279592537636476385,67796956609947007405797159546214553058,696981374102595161235098419262847787505123,493256788495342665231177188,493257378863210619048629733,4278463442890525758129441543654,488421675800973269150012903,4090253029095270880087980479977,4090272371908672979719595070955,4090296556919147956344774661613,115167761902,115168220655,4248735956100614165207198209521,4129915477421837873158001595891,113023030772,475112864947218479671547382,475123491568991181428037112,484794898125908214825686522,766333278002964003490544700265128135585476424209176059,766333278002964003490544700265128135441361236133320188,766333278002964003490544700265128135189159657000572413,766333278002964003490544700265129021065220759286617598,766333278002964003490544700265128135080910536074171903]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 325136040873284705477542394348769449207849249176310373684119147641282241026669880607613097034412585070234286373249812648123719134338421547062620187830235861246915638461873136723864792302321295650722116251173478752985944016390809587337386431310152851044095347740842603813602738448746499075605163924908349492546312856427604322797800698230639440832694824968318813740860967089503127119982417230338769662161720916785778532784849019979257479033137873187990843323423896168459148745457306168428707997741675458217991431463261546789782084499368961779922771527721944204019378987685953072430832624552533122818283882572781808071730360841335897904945629158742218541685522835634925033243542348789534251803692702204915411257298107772193988278305460343287558410988191692282920665575997550450453496871630074726921253520707714079140998764141757331384054241665879674553403095849559071686137657287790594896473243250572316340725730710775682289113530880289958232247383709615731443778276308374978154825002535383748134312991492641445172184835165994181731989255684354287425336802980038970450343049320868748011666689674750741129104587411018364277236111278886455857751361183558432651988423304236025135105694096542352294041678791129245614121054255617705065829728668968752196751397598508628661917252874162018111633112827228454223685566242719249681426982758673507555582405250296335045122318015524281337437272570687618724531845234973937172516789337532026564354702973197365387206546676870176927740967791994094597798924114529064197722800795905074944594515600752042231462183576014175563912513076740417001296425986857662052545224404581671277887938696543398255525803781734927642523990376388700477592011569775130089077268027986961827350183636338322777121883026218888874136495606441528692636048108479445265439664815781067108325691012036151842071310160760187493767444315461837297563354087376465917907444666634365544943693087577835871432110896571201602252369199285017203969254409866801228947901300691108806537303876186741478960614294326794042843934479826522604588585866190554041674584839028669712907164598547696614554454623982947518500400085581764360894856072509140996662451743143544881983193730246785622075413937420209862680925387925438788931159052991984140723461731873365523272350272353476901771636158281924850361442538332891808373591504036622010691776293082584273342110524795856329120615348220376892262765003255874443115168965728754743770507808013759954476796871727266760243475226323002301011292604358416381607580797202393751252408498697826816381833002085548483960879160098066400214653399518377416311233643645032126614393073799618492055981927147894316054380992782029452164501894227386230455449213970684918031492559916477723456077646050278909619963679472781121422027530025048702217007074142016763721231115844854329950204093125947735555339008750391839046884558480722751658590611629582909566131383989832858030746111907632667711928522181125249107568175627516964204830382318820708021237722823146012385656973215760292819404443948950518079264266498847617495184529858542550452604563822753360009498451249270699325959983234091379987033390918618511178547596057784598330264988156803684840170809631218153856572553091039803408473519057442373736335867625406874888926594839139383952771064399070739060390420337612688312945078096952127786438056972077978172339416356690933060328425959960941764537574995188050631478731660332695736062555324075134376054373403814663092015634377458037637379086596046073056868141504837683221520486231109716950491312802414904145699710631298843279884488)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [766333278002964003490544700265128135333274845076428288,766333278002964003490544700265128135369303642095392257,766333278002964003490544700267547758148165555694507522,766333278002964003490544700265128135080910536074040835,766333278002964003490544700265128135225188454019536388,766333278002964003490544700265128135080967712827414021,6277802217054659690681043005378581430315278311175795152391,6277802213400637988411403342391670919905298946513519941128,6277802215593158053350140087174896597598995282723769587210,6277820178179031668812456269563333097075448399147061122571,30255578934535570724365,34682797512225863112206,4863988760683451921,4863988756925355540,93544713895070235278863742216074062609073340585495,93544713895070234873106610208739259667642223859226,93544713895070235278863741005229781610778372511261,37339633152164432025119,51428148119888562336933666786081072605172076118295438358386211,2505892906980683546669371758116,19797969280834683930489893802907175,6277679482703178689777269275428130167503176452084327683627,166173459780896683451945461498086233644,1733320387077744306186111587886,766331816322898932927898571386349492921948936846349874,3723878398533530386369204688435,3070237586602510439716138194484,6277736354847366016876105066629406753077138136268329621047,30506962616218127946426125511300665,2476148492572930182314990343738,3819512132756706876,2416735833167861145145346496061,34240472021809630516799,6277823172431001843117427803361963727044179428386761250369,766333277378483244247019402827884474024819303713773122,34240327906621554660932,3451258262443348090552245006514300515969594049331979406457332948276805,85080734133505068915752721102109677128,6277823172431001843117427803361963726158555568863607952970,37192960029468036306508,249913038346299138246847887147439756879,167502525477800362327216208234809529938,421296175056100065825070868360578912112213880522730550221367318100,2179007819572222628763344967253,99064256086,2416739461273719753907621893721,696978715322273227600782983254887592302171,27156778182317086840413,162184639830051325739460439622682809950,2129510768264001333967905723999,222468326869541567297984097,2476109802223759500195002422882,3723878398533314149815147075171,2416744296976998106865030305380,264782796933714012697237094,34978161647371867461223,6277847115116021595895653429957666791325645234283547629161,411048357058066173695497835,2535573240645593299669373326960,277154422952952319775224271699651991156,2535534551182082530044854179445,2535534551182082512452667872886,309522645611320888891643512,277153449070441320806481346283101099643,85080409565402373451361176314947868295,2047375331797450698324241863148879224116874,279811905220486822755186768686405523084,85080896402689045958799755536240187025,3070237585569438710798272665235,2387020430027524740010880538266,291384330143556117121472156,2535534551182082510253644617373,10304702164988674459872449950357150,304682365432396758633715359,309518217960342649125508768,24989077562165678022353925388539555,299849025048558531348534949,37192005138780329481895,309522349868841601067816618,277153449228916991009307096971806906031,363895527150081636599207600,82955769521,766334374842908404824515788819957695415710175303472819,37783490024808610928309,10304672454427731070294098092791478,658865095573719212305854200108931993081530,309522350535433726526887611,95841588924,3060328028448395935792596391613,2228553227175809090344280790718,19148892559436573398894741836928703,3060342538067312790916562327232,1125473186273193690495435806302118689965776031868655310,380168002392596665094567311982422365111180523290695385,766332913118225510311196208611859898071872177572320989,28272734691963934466507765224744199059762034881299738652374346133681903333,295011108088942715088803558,275661947511497510402856679,696982703249649489134464017534816590239464,37045314008291889780458,696982703006230876628327896878172300941037,295012731672674566862411502,29856974723800044570495395249559279,2179005401573027461312218011378,295010370201160965587343093,85080409585200949090504828480282990345,2297893588806168727225953851146,421292960738577996979439761597580517467248642374294185855226910475,6277679482703178662550027380378901521685614117028946679566,36455018197933184128784,34831632655242214119186,277154422952952319775224271699652515604,35126023839124121130775,32764840562511371802393,2357267556533577324573147830042,2179001774795568621825156585243,29517727199182522193693,295010370201167567220512542,1725642299276078537164299474747181734411302363622470973814403716224799,3783299521305176813237878626080,28042438110221288937250,3451292826677520933017242353178750838306434202563169754733239409743654,631635856185367139739608831080037912549159,680641837260320210849177688211651086849833,227305653569578170133059370,421299389398124103295819715978214446277367887600608125262501418798,14929656121781454110424799922886450,9817300338970560732908300782049077,3451261559077653250955206699441651196887003470217950964367502700091193,2476152119645536931389383808828,696982703574168047623575859793126546118462,5665069925587676673362733793092482113867028308,3783299521305176784648696469333,33101942368427631102561061720889174,85080734113695610434880810926968805215,6277865076971099660530369124368145543537291021277189281632,421300192769030600311836789972526980433896228572023517583561365349,276876482852898333780481894,2535573237251068091348810635112,421299389226427727651872613089566223739420851049237990346717566825,362693684952231313743910763,309518217906306064357267309,30992789678531565876414268742539118,29856974740725743986936139279144815,2357324384901914691888170342257,2535573237251068091346663151474,304684728399065841694840692,6277823172795708175649018906868484708649275496668874577782,2693894148418124077380078540665,233349544545658172999473018,9367738265731277411833979673708073549715410738048250156924,4120019211105230376705622579069,2287990063768852693607158781823,9817280525885007812789975659812737,2535609511667114973284484847492,1238086335986491268133580740485,35421784130496021436295,29856964820279730287453196325001097,51428123573018220051253463523557388550600330916998508591880076,301058541308287839143499662,309522350427382521721100175,6277862078700446227156416199615427499456178376020076173200,34093618750726335109013,305895130084535885419648919,37783489989615648610201,84415389364675969903850071763343513499,10304702164990592849198520632842145,2535573237251068093545686472610,2535573237251032038360120006563,51428123608940468795209726350085758053933851257121674565687206,85080734143402544010713867017989527467,461828407020607583086942124,273244834714925284021344173,3763492480676610735434146158510,3050356800613450082206221506479,3050424501049698372593137063857,6277847120231277195881396818653923744458030040732461864886,2080011867345974132072969990744461946951608,3050424501049698372587767830457,80427868191265314913304215336900892610,84415795567535305761764876140239886277,309521760167550372834744263,3763488853161210035830299432905,20040902584573217726409714872489934,555407955725550533873889756378362844354512,85080571794990405781694210867874371541,3070244848864273304883368335318,2535592580064145890017490769879,421297380529373433925429958329201765574520645335658237715113482204,6277847119135507894145259332783018406545804755396583659486,421295371660649700758915310324173259266073166587595246696205293535,261155133526676654541412321,6277847116211790881298237141235488781996715236818230351842,23204334450932379557535878146889701,74445774203715787254945616538280204262,51428270734498338232903632215046978166760659257018386174351340,766339856232181175656697744188232764349446979965065198,2416716488878863553430177355760,658865096222845462188230499495441822291953,421300393955084118398150688589129380909305361369544454065461041139,696982703330798934589699265315005591984116,374785156793719442013100022,6277847120962206420508436360352861345563178611376154646523,93547300874077380442434297910889075305251008321533,2227012519653604516969650643044061765900286,6277847116211790990192582645700104182714520249608235816959]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 37892123124694541683010448524467511492624723693445592382587495727092658147791734705594790957298814464879540358270559566445177564586228022918724402740753524304426115891311275090485193790412826076083647147447930331921424268053704696725494671254939270013251897220203283810005161028984634925334354380186081378188264270962790212340292817460878804639711396052381324558529201779639046056667427846092200607038454648055041826447094739305775310981303986513929942604774636688410546190128417813741704274101750922431152089640118192348344336103422797974619827263246898941948276570849726099181744533289055536004472257955937778446991108233240482094780913487437173839721956983763099861350201009942975704273290042938886171639825319904161734260006684018264145813981971789624020008696097670943910249273830222244082287785968934307375631260031501112220129230083312844750075531631207860644609319846608470387074981301471747834902817794654784907253184265751262360502726996514374301433831246797290355928418343406677276829397734331098791499424306461295504696137833300311013311779293773633881606720801797951100492476548079997175094323999616770581982929884414135274369655671465794227396441178893766415196743834714169730452558978130801662908433873559045646526807313428478271350026239950070651050569316264568179317486239017876781357227766213415890803035744049772002888179539438733471106109057386861729854004530455283989154830349784628014241653339844115825711643467169539968566760118426552011040292234320132450908886867506793573523565528177736690679116935027625329634325884263474826589966761390208055912241412830853453758850821901112484408647685725496464514839624811726870480499575070070339081720019171354632646320120814702420764762432501845361571516159396566421340171130256740893065738166649162330348177197771659139868269240341856445576254498383787979919356777745379896832103283463473683073003762954048598521547605566298799575062620622658857707438742966067368397098859931805422115658188866883708794351833824491591278917248384404794115501645785780942245747735919338788519359695688504082317175983885398131607201315160873926118868340317181383942961575209353799065072390704619183317296865417058031459977092402725905112698584459602548055117919454290629975653427355336097565917818381285409199363993834619092410398877527974901576139501283806993568586387886788680867774536098010451560058657391582831225587799443787199806190859702285079565216607176975034634893888476212275736891220025179510710395104830317025140431767295286881404155583233271469763214816091585163199413744133829290626988963903421684900155210824726009985239545554407215105571483366008975467845691637351900410608722718198245384054177611742265115738088245986935539181640202803785228683288941327298509534190950937802348310123356104430506082274052595556082489690916873321331806072403516535003615962661866471353018510865887357693436181969023454432220872555712533152711420302680268504827635687070457799291161455779874427697706215243713102604889736035775956339703618326814486039270465537960652555410006585630085146177854745367800365294827460022619624527573155541453545570644323762648218537042101778991210988311889586326865233949746237423537798571969166834668476042914542576440475215309840815242503082777961584341153580386571933539794742034366983783321077595388390357578854589718600964652288871290845877666987106422022928851722200322555417134123974249403174216795881203590221810743031026980766166118539886316976461159481939159645808911059481057996188899937552921352994095494731035292149100108539254564678089499873575996581220287253262453772758698289677363840983254521666305214259214341349959442380817343388311706336493194518232019579932530889166644627413086407273582581406)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [766338759882994726155039475147989770480276184214444035,421299188653489170664711333744824522825874231004297870082324207620,309521760167585557207357445,6277847121327403423879574007306687368995242305474411272200,28484673513235432609801,30506011840789780536712614946052106,6277820180006622497213456148573921374361870738788242069515,24989127097901136677734560738088972,374183153098463745821511475211967241250153042697918480,295010812923025336249751569,85080896432393560500852723380489984018,309522645683402684265076784,3050435381382074904257051629847,3050435381382074908655903447320,3783433712218764044866279119136,10385851615279612319558610195355973,3050464403865959064571037161804,508976512940646246032120141,309522350535497504375314767,51428221706615112457852241032083776176101378239224509952858450,93544713895070235035474825763032905886709721766375,305895129976429699126925800,6277679482703178662550027218099806771511308109389978049002,309522350373323924439931373,44214974365898902536844484252674918008472383724015,74445287386268799915788224592718535152,2416735833167915194939288623601,309522645521213711166446066,2535609513438380717724418382323,2535607094700991517154474826228,3050406367162404153156858976757,3050387024349290319090063022582,11151712112846314364934975364545932863846324729,301058097577522590191426042,3070244839271966386558696987131,62271963599204516118406769568885344165547148484049313170856447]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 76571581886469058521333708678464876661293976436499007322882263561895093532231295762322249572683574829458545215970902959540004348037469580294390074568422168429385493610784525604632872707353875008494865764028196678895089487392647215517098290576674232595919731257899822240883932395574910950155657559041016309398472608728474324334137530738438258151768835984717395534002471708124438807765064243681107713103322319250100296274427686349610109778405058549193823158717062886642192735773100341220325882730259418530672690364614989393661220280527703301887626180347704066720503936889723611435541446644744335591638541091197170120383606414794603533045843899632714382707248042646212419847695881956175173124326417611044707425942776427501115019374863761742465928781527374586469644824437379643651888464470934685785659696072378723188623486679536854151887861221361125528722624045067318652602860747598182653919417060711263399493588393425514612616700510177893761146517562646713778146802025588133164902656084990330814037046414587025977787405969593195894015132401640601486798067331100678085031343792139865770957558669790989247693648910881156037902432211218259827769049630307777761802452365563442064203524118945800257427802774637225167052319391309512105907426695894365267717844701928003137680911483442277794636868518444637407095544406652410284226108445123716573774628245123765966033010088721308800526159241284583536156033104376457026682136504598528202936837070056586215966826164628486511936580422190785886530738642219585085018859757308904987112743002793136265935152437541892902034890955626797947731064704654528026505247193932009681833507081330744470558623556082953478866243473066443661403572574642887345775586011635793748047757640631019127639142474750064521702668986978474153657847304554825288174659347337817756857436590223445662309968142782667726086178744575187155006758858854218825560715088561398150451381935866882043185458587466127587136639462090268960542605509494610160052224613872390142982946842564559451381839137530867361770414660835738716548861241659181342196802162373529223079233115179568714456786338433963493024265009489763696719588320530374158707726681451275398102058295887700016859549887082427536241875987173005922448048393193711739571968678044202457895830374401833757982575290578875074574691592481428054626226783351038195100458477384378470427241850187231654761217001408447472365046934795647435873430069315516895147041801918575055358754687747324987584987128187775716811514850874911483385487581660079173112462098396518825664082339570179399237656691488338822393416865416946836750290613836894715008108946799980585134507709211640845947291378650059503565282790020120283944911160116759019122514251198244923742477816151401725477908752421606824787907860233742042749031476088448421191095951755112035760278349112957941688703250336077481276648676086386696037336386742662672537804991824256877871761399656412596166033796838110387356469563496622509502554865033082963381)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [7601558050696443016214319091137970288889610540590601214465,10304612959555172107361790160673284,421296174957990419656121428197002721936881039435193765832064145926,6277847120229849915519589629981058491196088395479588968974,766338759793682851015412517966446179584669948185057807,302264220284781517201021456,51428123614927877055225464687425376757617545659542369084021274,29856974740725743968868964479965726,362686601186334227162307104,766338759303180795511114008483476509385137693350337058,766338759124660495059493823720374631405219103005645353,302267762492004611255802410,4413800345921788464,3070237586602492420919582202417,1198400919546586452236937337398,36158356792969037355580,2476113429296366249257584204349,36159095574643086367296,36601619197035313535557,166172485720110228386743467371007908424,74445774203715786664649797383481399882,309521760131528181208062542,550804898609266247932789832295062168526313796029454932,3723878398533872664338930375254,309522350427347330101254744,67797524626382444011397843746247809626,6277859091757099336641624985294361965738692026501812361820,3070196483124643542324197759582,10385792160306032874741118528526949,27585225986602111447124855753579111,421298183900318839036608791594743146231713263172806421401128311401,33507511276721658901699567054592618,51428270719526714478825851396267347339286548747630175000631915,2297850062753611581562071128685,2268149173217337386396398688879,10304702158946406833337084407159409,1911609144309572031850236910194,3783299521305122776650427079284,3723878398533818590357076351607,2535534551182010439466004028027,924931777783629687219590047155542843048823326352022164,362693684952237913229597334,6277862084547166449313084308202731707970967551602758949527,1911606725867474862646596967065,247857539806734889492552347,27585225980556892053241351174396572,3050430544645670673623737473694,37192960029470452226726,35422018535405181606568,3050406367162404153155515980457,309522350157142350796528304,6277799224630012708612099629437757526429313618177009556145,304671740107816898998835890,304680594544972279585577651,304670559516196181587270324,93547300874077380442434297910888823097074805807797,35421856179289668885176,37340443892473248225977,766335836389190782267461118918440486034925468763200188,36750039923142027221696,2535607094257621028876032187075,276876482798848542256011972,454574999820961199659195077,302264220284781502705277638,151133585935835589569190599,459410555597586292834474696,2535607091896852204378498439881,272041074776381591135361738,2535609509748077056287077997259,291385954105702490733386446,309522645611327484350405327,6277847115846237066003923329087472389070637421088520706768,233347625940143951204358865,291384329711228145885453012,6277847119134615749998454895045763262682274215314368928473,264782796915679820830972634,454574999820965605759785691,411053227052551430178740958,2337507670653596717376547756767,51428246187625805122243801036608448747868089858908094524201696,6277865077701449065781582012528127623629974093119014476513,3723878398533908750318340184802,3050424504739029172934121659107,10304335654941447557899518831368932,10385792154261403704605976006793957,10142403270453049909069244167625446,33831970449157917228006705197619943,10385792185693475230774514389129960,33832128924828120053757393903426281,10304672454430092956103678298135274,9087618921352024811390322480585451,10142205168611741242949953351457516,85080896432395979681468193672747457261,85080409565416877166995646704291879662,83086161774936595842370646887915395823,80427868112026271033429461185101339376,253907698650631607918955630976775789297,236630168396478300087043061359214992114,249923746557302365637018589203313105654,9244375313765968602896380110397918853172734368122965007095,299849172784728667197676280,20203577843105996864890802501655293,276871612173775768615230207,696981374102595161235098419262841076456197,696982703573979861394791368157268372232966,9317956058758073430759218042018397655946250032988809206541,2169128477774349893546155842318,6277859090295240887387545577120412561530190748249859988240,421299188604413390376393078089152899328641801336384167103209839377,3783433726238307566280238635795,101210037012,51428221706615112457863130732845001241068736500500528532724502,2535607095586705494857716996887,2535607095586795520659501718296,2347418440094894324720991673113,147561671156635295549850407495329585947,504140810923327572298603292,229723652998932800272767774,461828554846755163417287455,696982703574088819461061451322748981091104,421299187868698787105388977806855875499256836871722450959092587297,20771415959560306866243929954097954,3070244840157428127491186432803,28272734691963934466507765224744199059762034881299738651995881035113601828,421299991877267112636317357425957227570716098310896983045284731688,766340221607590508382427295109440943672410070150716202,6277862084547166487449300608097221946913165161226902608683,51428221703620860978365107166701228360736340977702243556301612,309521759915322405422930733,430393531643407235837729583,3060342538362442620125559167794,51427755732171083554632377607681986157914925919295826927459124,275663571978020650780597045,309522349994986372710898489,309522350085058365258308411,31288920899224704031549,51427338818552891770631490205602024361464595924276994171640640,37783489987422799665987,290164630272441348902361924,766340220849457728436188603561708183110477930518977350,696978714916476429529413804364936370363208,93547211720097247156556870506741802081190040476491,265992165457110434103040845,36602663981590121454415,3451268139488306865611925598087777236027353039035526326476509122304850,31803828511904716340441233947302739,1101550599175946048341196394358428996023211274939145046,309522645611292308568742743,309522350535486500937538393,3763488851832612105955277445979,10385792183276066169276841876659038,10304702164988674333771660383984479,2387025266911683102404143881056,24502408684908899866776931010026338,18199259295180862886298241711057086235334220645,3733781917667456036819493722982,309522350283243135798516583,631635859755516942799583328910709858900840,309522645737434879845342057,1197934844983480790348695737090046016691053,36602663981590120536943,290175255597027805606452080,20771713137710154799146068446354293,696978715322273227605948756215245447371639,17039446328262478808116511819258442689085578104,249913038346299138246955980135566416761,32322569069099636366202,249913038346299138246847882733287086971,204721233600970220444824428248038513534,766318296228415365410609822170787939647652810915748735,3050424500459384547833505520512,34481364113432920647118142201961346,5709682301696517132684382194459074923416296324,290175847388020042164214663,766340220849457728436188603559288560043317471047228296,309521760077484977357626249,309521760077484977357626250,766338759080059004662432577437299357324597329363639257,10304612989779055503567645051755482,6277847120230741977996632083698526887219486480056318335966,227305653569578170133158879,461842574390338157274930144,1822452069906255648387078724578,51428123561032444855866553748409448622157255011126759665343470,225993748123297664182642430146966756335,33945288098829181295600,3060341319843145085291992914929,10304335691209517672548142758534133,6277784245333062688291002685477835885857597852763160353787,5591214263459635917160938093726915954446307931803934825471]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 9415292736582814413264592286075147559469685245232974587594221708467539044892181808645598167589167992611195191118900973734484266597366456066294208695677280262474106080728344923135427712044126716668028424876542650609179101695509523790910226098816660641935148308444627558377174483983120988658225674145021152884303273115136126621618107620234305305142717869033979806464393839159960760066060397857573280281364495601088199925081437961002665886081125839255423232879349300072252670067580001736814165430812486694208106247729887060129154275544919531883436222391481150772479831160504852904154882048037160664445332581850679386486409095978924356191221772785494797232720079640604798564416201451558755246587364947111016883330997869206592094087814601446133828365521110218820254670376003372128092214246040699219891904557755562557769485691944153801048254989372432707324141476491475329121894080105300045101526565229721552090457933997207674743979283476268405450887548194715512457156684116536247233814890355267198768096346468723119599440862460964269589979556498540954330844601966029136463684528223872081832457069183657192170952032834239258321485124854396916990813105234216488617089977090505123283082678192660793806445111236335995671761444628360183112383155637930285030982524588404510385950505417508224848519186280927927196859229403307508303280152615436335480646707163578223930009314713231769512816519196895311372183548023049331905567275499690655783022740146300050907981937515124049236521006432838050741207291796862185990326628314907143203131793469712738714873433022104495092829745671972486249679922303949047297665020975607480394558571820822044053216035121981675626530554532220940796562433619157009450845447934373334670901732161331750742785443232472911826594137531939177631226846780320987277429082123612477585002665651820473958235352659951139769974839609065365759338359585561908051884773563371806423574964330152642594135861029901713843587826577070347605474012604727008282176730653116024759312706344333178760667430801672320102120076514237366328784496705571286699043030831142241497198921024967727565206052675723579914880906284158991680874625281974569569179733283912017409839714984018735445452091286415045126118419629160569883335474292271973182071143819148915295958855146445112938060693677806979407427889382860057184237931210720715698255643320810130825124689285048481266866188151467524393162818796387764973211794989718181378953834989470810870791878592615230283647937582295433340904497681364211886657837367186775925641779271940210904458090726631236309040921718904844043537672096233542411627956548266774244869672538843611967694449918429378874794420676563266909823795448455596019004720071916556462416330496884627314294650397901268448484962935064850856807106057842190551530314656285419147605839268763927461086191138261109488387505575886970588728816015353289026841029280619984307709606305656623130461821792394228149373515770896813335949503253801127456071008027944374480351493285775557966219052176866654242439760039471278630659764083985759984646982514707012739168602967382843905096749302916572815374493403050203149078081127910883724893024949519018108544376566885561864771119313175281112658905975889145698602121546919577951369301468736730980346624231548444124701038704426375097480989514918943489468718842840954892631387999229270865411475220312595202929173411242704429838397501277406006442750858048933131964176309222346513292397869393636715640300978326617468358167688518405289323309244209146984846105457698293816190792703621082577295813899092295278408679408358333825515381928443724271748255437989343920796214057031027840608193398968048543163249506387541115656)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [304684285785520993186749532,93547211801765015217582101737951581704651216952453,154868611426354835881235007183481543815,3644748160043960787232238345353,421300393955117050413429612229111035794925307441823704680448302224,85080734143383198392956350007671037073,272041074794409176534129810,3842681952546502449131768650899,10385792160302638583755159471168662,6277862078700446227142458818832322075772532508510691695787,51428123576011376475084485676079314266984766751412040901237933,309521760077504764539870383,4248764971648702732980424547504,309521760167611957567560882,305895130102515090966092986,10385851615280202705440965206056128,4130054495330579209654244875458,577748778222614280510636600270131840465223721784024261,309522350535444721643166918,2535607095438789163130358242504,6277847114749218775527373403917286009846631462652613074121,309522350535468915193945291,2535607087174017274570175192351,2535607087173963251170957303072,3050387024349290323488914840887,51428270746471325957959019984987306996376455499323952999079227,766340219020611501237750502383020414144280906852310523,309513494963272268764454397,2535534550738801922418967682559]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 10145618712318494002021480591112725657001998206945932553637489308120138069878372418883968974088672545552568294638577182927570020031005106841990466259596661368331686307264173982325097556699696637744648197110930466922709761873963331008852596901868933062559396644985425159796755778520375361872433252074170206446012754393747083483576437751623867344703787737717057039707426574907137888179963233473856996769020137459931365643270136727688892923576846911896480666969678978950400981470301804007012647491581435623558621805534495798217222125711237903145939944674810371959965039981098020148700838151981063238659407141460288091501572257597587637186569875720925821867978676473857895385966505091702163464137533160846747121151812989528075301377914035287259709479719520843514291959057891394258249668959269796691212111260009610700599237675409348286476297208644477152901814320670377156923501642972023700162102892432134679350715949259478164749572540985563597429325848068175165336898839257107371133432607814190539055203361585954734670536101478164246987328962365542586660751816962034424626156077222183910408062979505584037786299669037291436148661146136781786371794619506897686721507468282724991856847209826651876176679960478632027527428049808653275029745414157407654706733480521873780042802632561635065895475241580734678079224273770633906525063430944438456965241338232052522467696199148480321521610840596240690741007637884446347556410987362250001911599284844896932323171718790551617086094287880010783391656085755981815176939179678890065725886700708191408642728781595876291422945432601197399028822543342033592044344528223307047859995162943844251267890201316115312593087267083217075685040858014402910502212699054633393605974175934796589125667130020983125539288795219905134367723819990834309326424849219325469163862385313909164994787084535433926907497071625878126755252993054261845001426247787653783417708861090465044336382972070060736172300273932116359267149379423850641824677546681708615761991037666054192007959499557539509235122399917936686454551797902239832039676989205442528788985984264296203762041918712799930259819851741202382750486543149027959454386488611574202305883241094160891011910880079816900661608473410889384987716849931270694954703131567948309193391420190171217638117697897480667102355265423964643199772390834193963501796958788957049999763808276931542784107832846595280402571588413842331433566082085599460220479250582553437306101818273498905644027132640697294728514384946698507236358823201230967393779094240098885820544333144747044725326530685467540820237109538275913888304835144191918751966743577695506695290336179766747925048372114970417194081109154234542472166763128318965940583702836519847257830181325889958073068611725379716199562845437548412556494064165671019119646693883904249342898515739695050119939808713645440988902189518829612190578387546161387708927910001008948550735483751586789952775420389147573535161124478840502872969200)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2535534551181866324276317560518,10385792160301605530045040577781447,2535602259293131190792571592442,20771574454571847300544948117348091,309522350427345129734840061,2535592584786602453677386997502,76740610311775209225770364081886170601430213737395414565134081,421300394028676836374992277430311693098140148255523182545261207298,11419032457894315889360543394819274061925162784,696982703574227486886433140666165929942817,309522350283199155333406498,421299188653489170299335924412098793274953022825227115168341073701,6277859095045790094952666141611789083996750211750320054056,3367314186239072009213235207977,2535607095586795531653274836778,23285474029140240649479316111662894,4090275999424091667344141688624,3723878398533872686337485446962,45749042318667342389044,295010370147117765495004983,187009079671650654648002903675634446017224369206787022147326852218104409183358530923667256,28272411108420813444094159469587088267395518348254822414533042631430250299,84415795567535306647334745246839349054,30505942506474107692912768907484991,51428270755450792017720087514430746608585298372090002543124288,28272154979053443783738425608654405882642071560954605434261463170346524481,28272154979053443783738425608654405877324672631624608959744371400779112258,1536052452622831135048976678287615937080790949628190305027102841750143290626828686140809355075,78947109103705600464721332162353505661437805475148458264502084,79549710870302721818049567946981441701463341658019977659588421,80554047147964590740263294254694668328039718529134223181651782,78143640081576105326950351116182924424256414038460033928699719,78947109103705600464721332162353505725517515535351430346350408,82160985192223581015805256347035830866482211462714043935104841,79750578125835095602492313208524086962698906972039854682152778,231605493588405811476385182586096893039611821817932083493497054920654557749068,3451190793341484836882132032306461319557702370918885305642219464761193,45169180346472129263819394335277638433872895510776668304933555319412563818,28272154979053443783738425608654531129817022341129630364446948333967318891,231605493588405811476385182586096893072276271073286905058966181945570388320108,28272154979053443783738425608654427663372010532200180093176121720844722029,127326466628626002568629226944803746057505088629365647641190672627511809040053650342420336,2297546655961941723015124727754954188701823539484588208794565253125798543340216178,3451190793341484836882132032306452678764453220879658353458934971801459,28272154979053443783738425608654427671348352161636081474577255671498219380,187506402908060441290158285923781266857324825223801676080452519517406011032549533400899469,170161711527127629623340678037192253350,29856974723800339718409384119148456,56375556011562765328302,421296174344929339008017980161897734508942894091294318537638158255,231605493588405811476385182586097071418348162740256189998325984482912203055024,30505942512520507732433790361706417,25317301314020008175826852520709726063047391033842563092074242556521127418106770300856,2109703727635435256167126376379,28272154979053443783738425608654509339116332047325374368830961197473013692,15542781570877197579178372429810139452856596149141583371769657435208447401657645604797,35421784130496558309311,3723877189608089100496201883584,2535534550886862549679277121473,5709649635920062369688077963029934654043496386,3451291176552526201284727638693923779045121774459302719617458318516164,421299188604413381972178784159637827179249382557254831161447194567,372361697218184384223158216,642511599809138600658772494793726065516492,31732093114755835895757,696982703330749432706229756585634296471503,3070215825937757376390993780693,29856974723800339790458168908750806,6277859094680280881148084208616510589029886213068472885208,20642754292101847598926897307415633693938921171411764124076936659397841797793328603099,13827638161251022980858019092080544924147720156,85080734143412214383964900943617302494,37193104151254522699746,421299389226385819457663737973044272096624348933054374475736719333,3451261558675894175056800934245347744725725216851088995535050522402793,302264663042668083249225706,2179031998088632935745348804588,421298184071967319080406330135157497898972315002248013426439135213,1822452069906183584194627411950,421299188506312725865443628223126758584782986089397290015858794481,28558900509164714169720502517014515,28558900509164714169729298610036725,10142324030199653918863712181592061,64487273602633448145364333371887434416821944807640844481691337301404359347407860527957608399208530817636823670783]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 5306143455549641419319120162916515141678742411980806498968268862786690401679269600561638663866877161393680103450501379058773974334368015248111047055540289852780264675385382894160633153134344110490396289075249256846940245084979196225571216675822446681153496305659656726424387147070750711797354035693155837379922602664859077019236307778724375988032193664368527915955477554859018349573232315244351123287959884751606645619849785347166923643149610637560981710080547613441804884871407696658396769109177631919464399117743144227102108345066530556026910689475529124579464710230442922265679469327597290446839519722350176128111820345645249358846135806208768351210078983823406687769292118955700925458123299383627020712383611302721272887737345816856619683279343624888030232731339517970323284618444356195913240283540366334196307460690438140178855400913703523579251142875001569231402556349218340219751518651430078083633537790488839786714026951635528057331315104506455242878105866578167368121157280187048546747151753294715960691557743952069366272718323497983404993140218374433089656626918893575720109538903898207504989894015001790687202376625963238507501471508603828539890409181885878186199701402542719768594830276001863728664458633840718927193079572387180605717018320405362254749880472549114583236067142172873460213833116315012504570468139496105804481692395603289038729360518704993154818896332980346565630429258078773150284525844525612085435743951176746220105236510853320377869679058279093639590861809005156474600850470733709739267970641412064231672251404027976615363555116712643854618815382271112654979557641034756561306554707125428157441914174650665398775270554449640309197515425654472122099024772913169967261683043507430314478160836743337283467895067546305331224949229340853387709095629122146205963948186484386793784082832109957447760566338147512565640032768715028241180012889369520675149190680045120082940025655200799677666850715557827372941380016928298146527404515780852559928828015341306596547126023188520587639513085472662382518032546165224337323942437247055935219137547380675307284665592897645274599354564732603184532765883172769605169804015435311027674779108529779211179090860588791675240750969558613943882163956690345383052167784969311832799826087207083291028942322557887070809995388885167284983521232927559033625252374863674335793674587215840878893567400176217837095526970104044644363282175134913063210635462576786639072019551225222217994201027204053774371754268738106967810420204540990992584415284910743515377595434999862489609489852687228377675322737920583929173195310286062300620526394984420917762144366814324594564569414123780767195862470230043564259677734615469627524805836604739570747282824746691827290111233675166450809216053306596264878468040268389623686967101372335678733946247639870331029567344226001850999878982594273098564905153482137380224594416773496747978511158141090387091459194301628714311737291543160894339324951975454973191027887135421205979138396339734067388284266981256574385703875138482750328553897338907321824289496127079680207649852601774505606578330157924196099669062400131188291110773543076818743626435659504)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [51427804804960774147532343614280367295716704542242598448177152,304682955638128525574447105,233350430457776687796887566,30992789678531565876407684022771729,259945322245334287285592082,30992789678531565876379096182628371,257527470606111626542817300,3783299521305122723869572931606,3763492480381156550302202994711,1125519959678431445953234826497633251140116385191567389,374793864665728548914569254,51427461418197257301772626912508542696521130926602971761778729,231605493588405811476385182586097294425795495586015293099956756585284714504234,1260185640645902907242815131148271986925610843676155948,309521760077484979773546541,2535609513880634130754865799214,2535609513881066546688106078255,6277865082452489259975596620413908288306842986246858776624,309513495017302269079625777,454574852247034997724979250,3367308141019678125708656025651,1267796893239991584389442707508,3723869934872273547237672099894,51428123608937180416525730488237039450591965644180733354745911,10142205125085246017967721440157752,10385851615280202633383372511420473,421296576986803488166113395293621550869839504010142684237247455291,10142413177598518121249085675249724,51428123552063574950612308877799736124333855918838536784486461,85080896432375420562882314982115385406,71786750255154611560057517348058439743,84415795567515961472821514555293179968,34125685129325888849914315115129925744085263878503610945403396056166899779,2519867467297588818228381018971634971780227147248521400519137938554229527538769988,280462238276604214235244717743524681238015568784729865642316426690934207553605,3090490883059083029275738833094448981859547593269043085237871101592409468813123654,421296174957978443015445106309122020555147129364233757257421463624,10304702135972683325216325318254666,10385792179651207171816620146729036,231605493588405811476385182586097740478815743753897475990518888152484112703566,1693415217237803623514300417198781477167184,51428123608940470222490088157274430919187113198766927438585942,34156786144698122583623128519909463,32026826666780580814937,35421784130496558440539,51428123567026428713606094284651900996822683151644695754874974,29856974740725743986920746115440741,2047303561842684755108614097231221586862190,286550102550648480237822063,36602375751213969743985,149555918778703749344625641970375336055,2179007819572727036320462282873,3451291179967588421155256809061518673099730980004517093679490812780666,110348280337824833009084591246181799307020939501693,51427755690266908698289157773064015255385020347623861676056703,309522350535431527503634560,309522350427358332196888706,421299992196059114960563761203594915542788755434199863539084468356,766338759124660495059493823720374631405219103005646985,299849024291916392299143307,127326466628626002568629226944803648007729335591383100461231764021608228921970922921074846,3723878398533872721526152503456,303474179122051077823406241,295011107998866309462499490,276868955662447781113241764,1911609144309572031849968476325,766334374129192001667733353031172295360430297643917478,1101550599175946048341196533011340173444645951165178026,3451268142100071586105861880278140307130430367072864187892646232367275,51427633057696738021292295008231197606746888683881640475664564,51428123608936085717578095448519819864688964349707959640957118,154206675261193696308501428277889605823,36602375751213969744064,421299791108115241581786819394481106248014772555743141131646836929,2297839181240535336194228265154,309521760131525973862293700,298640689669089370341253321,147559724025512351499067132704340123851,696982703574227486887171208517129172656467,33797804220431612354904,2456293086350975039905994547548,51428123608937180416525731818519799763060239620327448717467999,3070244840157410102094338924896,20771574454571847336573745136378209,15416493386689754300513593473180004,299840464047936073667125605,5149771110805320663314650829302949860018887292228615955436837832925545,2109692848188682590625582424427,308304569143664237196779884,81756933848534357692519516704634184048,2139382855178826843498389610871,29856964820279730287453195519697272,15254075620891415865506705872920954,270826244305052601908142459,696981373615975810048128034555024592478589,1911605516941655248017153761721,6277847120231277195881396818653923744458030040732461867452,1881894954818214500703236727233,272040779574323240392761794,304682365432403356508791236,6277859095045790094952001121926088052442378905323268645324,51428270755453713103097993145567090692325881775454481743782355,5709682303027043301730011855023843929941483990,304685908162022014688338392,1897367392932827539078468136263687758817470821148439181860863339098858114891817446,11419032457894315780409730679509672377296789992,6277679482703178662550027218010672670535883360437122114025,299836037099420410060481003,170161711725259698947329501152002220527,421296174614666516056384780476940088453564055334155235446199067121,85080409535713575534448358878604599795,2535534550739018343728563397111,15543218853376228012696643419087756078292579369644738709330297620692948249208535032312,550802340579949393653063058530078807986977064938447358,1897312203476220407614547415745314152663848993587807210948997994232551623331291647]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 26611212446952430604319172334422693934110050355841596173264863469643421372556071991661708830337978936197987752625815419586041676256580003610870729149466410125259433073495451376667807265457656357498652347626422255103070651163462913888118757288661431817136583609695810806993129273340503490052883597640475033021425265288173347856213550661876109019848090624544664750805541685761227381574843842700917419796584061302842871097711441488848912103072270019177266306308199396705126924079602239757351997272954203295941642609545677899102131606045151527313994185381453197681469708113681843002526107498961794670179094960170831835288621287115561850213770939878441316372967060683704902994500828176956118229858079079592105258122085776383638776849813660374759136774694652046966845332561834809673447328533519319618437706943580667523869764358779014831011990248783838773752596391559737440119461761731852511812415459865241554972525445434406197566631503165287981914367944270142681070135572738158320131553130221420144563855109219904870395255985654268034492476411720205164825427285809165398384121212996593901725924427358563224732089634179757151285637416871423355595909744534014249264857987817902206326144834685595598327598932283586398535782259718370411045465255484522668533380644281676935073303346114360741851067274894223034199279733449314743881281649852109690888975567957374518310111854181830274962129968586924841762606738174443346265635335573238727331914202688686582276056438506220594248627544337232698639525065701258769199186320200392376777375811551309121496492252196329951825368090863646095069659331274775126089847464530522879506980786371582923889102203638730641925869048953011231162848141817362192892742718359470642852920293945347775457488405064859028705160041788258871891904833296071434300284443977722637652504554119000040918044515222931969427870483089326552729295986890461395439483644788028145854541911757286301074997522002763175012700798834932963462297678174020734366032418325076548089287977507587178599097245683401562686527080150189832955956464663561804912158395923495435584760044552242118207338514432058875795647039537903313998225583619944659966486294352237234650948035341530790958760780427608452977503746351157833150927159032061807582278048598781478259398857401835799053288952521929018499152260163651194915110330659814587933073345477633835218416943317165761710379546535219620507978144023920281838904601486763662256504547549665792927312974776260451465563421573926120185692522879291795906458897960046081636514627225226458173372143009215067388084209875194404693402936763534596615034399978904203561094141156993898642619546378953290645125770102010694193607989460049390361139666818181680390081972359241703513522623029933085486922768564729311589989982194893065656096998805047631027249223348974062820922786180558011781295478661772246581102257587946702575224826465769911354093363720193269143380412431387254891149307003770727787762136567107367274136647422068986783377377661560159122255072189866604085502909615351037349043875505330758517093396882525191496107969245375898230492021336665650735976241995393875186352563174073138949173100126029182989445104395515614222110281245449877105847508719666212037098130709653336003259439964505723967683890063296262902527992651962665296885204550674943879424823695152770829035021446673835467546563003657231753419247838992061890859751920681163355410596664083805649844431681563947073462)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1897312203476220407614547415748308038857206004753866879120093600184644793220145673,2535592585820304712929216012810,309522350535479910310224396,4558181610442859026,577740738759210812852592736577330068018700266103185948,766340221518327633903636953066636078594173219177407006,302259497323733291151237663,10421538441719040612388050029858603770456521618486660833829,37192960000856573321767,227301668748563888369738280,309522350157098365767033393,2535607088944868643863924449845,309522350373271147880817207,270826244377184972400435768,3723877189607710771740029985339,2535607091896437827024165184062,302259497341767516307956304,32912919032622482006613,28272963859736520923787466939452290111100947415595553892615522200447263320,276877220794718876200477274,2179001770811017834515887465051,421290148327272349453599850599398715472051540408469210468372095580,299844891680778949317239389,20284846164661863190820631143326302,85080896313541645766305691673683796576,3451190793341484836882132032306461318746455538231692217280365350789731,74445287366444833145047757908405854820,36454045257665012638309,2129479333536252114007060914790,309513494981273472060662377,295009337021345648611598954,211586961295182409473630827,3723878399419406447471489753708,2535607095438789152135241966189,227305653569562776970371695,102674415291250860762730781932297049032280563655282,2535592580064145857029725790836,23204007592447390921342438517285494,766340952447862632358179432751523377287279343387976315,2535607095586705448666953327228,2535607095586435243684427375230,2535609509748077029896919753343,31584104822205691110018,2535607091896852204368834634371,6277847114750244642476937324173557978843061046515607184006,10304335654941447539871924840080007,2535573237251014023961610461832,18824057038719933631408865756586633,28272977344649984075909708973795371388763833383275398118252066789104460426,421299389299987513613435267401731139572604861034950030394947707531,903974209010588070967430214778590519933714138139239053,15542781570877197579178372429810139454318231525604809428872159948187359070259492627105,20771693316163154681712055216022179,20771574454571847300551545187181220,2535573241531253205581731504806,2179031998089119331102979891879,24989077542822274558659703529972392,3773396000990839699253975032489,10385792145795528748373012304929450,2535592580064181927608186348203,2535609505025620501427032957612,2505855422015377411451396956845,22717259503954093588206726867985070,658865096222845454934085231954108244075184,1257898209957062497617536918193,84415795567515961472821507958223413938,302259940063625285337195187,6277859092852868616599690825837172168658851013538881118900,295012731564574960190137014,33832327020622881016240913838121655,167502525477800362327216089487285265081,309522645737366702875648698,4120010747443595235205391852219,3451291181574771691636990884592997948056050688006537338372959549956808,22717259500327316129411219466265290,2535609512109260299920655524555,85080896155065975120181635654026568398,528176726389724575761953505603520090120914,2047298245255517245697725011632884347085524,304684728399063645894779606,421300394028643904358598300195520666854612254154726550069820433116,85080409565408413800796561580231369439,2535609509748077056289225482976,20771713103856247245088349739590369,2228553227175538874366638170851,37192959791948826976998,3451289536471703619350703576157564981422030114409036976007277849256680,42188542562854931659271376759099786868153683368951738606245804431524897514,3050435389646198234879079260910,766318296228415364080813869386066670249859025738113781,22717497199321968325392410899391244,93544713895070234873096670417254745962394603987727,6277679482703178662546701713884413103622755542919136125716,93544713905962594739360341440084328459036120032100,1911606726310358865399400899429,766318296228426261757105219464782295185480784067928958,4152328780545731068587881557434287899972117148485408429857505099883407,33352689637216824495667707992064191398121387622501254721306307942752166825,75532365939267586465863935506782445891404859813279868685362112,766318296362247067832183963323060447701230440235115484,6277679482703178711558664396265125438200619099115013514205,231612119345788444852855629076654675159732414740167168775567710180999528948735]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 169230284393368984627510082854354866248142772588875608655023424063489787150739635048329825616814134527902068457329543832104076415388806566906850586320950849262195560839804410992625698793928482729519062308064018995288684257676017088513164585042702998088356386607614438788771879004632262706876297493065667702084841200816842799736038387574712052177236962282098422456402668807748948448388195515172674588467584391054248558303161691555494513672559919686312484786802815313719147820435232301354159008184003176896495503107887838617145553206095801181940693113406670697904567816940811301423504685526390210623710775222372147596797134279847304310088102767922328780953337201865528522888547759108855803042625451714352860164499169234723025457545104706826129536634081460918335892716303163552916451463234988540499102410115685417442991456495853402451571531064685427992907894783717484939656767489448330609659306496477432132419068519552483442421417751755291000731659148603207952481689436182344689979929661274270815203644114210103437916697554683690787473407686317623445955364207804895236681201541933392519675315857393132119674472523377542267420122013673072202076263737084359931359196484186181139630556205846828565498394576313408775822144239312127664143771711268508175582686923888403128149426848252041312415267981743082602507559789024351627394281651840749571137484302098380503141557934761257652978601185258424868974250878840996318454613038823137055011884583686102384905594955423820972607988283145822255950181578371382262899922227406303116671960386634955225674312810959538054380799603782729330104530529911687970295630688154497710627651002492944071044402008742408617266482980317718965699350008812657037737323628419350843179959520060153914555732143356906472224304162718739275650455968463565588350866695309860982302816696080560957523856006768873624203405129470478403798878539063613008317908222422362969799272381632057952814109694956660759280505695119615274528348525914168665990228998127385451356899743661854943663134664496566824135697091150047987611082197364436998743886601028938708232966237787583989697990272517039871952771629648368683185601147021906843183110864389080425832854773351709257355684002262246131470830911981351850794466067212778178609531162640288002535709779722949037255982195287382896520212364016237702914474060754894123553920412171823156551233802282168513209298268834943780718887524149421193719844728668890785723829674671508267434537081742680809830219817699272095512505045333126973089127771016325236753475523820818948432721165133651956040306790515032100354685293175027365313888036712136439753775977089596635246053938540128636027738987944543301830683358802580827221882735113955755213756158852849181351616481558630937477375350602209745332778707512103622892511225472305099398403358028006040314288171722538922156553605631275066981012870812647547918297663164189478265741382086877718185320958517006315816925373494026183199323444698638377050811996507417140231253634290643706916439137010035661590199680898023169955507973556298088585517004998345474133963844204594276711337587393130029287535138164590200257960230364691996792779649626911152003619510115532525978788166251155833973085982477220548344967264540296400)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2535602251470738844640778953993,10304702135973716342882254030087455,11419032457894315889360543394819274061925033393,3723878398533530386368936191410,143573987109859426045422714321700988380,2535592580064181885826744755677,93544713895061593917271299461520848606576927745530,2535592584786602453675776189947,51428221679674157765828085564199262699994242386418177007855100,305894244748919932557600254,20771574415882678739500126695826943]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 15706644816929690076858343472066837157154530502092794926975818672814567605250524064320757285182675577248630001690220138854273176779155442621612781622324256070480541095176274079160881560633443998407461204461532723363077145484663563321788752761050091881419327679435166070783559052984245708607797473526029897192846959526194406293669325374216248331713075847726859901944104739651228554044772616182888605312258038374542979842144128624167751555354437998948698895955190543306238826607818862103516527149568100460742332685119259657188565902534763004924692297156467444757381302988091528854559430622886807269927040692147191203876635578393460946493136340013470309007670980687561182409303596022458328604601699864974589137582531037223088289755744877627886599085658859153700389688901613819148107598138652574324175996731249463305892179023300326863617076085459125103924203803589525303759643607935055658406801117079703648032836995788882757247122666767470607935274770694562410229868408449256513014060910402549991452871976780708299087749621302959032447660758738346902247767512396182808564649553667250530348723814743583379710116491235431718694354562974707944100387105276131743211641759260880413121482315945426088180251542578468694823034520072460040718623798784224963924477075572356049027465954476217017669280189226463416177623731194892883579733328097152591941805177098522381089492998711315401370282277123046339070234910737478621763139892950064495833292646086265275507651158276629462222813993883149708578988247508269995596124000167809874697250812369729878796358694249526925840231198361730761561156183111541981298403365346896488671182444508157435397127611664511240207148532952917632605459146233974788834744269162787453237606780316098747486373596896954220911019572740124960194266108052335909096779525875063493592731815197805629357567652312621885576037161312643985338400160106279340920898956608653395373374996311703077195250449702157495375287923038876835511895787005621722945338243293473999279373836399267734056641843647212189106028846564047057637750378988784478290425542565105051483567653974207793410091865768000558738951298213442254964613407285761601671970911441843872003308427148132519323035522774408532913228444872832522997090649734134235526953350081822793950164399763901664292856098588355261971136722782387911669016367456154359066725784922437592389228268596969081638551584449549862788649469314771033955897980443372399204644348327822934173267373719439412783196798523907326799398923015426671185072678156018500104828933336059891531915105808916351495310513883770001300430335884177134497758770744893903287675539250806055516851556030727146538122580243372564688013265570247931839400017503493188801083942356150175856874515949851652993747205879145894294010356798612885030099770670510226913995857768520088280106271520586047587187952197004934105862068177076381)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [479174069358306724394671279733439860450914,375988474677028271747278437,3050406370851734953498916988539,3050406367162404157555710797436,2693923160129055651053305276032,2535607087173963251170688673459,1393924860582802219288001513645894226323309,304684285785520988619188078,290177175950145438522713967,34535439787401395218288,275661653156333624854226801,30107680711777067640690,167502525477800362327216208232658151285,10029417137722605104468415081425272322568629328944585385852,9735177993876354443663612452212412959313831417485333768061,37192960029468032149374,28272154979053443783738425608654405888624489968009287535827277211993974655,11151712112846314364934975364545932863573763971,166172485720110228386743445378624300933,35422018535405177448326,15253956775020424180203468629649288,15416493386689754300491601089570697,167502525477800362327216087286110660490,304684285785520993182590859,2535573237251068093547833894796,36602159508052907960206,421299992245039103315200581563920724666111259935644652537931802511,340173277391804101296569083822042062812317425676886068337935703948557219047320,51428246208577892951831548448466444771842216305829885492242333,3723878398533818651929459992478,2228553227175538874366638565279,2297546655961941723015124727754954555192526057047402688327010822027918756231260098,3451190793341484836882132032306452678277635773892319124018192807372741,28272977344648175363363576854720153347804245963038871890742208887726188487,421287938640317973252213382849907962719225653930717092642707089352,3451190793341484836882132032306446029459913259350598067499216442369993,22888965198737846837177525137180327431571348751011346355326004788221829185736656529354,10004897209068750882734681528990867382862591853794961041355,9612578350607083334994944690040388231856194638515958884300,9735177993876354443663612452212412966545693768290647058381,9539018564645520669793744032737173391042495160651145979854,9931337423107188217533480871687652542048892375930148136911,9710658065222500221929878899778008020198161819084546025424,9833257708491771330598546661950032754887660948859234199505,9539018564645520669793744032737173391632863037399982581714,9637098279260937556728678242474793179384462341219733120979,51426750322304440094264328961170633428658579932351353742338005,421287938640317973252213382849909829047575923542244534885484505046,28272154979053443783738425608654405892611849407102234817391803598354753495,421287938640317973252213382849908287277398229317854503112198465496,421287938640317973252213382849909504340832412947642058768135137242,1897312203476220407614547415745314151905552872121891939911794753650310892274984924,34236113070874537870513271208926352690186960415224468207019669735304472541,421287938640317973252213382849908287396257402921224579696356141022,508512334962574971465979741739182557822544334508532393811798435808,625343158532380600458982553700754362526839265774570180478201112549,3451190793341484836882132032306458659154411285654239728001134465951719,2786652440900365332484288568431652277964716690879866810821622169803814428720900073,37548951317334008488481954022819324907365845847852846987380290214330771435,46051902816579983074601573245144620267444068093136594969202194969279473645,1897312203476220407614547415745312690850039356818543163532654359019565157823850479,3451190793341484836882132032306452678764453220879067985590982228223984,28272154979053443783738425608699143511909335922507445526896299305579489266,18335834982583794327191933331789465571369120334748184938241777723041897702409531598835,25714074061438300436503519118419498270245952867040233018042367]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 3618526082066356086142092654406543573682823284327869556173299146148740542361983342227058585045059692634768185336084445002468143513746795349667463412645028886338167554727453495264688995393766843099125567861884129307477334435394101767306708227289074569626826341008931389519549526863325066214042478227183834946438212038225311001158470279603248820997250835324069651792737889165079104383046799638346892349291735292575311676274016690856815504586142087142693495459658683139020996431901717392284905718337227437986833944963421572531377358245884696895997642198094879187416719921677713084774798675812305340073716442077639887187117391176650894133131579450367219087338639656385729715957651202463311001340353347061822356220958984267487503852700868822318154275534250703385176945168952054728124774487095390392533136323838025859947290545492549452103354375754314851469402313719664517045277370984046271170425587612997852017898547303397616755969015332446812964006504345851740538272221198168346158089534202915388901060542803358824206312951879420709496687176900215007004273794846260479332707976279996477269534408001359960768545267390115459672599596094995522380540728468362384126851747642144041444774143298070899975958423735595306364649167881159764949619710371466562659927307334924125152098601380708817564608378799401152829409823157006632187520133791734092457125562435702971999883215868266236531881946586214970497451628152266566883820097844430345202256034217862724578979810487146171903445146499080363375329568044686074115032561499328300499098882759248567307162135810341413539056624380815255338631899458127043949637837395315245211871216219328246832258130292918104573037996198286461733109024889070435275576187726606613652340235271599956273885658176600218661657263835384007748814883793052124849164522991191852695837583290663871067245122755524853991369019904106240408853095950835524216275062164035325385139358845444094024587829862967197740997671983214256636263231859991100786892892175295430933380030501269695341702072748776008220193452041227665533444955942956252914439776893174819438090841514190205849798193779324970115592996330155935695328520695671765198435197397064555531342715825421775435813463509207624453515696548895913503711354851990500163106754284237287148337444536484924804456815728014310570021072944512161363461651676130583699833694025321559936780684308713390468135536357238849052218920909805834849002194365924494890814749495631639938353219805934303301826180617019762565760266345176851879189281698000878830583294179152344842525050002538477991683969208591186079722312156931900783281038866303534273401253088483822123222692845882378996210925391126406969837132440961760667242793065493383045845924411630084435214729563038961354199210188168300598326222908788609481624757822941752737350665649308887911906842370144132235419015647131266790223733312450367368821024863169911376168901765387489363436562961261497191297914112500214369493049152304594882946476812921852881458608645403644276138390976252599433901726145219633183887906378970747456934530999070221284319945812785077653922836479459666276942357207683397762074542480902325303506666874580895856623178530409764132840)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [127326466628626002568629226945004662409774953862114618955130554280037477171371057072809985,528176724523742892225999826558589919176709,3451190793341484836882132032306461318584008058241058231423742372882438,4090275999424091673941211457544,421287938640317973252213382849909829047575923247006553313389815817,3451190793341484836882132032306448689863392529640858457961241120745482,309522350157142350796564493,3451190793341484836882132032306446030595896557000582195088417581246479,9710658065222500221929878899778008021231521791570286651409,2535609513880724259922824275993,2535534551182082497060310657050,2535573237251068093543807232027,10385851581423638838244436716857592,766325238628828859482838914613485073468376704058042648,10304583307029900516083011270191386,46493614582774579156997397620419716227354801221852902546600888890051832091,2786652440900365332484288568431652277964716690880596977567353629939076529767196960,299849025120616125385812258,2347385801311392010981060585763,3451269787604751581791730511970500890124300115310979513976349986826533,2535573237251014023957315496230,1393961414839513652564013562172887598541097,3050356800613450082207563688235,2179012655275465051884344224044,2535607091896834189970325154095,33832178442429691468968392284318001,309522350427393520863947058,37783454024602115385665,10304702135972683325214126295198018,30992789678531565426005931521190211,270826244899602522196093252,3783299521305050683868794792261,64474454409112588224182001187087493446,61873392551091720833690391540211492213973158886113682654669128,309522350283243137140697417,766331816322898932927898571386348017002279054987405642,766331816322898932927898571386348016750077475854657867,766331816322898932927898571386348902626138578140703052,766331816322898932927898571386348016822135069892585805,6277790239317188058545345096796962956020539781405123291472,34093276356190658505043,34093528557769791252821,32322316867520503621974,26861197825991664904535,309522350517430316153350488,37783489987423336540505,265992165457110434102782298,276876482852898336198142299,93547479546850252470167709966079620414867177384284,3644649025913052998198540937565,766340221295320181918330810797469720108491650727586142,766340220626297825962412027408835011005129350238873951,51428221709599499291925562413102839818625769863953651131132256,20771693325836921917526745779054948,85080734054259980406329507454762232165,3451291179766622969160592877773455554113580051565723048725537573218662,249914336579042632531460572692985194855,231605493588405811476385182586097740582280194924138568557948699990403849169256,28272154979053443783738425608699143511909335803637396461594595654382692715,41525058275366711584053843239995368995644217001573006388908160386689968492,696981374102783355931824569079836967971181,766338757117223152782361646199694621348031172199459188,153688422832194949623592293049797449730495268605045588861749589849347087548283895061391737,855685300840720542574389372023609699924093547930387764632240444279371455593410881240909893385292968929664,696982703006230871793214337769265763068289,421297581347493315230545969669667964781373239538092227277257877896,3451190793341484836882132032306461319719892341239490689908878765861259,51427682172385121947338454780059851799090209691103333296023969,252572791916900335020896748283398367650,51427363404333155782694848714434764922571174120599869562726820,766318296228415364080813889206407548957275322932701605,51427682172385121947338456109855804572927752421221170926758316,3451190793341484836882132032306452678277635773892318781727027597978029,29856974740725743986933940524132783,3070244840157428127490381031857,421295371513464269552614710602682390498377777565024857085707725239,3451190793341484836882132121672779644131224933302236073126226362673594,11419337386787721847617069911067638701655337408,6277754313779485539011163953508631172386287313404405656004,3451289533458572186720000170717436139825264568237512991933635050777031,51428221643740215626007177859506020608472868851989348034718183,1897366487865148955872778114014786746947732060099223125387989417673219215084399103]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 6174467818903215969954251871962329380174999583702037658786106980172278466336845617792766420373829887173162918418351322884531738233252835001619793871543817423948146719020696580114723459833171949186462756276710228884968463729135789613802485600458589566264419913014320903379566890653923111742656342777365170107517783863405654632165976701840271117582545265999889912397257796831065165775155578941834435587663459070347680691044703431642547617499208400967054309062580839642450202746275571738333956839068679499678969603870209374647915147729864232518346248743051361834725570124452924109280009313816438305855847588192264851152059078660166986694285549005412015253370193898100992950134280833895009757364216951186171364196567222496606907547389301136712882314596486893500861924716488380740778757361106442720518248966317512184691727538704209808650337395567054127277952271251431665271401553933111571609998921784634096783621725059415083286047173927196636976321100096012736479006308832957904671360687903887698346267347914043455692745935360056226755984543685506330173196259917200568886139381790362618026353315488456634402303341935549020129556214648203986777099873902817519654780771064666864355919002760291186940520113214792906468365493094948013924067319910251575111172599879836343700049960160141630567130166010212917222083320425636418098967409884853413438187791830754841066576875852698983920545342901742572303313969790038184485277412230051976381020136572328616283367123445925428748683099252277366817100189866485925241388695541268297390005915068567648889309489843887860477239062234045113352039047302943924119320192837225344774128763998984657717041892554343711916273854187348749876748960494234703582088560675521663143449097281972600093945358969223368173685703053420543277030654599440226542474402752180090616798855764278753822837485058209389727655560275105077939793160734440333489223103925999423107056783437527272439256288128904179760225602651684701688685248454408160802186802049196903707657323235902624856244393555610088619423624844143671797831725055232920549675671466269862883889149631320203284826241326041066129298560642006507081751357620017813066355616938690369619666613227197189172262944623872706905672841789660046674489150703549584735557279208894358983638147868141771697702466618004352139671304510223092796525217079680114419418561518419944929705259446104724233532961179576068624780959945744211035541285451786489025471475829366061460448760590009401284234920496029020297614438508315716503141974813313462786939194537460180640716624830545094437311503787526057130215769414717688059794731206174323808432762575089949951144886022555932240636498631500702970058019926741621445670326372133789925731239655089407297339854487514347397617527793838478945324877535961328791864590329160606705913895751791851639849025202397351775843961621652384759478827255624839242603241743158208617043148208129634421908148750994504688492683559876948670163091739031117003668879880667812719398199265985297126889956995477823260903571795760634082707641101207753329197566595339526846197729906663104431871530698525373200230572694151000529375782907072507762985547903742792667045976540969437479399919716960465884331619224962596378308)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [6277679482703178722444376499838222659987138774332048058994,4326845520656268923980413987242305988397312661,309521759915375184396987033,421299389300035410310469285084892240282863847979064755674139765435,6277847101595436403382946190985107503508534868290187995899,51428246235523233799109958255412961351874773013734245258406655,51427927413588990644885183361280867800824050470237944126286596,2535609513880958460305370589957,3451190793341484836882132032306452678764443314940902063319524417219334,51427387858410199389861083189976968520333780646412903666592683,340173277391804101296569083822042062806871578578016598174346833150436904971195,626988663089701806501137522883311713031851017188238284921125186514,315252277822590885446177379644276851413828939703643271949278606282370164886243347551291760011993466826011907762138111]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 23980641856771618491102484861561219618971314184064621396791920235289324794785557308167101101272939484659128751370766284748916780557605294680813693276525722039184346697702087523910836194948099084647327547016971001135422533304443929499286331356262856253763314887325165122070480521833035524838586024735432160081307809709855400229934861829095257057476589887587194642149966406503476093752425017080679002062350648239422569596276249186678223956875886151662868797771619216297539306111580874236428424669323770819034674413665576638583110535509578478475406887165750681138110965468706236617027778905830065871336122313826825385314372123153536340080412675746471883265841015256040937581356181871309454615808991070122250892792382878344569676756098264486312656793947045853266198317509526664683564822035338315761879079214286685983893223079901278370860001101484403791792912080067671622653744551156465714935156944014006791535234539000944788166756557195659828483475641587532466577775420968772831572969643379849888031422881410051522022190421039392516072485018917663472271012598651879794720506570396006678455005577274354189817896276084504900740370082657291164136464861063407537513147816270152311319116916471601714157474426394480825434957814691421735071167641267622126134110896025201549387065692043046785501897143148464364524263175073129992439712576099685830341546690218425423168619174663536206397964749284203714742992153383106385915449060205660564020412238591364114299218396525647835469624243778578757774016498502631762235033373837766719752405206476712921484906241459861380598200539797846039169421024959663094627997788946948895192278514949583899174066590011637414734610634656339526754274835030355006979081815051876727555216790075014159155420479703242762569232484605149272541714643455021901265422018919988562769205735080628123871221251335515667126424528620346685588042332562524842567052803761481959045465095313377097144536530018931546280852931513183655686244992550284046857856397360329125831563309063928188144985525621180216930228617091443353483343526577415057978550808945927599130981721247667986115437540338121668836440853998637854088165963294001885730212394525270243276734496303914222968292330726770235869608732316287911436687980254770352146100793663957799244592132269667323640024156905768769152659011870054190840292258963228265560754636696321305812273418187937812974538586395987590911108493591201288037514734458586256467091154287256144832585545306011866501586716898323325813958049170730838484735786421296702876002512517177789507052112697285012528152733547538656458778770225493898277014372312712868527471795594874364410903809461788563176911765809524656571317197358926730021716098259633283447701006340557824931137030819968776723658335530658138355431018519334195669361588224359534720490574776019753881787863935353079637214543562604273245791584)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [34977621147236389268626,309522350427382514473348246,85080409535702688561225941883231546738,766318296228415371392135803202908039549211275089587626,70524992486200782791893515200403143206188139228587,499301269460948690666630572,3783299521305122719464814521774,2535609513880147702404637830575,1257883702847082989287178284473,305895129976396709213679034,30505942512520507678364206554197436,2535602256193159342121871715773,309521760131561158234910142,146232280881764092426117771766425988543,51428148107903516286515771507989600458592608416673580325449155,51428148107903516286526661208750756191662440855506556370202052,6277739348002719270572592869709760997837035735043821448645,2416739461273719756107987201479,36602375933722696134089,304685909206868142147382730,11419353724993550700290926946542760591928307149,309521759915348798266420686,766331816322898932927898571399647972085615037120949713,37192960009647294950867,309520579377813059704204757,3723869935610197326985517903318,766338759927525437819781166243960780424750262195236312,2990990087325772395229620809178,28272154979053443783738425608654460340450392259729505041415879365438975451,6277859091757099336641624985294375265693775362483945909728,2535592586705766442863904206305,28272154979053443783738426340743410844722994653637309042736886704635686385,36454243479822439198196,309521759915375186545487349,309521759789221615857085942,766333278002964003490544700278428090524697218266869239,304682366927719370751421945,51428123567027525776498059901193169088893905175607736123436538,115655655621666380631313889023507574269,309522350283216752083873278,3451289529842569223374172353195389706108721707460088167848907629145599]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 640338737504490151599263670054566863628829007067492366046694345227725999032795778820007882391969051668250516485062359339089780262526071418356993549420689319560590176729595148563796823282458309109280292397962742403869329986515334293931038097786089315573423560874524196423989851549767544027614123835671986640908429148909491062536812461868711429470786699547060937299861455956669746973799199504319060681212673519366029627301305646915115703049727321905196004221847990413436272362899177892337496754441950473939170835678718904057097481360298241694506791976387822620866510500509096431328227719288863350378986747316420785548764571184431628611540350082148050787614601641920326234439468200676191709645061855716551285175495986205176626783428251285490519464002539795396845239429345213836742744811834670092898322105088037823251394296053160415267839468048916322221512559404219662125369183102226620190635174882344461951861538291677222533844561120813324501068474299359931538498543374835281585340424801966420447510296173967540636920213335278797412731764162146929305247269619110161330697869723404494949390812673820088670776276626634818328380271495696771889040520125036400477646893470864612616784816629868941489518624020405030520422099704015500286210937803118568084746678362361303747331994387189294277793757419589256070360787278175615167309964697814352862957054198630387096273210820129189619319943817396547456263414349164752806389885817210260486129232749370593506861930909358848547859017323191002839110597341994348433283622374693307367330571905349237281030577780758433927136416255755928087037236386864957082916252962818146544374034179645914176584583127606121103595790412564765988012591296333494772867414495905063875109957030107988228414959971583855159769415584062818327419900658691059465128731881716031686258236285930332410537198719386598594286590379572404195473827523810434328577415659077704889463321537654296836363083659570495434178072314675833425511585868373793062503096190768914630059952458717061342491846837418358693192234926125105577229398118479255969860860324223456568006157085257242434511939072139850876214394320950106462938857803449558174630958222420174970450414675161875444708002406442166696205027123502882745845754336913896298064754706014959416751778051394494618202374551648016889155204306586498863074618340437129058350794323035460888821560501573391454434680126969349383907398447335600818611442779228255740527480309620567818372097414518008901193962994356417820262799782949709349415159561751564573105421829188943082766276604713726229704986117506836364498173433687446244997329079822748146376919071099191739411192664642892239360123746247413666452803159502335557590204915950461060293954536774088239243291623753256775107548431837012391037143858318019463533968683341694479330952439666986757001808340023016867350546156671040535275313267614539565785330609557966310603683366059013015762688818572851981996)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [51427657673417325780125567426795538383356862493250124225359365,51428221688652527074880396337948526967019155666069225968414215,6277859092853403834485120580567423500945066323759957716489,766340220849457728436188603572588515487009593091337739,6277859090295240887387545577120425861485129969043917680140,6277802214497031874352623735137285011743170180278486740493,309522645683385090199990196,766318296228415371392135773492347982053565493152591815,231611788749523075270774429496107910587923007241413235799831561519367630270417,37783489974222216671189,28272963787327490032209950143396508300054386911959599148285715990272815071,2179001770811017847710027001824,15543233682906385983532084430263243889451830464679191497762320678465949663191332827135]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1059357350969594576471743818995840262944832917546970622447262855819301101080454350907013032183733591373950679729263334033309995792488947610314436528227280264857061665313207037919134296487051186151305946683490687567813292054325545116149847534001554950071288684316450413301595397868207042333677411581347542605687925377556938279693233774923529590466780878579018150267927057704070138987114978555024876887613942979992635907168640331380476111236779564216583443996922475070128360115434454408956130254827694565301073038401877493887620757784316080744029785559355787890494626617234368789049139605524054117516821631507229814670341145444293148105524738480833570449169255261595214387963839455954206549352651423918420730122387517382258476325976971491820385405239029297453218962079531890451652251307701677873976052702839008298633834424516892932818355096637722135230485067264543008354139105487226816176467961448419018321637338650298880367333187643962415938412542518653676019714513108465431124194209024546959254790164826523184334805623853357470327100769979221261770354041103363333732100744920937817574853495053332583047960357626318414434871592075790672347136181402676673544700580132112944923580412419427600753311425367578939065993638991584920295122015579741398478688824521865181614185925538787106490030939190949053544875078171481908034919898416545631683857024156303471572727781014967121301290996937173803876581826343473193768640931210818477482368244857069554416518911450311439400708286202521415110900862494526841761228924286762792557187035679267395321799837153514993140220830952634130387248646967471313163183621985460573024737428469375274069062464666694306501369737808494220903067102845143085091954068893263113105184848862684788939841451589249018235420231210548192758505576955103955666498977735109791160469993349075418394228934648598244849347513388155316859276298714788498617069438813272052618940153107484829197712495738833975916962648405934071306986426622745710946914114602495076538748328428502756499662009312542455493728323710088908745379346618450404411411623909228896021867818757277031871819552688451948296746246783724854408024753549689454923660842522746924834765420535955841655026732885684585654725375153465411763279220065840918065952415714987144139084127804190865887288688816901935959569211507583835214140083480144453425504522767982690634021075302963957223971473884568090761692044014522747259486464634489881556192092414130949393446769017635936291579834847754350819793442852591615680601220356765674016701076734423183281453096398597430174803658961130098114947388133300355274842527396834607983537077977866281541297866758794821474436730933763689024195820056974000379684386473114487474277555121639282789778799760556861311645597770781821027471124158457452700299508199653051144627182272750572806303835219171617542246207185814041726698288054559848767666884368522854053853)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [766340219020611501237750502383024104772117942936285407,766340220626472054522365312218892988735401611197067492,2535592584787124941598073860326,51427755765104927940747989109666406544246523215531001677000935,51428221688650701134465031047586944305478427763525839303913706,51428221706615114063533118580662072480304545751568540186882285,6277859092852690210638767600626881058153012336784404033774,766340221295494410478284006451664729585613049014169839,766340221295581522764215766711611160814354989038612720,51428123608937181843806093625708472641613456879495864347177202,51428123567030448913691531761588405998658576906868406472847603,6277859087371746860215102228639094735218463175420935581941,6277847115115664762194405457047353858132625508029043224823,11419206686454269085030456358953421190002290940,5675490061373849994750658889211391141034521638363406791117081400488191,93546274979904563365920310602019370808932436455680,51428123576011376475084485676079314280284722068935203658051841,6277847115115664653300059952691678388617089895747886166274,3783299521304600310704133353731,421300192867131271399365169195596496616523118200246936678318911751,766338759303180795511114008496776464702660856107151625,93547211709208211415086852975869132166536214524176,255111833098654743228494109,304684727138066746955477279,766340219823470998815309703263152647027475852100546862,20771713123201864696419969221964091,2535592586705766480247299551548,24989077542822864908524257444409661,37193104151229021270341,766340585734196221615537095212556945293072063666762054,2535592584787124941607737536839,766324873253419526757109363692277189599572363979436398,6277823172431001843117427803361977026113638904845741502832,3451269787403957907001060453726077090969951266576957010707088342954357,766340585198880331541039254184360826098230766083682792,51428270719522696152177241149698444895961078168472672823325173,1897365583129293524606982424422844473109230962013697230710298215270950027799212543]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 24954506003784241650708534105096222073226615873624646680436996526352252417468427105700184763740516415378813347713517602235658434705038287411255071789432368276252557009441589077542677908749522867156984398746276948754173511760492311671939632326402886851596007963931499846803861287249698153443181198056399381857334141524112845525214034813191632055537016009363150713802775868245008110262002641496876207154699449940215621553509580518843806391782133087663419139082855291486578399313690070448805073254477925316829316545464774904874291892478009362621007558862880250029439247963061744007964043792051877842504779744965348966014421236491349911441640265576068541743401175481407716935037379679771436157229101729425763307970288946335015686193715805854778020318734000015655211198225293125558285101684321076344040920187061627070876851839586471737711945470567323483515185504745477384432065298618631078802839052974503506699208782135564945796075992074302467111323446131814116383378694629996942308252859304212732797562999204379870791999489945789113034863607668238874325483639806634231914247748945014645925184199385252096098118697777775688247174134417010015562283921168334275691840318238438384082051030218416077360123511335598464831144896718199667516739756980732605330015684302448672503975197121189314469312487632052084461827327269604383389912297604019203590973916579268279149453471985175466675548358044346428605470397153883596602406416217520575971790426734453119877399926977118984470811490804473756167906467108083369502670661812664942749695536159519543806825500626035940152255038635791290220146807934425267414515877455983251757348464013952369873957985658558527127483093978480152239449187606676930073108088044149160904235324917755726516079244698257852596385933951952034555248721691215303726351803829119947714384252798271560065072081943309756653486639369942631722675793283741636331753574209511555954965110176080305342826684558326000482331358142481119577442910130914353874421361736241200587819751388702391393037612002896478404977965682949931326095083869021200798813974379929955549702187737330115154449890267605057718644364259348860695350919828818486847924550086249519297981046744224869806357677799410228493832975181670721947567134167642162108364089897579223810737804158423888679811894521982389701791311381972853226395543707357223396877429906957813587371901041995969747357439521090581872022848874916354729404199289099378491305104143318048704387762296592585498982141947485986120964075488894486208065492654409718302005348117168094810971991474067115648238899157993189936308543891840736296376704548134571142711599239284968446852421885043129820292195121818539255218052080302041636360068707452696028056391278430379814837887319398109754147242508908940761172514365645605561427051882831820419979652342078170343559475759516370737159487520904345322099536234783382518560077165399434791480951342046786871064662859559564488796521372962538312)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [642526221317092234733374724950148107416088,93545516754567813324842451622592430371032958153340,11240887867728256740350239982470165299008549505,302259497341767511475597956,143573987278232572819075323381236413062,309522350517443509487973001,7870416797987228882221728076182154,766338758411036648706676271241632601172120773892420316,33507709397909322960942432741176029,766338759615276889427167641787391590521999381147071317,766340221518452861802753622741582993697865896813835095,6277847115116021595895653429957680091280962757446304445272,766335469140290175803266340407314087233282139844162393,421296577035843346936215538569033865311379606883581483100235281244,6277790243337075895436423667508537161232410881812015264605,2816342263238412143849928106832392682968941469878478585012496209356830171969696612,2337507670653596717378963682187,28272154979053443783738425608654531119847325783116640186665187420793123725,766335469140290175803266340407314087467590266746483688,51428221595849730107785301298890607593043702426751177627972589,766335470032352654174948033853589192162193633975907311,51428148131860816991696883820270197996555729443054556552803313,421297380210518568760714355973930134621520231498472214184368452607]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 62056589825676448252251117061500930590377257958073010625680091872686963635616157702403781703938460120145560746211060845840932731831545709121176845908242641631048992936832348837354190261399468244250602507092512965550024484843341474224063675196025168698627023925128097619994809191170687812434542015281041906470854855845053524525140517746053480218027156996661060860939621829263573122199381569442565390378247951830899017293003361158692906442355983653127908769549331270342436887593445771465875109352936880365143909637523476735410592967009622334527680517363020548008644220728304290468214721775791658837343626144350633312512332289101697148283930906970749884552372227198473466445519830983746621210257457779658410520078143468842058790164058262933458723544239876826685374388885700563630521143746703530289189775532459226640184465662006758785818625856677784634309678949432541587908550477014050509136497800924429664973555431664720659827103541673778243982262580951556935800052738331941606211810471096358010467048598025230689264969979589892153402894978805825584513717836139200025292134456984254067931240791402982592606548029736307387675239573486709174864738982328932409278239487770251507484863819485403388788004649088600603822221598863781766163256718108976879858782948353091243523135309729715366515460819173539438671790471779919081012144976996966731679585645127117874671032568876498126824486986233763323069710036489380818952756096448346870153439399444712183164267812672715985662318566879175091600551405885413436232200281788163295238761702445751212876230890618180162449132100869135352774039603331248571103962647153472638811952954895417361747035277005487110789345612874396672252058545104932607244162233432026184346607653626590164400574514881604674041870169029888533903166855272680022200794506683370246216954879266015378565345083297015303536857524916437780713759587449826061754832079612194741179487464373629546016321704754003609783774585013110660417340826516729801368369883573494558125177043185358050230244026284606247244633138901891497473983852731881544436240738334559753250164369687154623873717241748608897079478535525756372151109620546184721423039991837247396525493660976133034646401342979879214503578805994079250843809129269795548947530491160883223768112841524567977960491252606206674499462102685048550155730742718481333438301335951824029113936989591568747067838710256641781976427062381535933324584363770526975755159748513477869045385353198594653638893214818289363511657533351895055341782719501606345363462736009529239941350463795403821868922471705671041758896624067036160212596232502430914531038428389650725524019397532857146147786579421211482353099058089384698824745146300894976597604248596000055701681444997397437984478977737247676429494837210254504130113077518763716632902307189131933707932045098001892396646781790528329461915217052273817633152415758232630859361075744379433708062855859333856917409626651569427501580673641221705)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [47377038115163771321789046370701809151656225024223477441931724709020972266,93546810197789328100984660694252207914217937220843,3050424504739119251528302048493,421296577035843345108446429427033535863335756757966834806767924462,6277859094678139976939924202430767375039526115120501929200,1159804610209438575586468366589166977463539,3451274722712352777639713355529127047506146598932757775981756978476277,766332913118111171447821117934274923391656804285330678,6277775265867002943558356569244717077294889799180046742775,2297896008576269410524477961465,51427804804960407880060532516869231880259489034582141676467450,6277847120231589580542736038274681829155720154569483138313,2535592584786602451478363682073,51428197159743677346835455195876617855491433198886339021813024,2535534550739288597090406413601,28485141916205460665634,2169128477774836288903786935587,421297581372121008805137752295341578538006183260452597345757345060,28272802091830602048787283716840536711826342926209586602774148162472293669,3763492480381408793662777603368,93547211720097247156556883806697119604352797291817,309513494963274468324980012,2208751026087516304783260136749,51428221688655085104159138991606599963119338069024130958013745,766333278136817475342565054266381126104057561925203250,766318296228415371392135753679259034986550011454305587,7870416793151525603732425051780409,10304424826523550933424489819321678,304676167848812146872792478,93547211872543747537137315438288943733784956024225,766338392143564837608210202875896969076165323233473956,766318296228415371392135753679259033707510121068508581,2535573241531253212178801407398,6277859094679567257301731390994692697099198359864526419370,6277856098236370597396472584306689958438791755841463039404,249915310332807878777754334330743436720,2466209908539145156716038895025,51428197183674668836859234966898421057862505838215677055776196,19554273312933297342194661053576646,93547211611202901652201208337181115584725044868552,51426750322304440094264329628218560094892628694594245922600395,6277679482703178722444376175319648449083572741936415454670,10304702158946406833266715662988752,51427902776913392053173170829865890357997511675361442401301978,3451190793341484836882132032311907166981120133117172686319053404157403,766318296228415371392135803202909367714784582177306076,51428099077021655240689097444358354697927911355480352725349875,3712319155284663714335894598929259801842149595523735596967734173801433468740776607445118117077243563507617029635101046271]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 3151285089733016162047648902467354383842979824571654630059810670845586654692244726855585206478345868558955837284526707894958232587704058135943424985757134154613659148203453033165219876084645227564211612415569160985189459255117127856306089264588857863107730651441383371353798516324002869764042638429221662946372576778874392070778762040028840018827132699742942439589440970253402969295864478957691386995075965445312398840556132417292619506732372644795958992289333648677348886992942447714615189223159700109912887977836234531805695026762825022840997403107393479545422552377119454216883225117946790831510123928597416705497866443442841235059517870824914608221674412143289797888322080837962256750399255442109578713543744103289850454041316781201196530555648242934742314167114680840716853581794870156628269328267354905408957120806780230719638788938965333907083469714742308367942153292993215714147680820858015031364218792128639755189121183790366501607967191341986590584157618274186313816339497540029385706723643842423295002663921471831168583148704274278855578820721367056148885559895773938761183685720604097883447947992443275732264913015755419853575017719120545517188305244579719344542237014878151684048312637292590934843812330369089036455906961757939666615629863025906766939832403460722658622437318233542229820595282615167550218606320120492228332155414366642671806773902107745730606111486224746543132387617190709534779777441661995815101951749136311556084816109365443550803557492291979380903916470824539386592759958659451235147652448519908299734321357521211286394131305208557570094232401592789901450941167601257513917471176155421759307085049721232674969018041501465608583442949465136650900986112077109974219591934458388978310010280641200804749287822153233893902704775196995010262486489501103217761627124878064964772833830481577812755028000507431568718926940069429510351256792379074596465472609665471331202890887759836628236825233559233702464095814468640189313004168793849347680262341477054349203385896756034559827607851069023754252695108189334941430654965690497653409833235212344117192225148386493975875407566674571013089487226134696065710471455545393678226395320746208965317006724380865166474406400218477125303952371231934778241005727929417925059895019478417155127388487262573851306783011531605408480981151326966223947178179693561301223990627848239648388273615097000986906889580643006673219149239823264249188341719129763336085909082159658710959559717016549640529142418725251788670551726963772014116677302711262715607240074823821449953515394641102015954787676329679702402888192799058864314873991442257720703985257690777362912455016853770832291047291685707782749402172616481947075455516404214485049205342348642050811513053466497796915703662396448279892693185415281535339470430954119836474575854354257877228195753930643468194160165231623866995581265745052787340993160190294720860451039165905834079485991948975952260078247688106765681334544047058619046986332507493554821624625209791545430637296118899296968873330413651412687342)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [766338759124834723619447108534060272452381955264525859,766325604004238192208568465540742309306236974944138788,421287938640317973252213382850574605344375016249654862336213431845,766318296228415371392135763588823978385679755030509221,51428148083954254063341983970170611596389362135401909665609411,421300392557295518857981964993466464984196471556004530965657368316,2179007819572186580172700563197,231612120114199587440456022160025986584232912414530414346865107398327178540801,6277775271713767750887819349650038488874609946135149065986,6277727379401015637745381697210465411149131381144615827203,421296978868443102110614916256391626645943029836912990524068509445,6277859090295508360212993086567371743518429135212780107527,93544713895070235765720814164412144618960336631560,6277775271713232500332624157926856787918644891963209725705,766318296228415371392784909634866945320015413909042954,766340219020611501237750502383024252346200277132949259,51427534977982122515191485590885807910863490257706552655263500,34979134528229899417358,51428099056069567767913273208990318996318155862459877237896975,37192671561572675008272,51428221706609631826712250146140601489661520220844449328445201,421299991607508976558434283180234206176182560011556935902560696082,51428221706609631826712250146140601489661520220844449328445203,6277775265867002943557027178880702101051377950441831053076,51426750331286098718762619646269400756701335231900322939451157,6277859078601621971746503814918927004383293921057360492310,6277859090294750134876243045380559529097159090921576773399,51427780294009393208553202684112551813376253552730835766392600,37193103907136902575897,6277859092851262935722807267404854123367053362702702786330,51427853853801566153177060222172151349605030750940217728218907,51427535064795685638710966292531284105224466456874735143139100,3451261559077530618387227650479923216150704371697556060506506294376221,6277811196886094801187613510628591416502604966012143449887,766340221295320181918330830604510052986205929127458592,766329988509150184917323136024824824194501789565237027,421299790911919891563710726592689482255146349659044956434144343844,6277856097138772460321507706696927443209353303855847618342,249915310332793356762895686434809460519,421290349194518900168759833174907122204483601515705390318082242344,421295773493228504942860202663845415366908222418903702876697573161,51428221667685458585873841534438124490714444922457828875482926,18824146190955681938067248637065012,167502525398566152379191990199242340150,6277859081524625257297345392796327500644333819930913191735,2942298726809091501553024432368874476188718682447594327046814706583756313801144123,766339853645202168512020951463025589390740606510118719,51427534977982122604405362732477471363831511692463520295073600,309522350283243135530088257,421296576962235661353455882378192747503651314839722999167975864130,3451282950837643064564656966609153057114758905530495685503701925410629,766340221518501862463590237880321719641336071436285766,6277859081524625246408309651326296669815859960369225578311,51427535058807913430566257036650787345585854925344379514566473,766340219912673979609432195829295520082007515756672842,80427462394501090957596725452319897422,766340221295516188549766946526626192889728089542014800,1557319537208232106520525846639697545606996,42076497017914592541129138197965391791213389173280833682132576119978669910,3451287886748418932636558852391821166700656421251692850759982363621209,421299188334577431528529916975635937043762089855240989335237343075,5709682301697815305945095982120036869661144933,28272963833402822963342547166084665696922437692307814889030762661147588457,24988770498633535441572496197597035,231612009659304668919818280871625909506904397406989267647011680840201200777083,6277856081061496164450475634375165839758416576796660512745,6277856081061496164450475634375197272272664587706345895920,3451241806594305856362328631300040295552261623246969337142526485116915,414712147443089191101821323035055103088160125527801865053456349179,51428197183674668836859234967385297923555945143896657456216063]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 5860375180026446607150177557222542865153858507118561493080884361438431066249690899295842330016101817305801066705286857493557116850247961984153136292926715341852502180237200783567323979128590143036539748111571490117115051341438799695091582215659317582132918355736630821510015164733881016283192392151331392503550974683637393490918479026542850790400768744431339549669367173872090926642758014390066421197827622382243582698788408385447799378573936938915742751081913990086173521857387647717044964122195007073679481580318219284241632004201958216940896448060281049290244729813665290202517134107751934904349603329966226044575177268015837072408935609569681306094933278128615886609053316211817023253190094932570524187359315336502441095465788464011098941469845121165648027096424225801450441894979589026908333129719097634111925533408425067899781247025376804446775466131353193452171675349206446267988891626554452998146947835243754613513352581157891682628868840643689705292567079948857293046328548260274562791203236070451578697121428198704962336751694450606088011767392731594738737136969862660422062227068457739857865760185367766247172450091260128385052401742440084040642044014137483727248680174444054186392403326914773018124539654015491531000244233304132646399752332241087054389268229813306894000240557925871946886680659647304440741203438558074741001921446714934836972128804508801884672183105765143601758584554100142358793534432054253822414182102672631755102153590897208875373052856255264602057112875111191139910499678905023392698447810604896262928877870031511992760485767278300854412621262361476757913490949856952531837524674485852697291776134506927683750553534958398426983006953314264753643594986299666761427796028974729747854026410313544053974314245247460587064729767530963544259346842998968669626520181585667124047595049031639432959860366766682358754645268308873720701365838127762995500574595345795743367388851922908743385983801189049703665654896259590119710088894288158820612348148735676102160818682332910493454647305629502935061811224729579488815677436538347780031741734228232499541934300162186223758992046234086358833359009947744495847440535615554328668901107371419314333069115168254752329859208547385382030945194579037671792942134564885120874725385738464054200889491101801684979219048030699554069161250212552199019374516532557975005366436226239526984349336791764534363064588731883313214060424247501888132461507395541506765097343931719318715938003468426118744025727632995696448527149035193654123297789986501940523463052282545888265784010061431500103283781252652379755246723225865416064806003962441715277467360417522742869802660243327532294894809198771061865534301524865818329665501041429649474216280525841395392433252034128531923943556493138477222607564234172083252808915458541914581196969145099296216462902085175876523013596337334859893995036758005200081295867360327180488578203197134846721091890501111687227410835238330048473327570764103011112872178589518687773235157702410072755407567241729886924039819769272066796855893648629758771874072005543467701412)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [299846663108712359662401686,93544713895070235765641571490360772155187429554458,51426750322304440094264328961170633428659908188001053034592543,6277772272711605061153534162272118556634641711201284176316,6277859087372059070647881657363076235274280252482019310013,3451254976456699566965937677274957202120748464808267403518505586702782,6277859089930088349390535315436072335456683207387008907711,6277859092852868616600355845612026643706522763083814189504,1911606726310358863198767036865,3070237586602510439711037307331,93544713895070235765641571490359511147290691582404,766338392143564837609102747776979519943427841544108485,766331084635378183094511729352815938168041591691753926,766329623133740852191593525667983221812964341721283015,6277862078334847772246122687904890902467790516011704695240,93544713895070235765691103603469583755724258195913,766318296228415371392541520719620467610570805333670346,766318296228415371392135753669587627150593087670598091,93544713895070235765641571492869871785512403384780,766325969379647524934298016455904973781160009466821069,766329623133740852191593525667983221794952144383031758,766340221295494410478284006464964536914852456376482255,51427314361485615991908527489848734662151590834737286477167056,421291956132563159889875418561316771409327131266915341610790599121,93544713895070235765641571490360790169584864803282,6277850107904572029216550777608716022533146147328751516115,93547345415674092835940057551490751345149560699348,6277865080623471074984222044808905992673467636862432524757,2535573237251068093545417587159,1911606726310358863195545319896,28272950307354156456890055002676693135810675673065951911632428048449321466,3451291182378387821366153110094405256936073736054235552809177702644223]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 2803607980687319695364310644902412026049231952072584934847875768912414430958809322958385480182815818786863986087588093402608142377756680723144854712564743060800788480694455289578395655546023425813196145086793381075498031165625454676725476947397107533962333907092001351728115175712936665357008626991197896437694035018161502441131093508708901781913370194150983216765250569695940449443622669592936160397157187509351316650703653207337980158414914155892442806410059896010865261879299279550379528928717838793260153261334603202510528776330562059634701098091814031950321669871591935569580918935870782171211533935373146257352012129925395730912682182933500290833191069488021236211976223529910693152850615936575042976719038050789163595890559437873840787894759390762344338429648083618529136107683392437396152838223645342425736554823590270320230136656241776322410084052311759787444124498076444211972742205021654103206395777833685481508254752875968247443267956656105283559178938611023551229129597611072344148676074484034943854419566959391269715422350420122856894224859604527191452600604035997886908846096169380410373501602113042621457934025381679379239132168782753501225126550230365570229537143213810493047991999888484415885875305504790799877969058749059007286632569434184389576814113752662641942026566941202303664387685625443150977978420624022259091091569071497983309040042180114341159689130650732582352401626896262524320972904659252066088662935310722202154682271632776442648302288830584896945444332311324202070470684817465192247016381580868267186180162093821858467578212252777096315052278019642948052751430693143569026386578499268040345860300284731928456417305869213670108809575377451697962759287072754907376031177137892247686678754700882574790822377852170889002521744966430204656609939234273669868595608880699551751498163635437018919786915043276342515723258861929832018329664385773693191513576286374119119074403970871333566325864685813897052907871813127758280807731508486196339082150209162398913434819975903401521109831351295168127380997664235471668959772698347900354860954558682543844399984899990623137216315243339426898725251043417053385717666851107654552401601233604090913098675932370815410383229844855425153610673985080500673997015002855592722112828535459495259807367431374358922437454327734435109073524750774363790117542833840876772476083822729328197264592878158020319906636838641878550907986763551944809274731661063148127923337491992377063824812347582923931496190855205602396809157027617558889745376544776659872258156142956321130455125355010072944426300308959763669051433679957355872927528019477787159758467602971311472545872580666180081980902234764765636704595479289670580704529900422976344096882397712523762467034430762754996124788864325771531269677452294145878724720292958238267369735390626753633875599529864934063710164596579701457896641433671322865650735532863604144715138356835844296554454029660490352749590048843721598447239714139838975033061597164)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [766340221518327633903637062019867236181096890782628532,93547390213171121333302262739067200293777507269301,374785746981441208491031222,372361697308262978403547831,6277748330392049942468229991200654124506275236812948945593,1393946128717562144168756879755056297196218,51426750322304440094264328961170633428660646724292346072840891,6277679482703178722444376093892899588459461437734943898301,6277850110828065952943154744473184534840431670143277775550,51427240738838276353744557929848238697427628094280482034203327,20446966774069246765866915960076992,3451190793341484836882132032306461319557514184690838683769316385274561,696982702843971594964000974377687752784579,76737569292849488835851134285384407166396874667507222316497605,62275126894518576355973475454313943663898202955365717780413128,34093708813911246158539,6277715402759893241059181020487929664541431131014212008653,93544713895070235765641571490359673276877814282958,93544713895070235765641571490359673281277471406799,766318296228415371392135753649025262892557933656914641,93544713895070235765641571490360285858787724016338,766318296228415371392135753649024967636566361099451091,766318296228415371392135753649031460998566702213806805,421287938640317973252213382849907962580555817791821053159377353434,2794063134611553568991397111472207938424236908082439740640381443874735008024509147,76737569292849488835851134285384417075960637402938861623360221,76737569292849488835851134285384417075961965568516568368200414,927971704222538714944921068166404123048320142085503711,62275126894518576355973475454313943742478381230316614136412897,51426750322304440094264328961170544223224045228755892092680930,628634167647023012543292492065869144686280425480107425338496563941,421287938640317973252213382849909829047562628752465723319255481062,421287938640317973252213382850574605304731912507953992679971142375,3855693661341181808610635370826657093643556063302360318898083786701545,18335834982583794327210036293062704991205293639402876632353546422428273564567669881578,6277679482703178722444376093892899584916641736068965382891,3451190793341484836882132032311907166656244985021387711538933644704492,421287938640317973252213382850574605067041383730389917105589631725,51426750322304440094264328961170633399642589464245569636973294,15542781570877197579178372429810139454318231672621413446671210239262387350020881005295,51426750322304440094264328961170633428659170318238104652528368,76536702037317115051408389023841761844708376121611118764800753,76737569292849488835851134285384417075961965442431171964615410,421287938640317973252213382850574605066997857973503065581136165619,76737569292849488835851134285384417075962408344417532925885173,4071373234678386926967971491522814140330727433316539415904909280197366,51426750322304440094264328961170356090192424054787809183841015,460792702800259996243485635445019311751252603744353680558654274296,510157839519896177508134710921739827138391361962302952768725957369,258751222339985094648044084690703931170213642470557091622241246808111927999245,421299991509360417177417087049553777231606752658762209368619367183,231612119817648401825820653890547253002748555542780785308597005884994427992851,10593375496761252204344286787416586107158560331686218611480,3855693661341181808610635370826657091047338309392746523339641099696924,76536702037317115051408389023841771750647132970194683821472542,4974531448027933360089316496937972433891278600141737654508787461733156,5729409954708151274339992919374521427003276110402760500900320544078633,67236926099763944901485912468204850717068896058155,692808845382550048187336290185605814380605914575172899309995473709,421298987246642541270057538527770765150451701208744473691923331888,421299790715664670765195309505492892057863381080340410182497909554,6277679482703178722444376094150393534925307720531883506484,766318296228415371392135753649035446341983150001273654,37192671561572675009339,231605493588405811476385182586463383649561946032760899442146294514986338794314,6277859074216849418139652115521703242115528943564762823501,1897365577055001773701414783163783568572745860141404497721524271282058684588145500,6277859085909130158401018405937351167964709019337023208301,51427535058808644716635477683301612369703169031908379420179314,3451190793341484836882132032306460654943635127222085584925482258578311,421287938640317973252213382849908287336839908403425104731596831624,5149859971266052232707936583037094094654682046456058416492162816850826,6277787250181544126891313437021192003023069827288962349970,24989077542822274558659705945897875,421294165672377010252983770446547166621147083034794601291600804791,51428221628774438859738739288422172184426464335157336410078175,421294165672374015270664234445840934503404547433155306460141763553,51428221628774438859738739288422172184426464335251894410066938,42076496920828819322900319841899996293357219855885843687218645316752817151]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 552752883902997721605920041381228778576652131302502924786383777552534535848027051112373226586019464222072704343039348235931438374206587363939881686274148837874397182822511705900048070984664401346700497792147815949016826630842355750371387930103145228102749814145131303004821761725337159729670838043053698303462485361182191997180598528518468772858348134591778807828328726778761326151155879227792125987570080465990137802952920029551373854090953217344380443203020282440088082006437813508906197427723882846023859199905611671643640832304795306338879042735571130897212142420077953189159681476465277989515759117581100507531471535230688755948959624887313901064806581455574730648352311620094833913729291012043530537321393859638343270334869550818217099035965741895491894561335895848009187788537155477205678160721778324661724812205449680260706119318992424130659945135019389830407018956588171764956769276426849982497515946976667276347727313457948503036713491708997098729542812365640935007486470438023089709082322463290266771713769003817820622925165702696236624528306637515896315783082350056989682579427259126517537507167871617098646278688930671922320716484082431512413271463423777650615029168523773005959439319223147625550514698168211790175563760392841753486526649637873406566498078803381530369996855965210497962445025692534585839347004754271150299420404791882720315399141487303806698494068058411355550859831413072908338028333901584562829109740230305377182096884460629980796830137545507972244345761812604347945610962432207874745014325004364732518410341868144993509189195830781250022257301277812940490153560961687665864215882404804776888318369970854991985000435712535068194486848596586478328547380295825248442194747020460806314958229477282294664559636607618421837052085403590165614040543639433570867370324057347864929388427843883808216666424406679724043822266601859438850731988930664561814756704299589765095778381337727403572302998447535331516753469484853212602839404901137746992462077323064203758097013134096892662266775520171772445563667899480929023033731935970684358704209229427626614819785905328580359188644156126589379920504034490437550778534740977052497849434107298982943137623273693825414073121452020096849781482407724819226080624553968340762862382257133571351654325020463368887503616765419223717026786809522040933180904750735065072500338113306211119447990002446802530937078260655094938588923102637758483466236729414062044152220058368387016791677016675552787679265331886586875731713674138601331408166104819835256357710333977947280001146890263869584191641219316356829036430103135872289577773371310369642944655069385757374644253187256408456901709403524327435705339732110811170560840908743655247338008163310473914986181277754198537588953721768659397889216936548501975497501865163351234916262647856322903923686512115175407026282596687487040787921859649763301613763745569918974516861453443043258936346347915229637586799399635810365212511962776817826527647444740993384677904489993195298934385336494345989083677365839600904735341730956608632065574713762341835480748993760419269893373432897540068482272832578342090283538652299656346342254039619453246801793951953519961296934212272239046405694757)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [11419032457894315889360543394819406005469101481,93546096573942975121044131551267483039106397027804,38482852303309068774147395860427774938055625094653736764507052474729561306118991517497265765254005298635213979135]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 460947348043201029325094970786045483922589994229326026708716201429456710428197298553467793023772826199695431252682338484634270229723622658652035989638181218554467847390532129144802755099563504933753511317567499348557487809240168401740265562411464674126608722819269533432351830093599797756581269143857092775089839461388673282926701578652822113243871946165760850248735243875011221500328011313067356087782078406196362817958298469638655572847808841874197180071684810799800501319811803374502518646868362833268284064459264653246154801642142646266758207714288669352708082937991454453008139207406981212009961325714323700532318200085804791267456284097983990398071214103460618857800746623561184084712320328261599297293385763369727466238675556267079039766303187198677897801480633109824585220345441998121510044629149594592635540481942956331327270381978304610663119254814766014320987840392017356130798349839526885269311206075722297270328979095685956235600314039337180775722693686640857022683535779206032362426847134006316508570992991455304170800246484390286450269842537880077857322981885345987962854041708216909632431288642996979484123800894601175074368452348051376051735049610229360569338973376467498768692272102930553794847673938702469240607933085987851681533548220543841335971681619653686537161486655907987940329932988305163794008585565478911091408573364229200534504973975467613036771877653857610383756003612546301710844329780931608258958669955186055063198113861005591179245407264195215553873460974244151837877979062992325944919883089129169137086693757016610766043788911861063604116267620811761651946555874769806579848656473709629489622414516754631764225997780697477093580397228737518311298062334921743332213069802438685785709995479910787644832369638870398458959793244682688337664735603256141686142508129426618172191972650462745894527554642821536056543594688330490109282174101251809625161496265075839646581824889194091504822364629070742259314022356023320362619013715735974835489446096211644868942145147651028096818688381213601401938977045054059777607287156713031971631109081179604692380627764422763038813789326736044116435718677351255298868699396645624744423391947212060577735238239163249372523680971451680675740671234324441760773109475022090741669063447274242003818105351960244707993422371140848935221825008780106903901733251996638560767333971792751878192915739065854735236339507078912653554472941297414268629929067107491132907252796636797536800930652832743363695849787880376546345601500251141293806350419337083011904723374707441723732224910995829323667416809963877942670539250082857136819232634574006670977709874608482394832674833990069178339221895335035238951198317120483283216396239548953154016786172366352801679403392259479718468977618825305258592545535617086282050102405786401)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1393924860582802232587956957375399665778453]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 278 s23 15872 (Replay.Compact.unpack 278 15872 383772094687254153460003919410834131808721835437401735691691260655130743823340426205929329931159573081984416915882529448617532073287468494441335770267577059587106096594921281860475808878487431066952844564488395906837568937808602554082992931069067551713022413466318906254778792283732241067477046070599749020935561505715913965738294865715069545608593515266217520249715978537464600259106489195164186962654744114472224668495863287945182879137935082077622962492442328880777282660264969524900056551619289177082017419838617904652321962737607776860504814563047657990320812631505081767863964123051861315075726485834841243826665064561286084538620289833409463887047142991441599376983051492253701847504459840979033970668151460368451410118766330171804158636641324062139502058732187768505892596776332652329090025870265569827011582993637356627330679738778632595061703095580722506021118931153796149676117067591700235848394846724065951624614246399586537541806746487761688139100977198840774809645025552486737419611034190406385409197732672144779985591330681443665018097250048984557690112898960043862268326219522352172208540934313404418412309738021767021161605093670566632623100185625793200875987407177563190171585649622695637061718814899453975778754201824271979180043486400184472085936461215803583090518973297884851087447378544925160717925982301688032913661356640897208456225861831380279262713477598989087060933474966990222989731521905618973091087774804240068815069886428838082211023914011843971183464679248)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195436329011134867958617362021835189452179641724987485582262272 := by
  have h := step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))) 16149
  rw [show get s24 16149 = 115792089237316195436329011134867958617362021835189452179641724987485582262272 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H4 := by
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
  have bit8 : assign z 63 = true := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 93 = true := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195436329011134867958617362021835189452179641724987485582262272 : Nat).testBit i → i=45 ∨ i=53 ∨ i=127 ∨ i=157 ∨ i=169 ∨ i=180 ∨ i=182 ∨ i=187 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195436329011134867958617362021835189452179641724987485582262272 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195436329011134867958617362021835189452179641724987485582262272 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195436329011134867958617362021835189452179641724987485582262272 : Nat).testBit i.val → i.val=45 ∨ i.val=53 ∨ i.val=127 ∨ i.val=157 ∨ i.val=169 ∨ i.val=180 ∨ i.val=182 ∨ i.val=187 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
