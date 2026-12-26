import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (leaf 1275158531))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 9866109059))))) (.fork (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))) (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 20342374440963) (.fork (leaf 90718904295555) (leaf 108311090339971)))))) (.fork (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (.fork (leaf 1105927) (leaf 39033266823171))))) (.fork (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 109410601984131))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 22541129293829)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 40134926016521) (leaf 84122371432581)) (.fork (leaf 92919001325701) (leaf 92919001391241))) (.fork (.fork (leaf 110511187435657) (leaf 110512261243017)) (.fork (leaf 7379454313395251101828) (.fork (leaf 7379454317793297612932) (leaf 1138699))))) (.fork (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (.fork (leaf 86321394720901) (leaf 95117487743109)))))) (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (leaf 95118293049477))) (.fork (.fork (leaf 112711552966797) (leaf 1171471)) (.fork (leaf 81605370723237347941498886) (.fork (leaf 96217938927759) (leaf 7600770206283894702214))))) (.fork (.fork (.fork (leaf 79724190736521) (leaf 114910844559497)) (.fork (leaf 6493974569610265067656) (leaf 7674638256168252850316))) (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (.fork (leaf 12645793161219) (leaf 14844816416771)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 45631141994499) (leaf 14844950634499)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (.fork (leaf 29138736029715) (leaf 46732801122323))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 46732801155093) (leaf 46732801122309))) (.fork (.fork (leaf 83418980732527781374738436) (leaf 86321931657363)) (.fork (leaf 117108257235091) (.fork (leaf 117108525670547) (leaf 86321931657349)))))) (.fork (.fork (.fork (.fork (leaf 117108525703317) (leaf 117108257235077)) (.fork (leaf 117108525670533) (leaf 7822230218758660702340))) (.fork (.fork (leaf 1237015) (leaf 30238247673875)) (.fork (leaf 30238650343447) (.fork (leaf 30238650327059) (leaf 47832447049751))))) (.fork (.fork (.fork (leaf 84023517438318590189256710) (leaf 84023517546404981246148614)) (.fork (leaf 87421443301523) (leaf 118207768879251))) (.fork (.fork (leaf 118208171548823) (leaf 118208171532435)) (.fork (leaf 7896026202252887867526) (.fork (leaf 7896026205551422750854) (leaf 1253401)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 18143619768341) (leaf 48929945346069)) (.fork (leaf 31338296188951) (leaf 48930482233367))) (.fork (.fork (leaf 48932092846103) (leaf 48930482233365)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107194376) (leaf 119307280507017))))) (.fork (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (.fork (leaf 32437673631771) (leaf 32437673615379)))))) (.fork (.fork (.fork (.fork (leaf 50031738740763) (leaf 85232590831888008332066826)) (.fork (leaf 85232590957988797898440714) (leaf 87421711769747))) (.fork (.fork (leaf 102815008792731) (leaf 120407194837147)) (.fork (leaf 102814874558611) (.fork (leaf 120407060603027) (leaf 120409073885339))))) (.fork (.fork (.fork (leaf 102815008776339) (leaf 120407194820755)) (.fork (leaf 120409073901723) (leaf 8043618172539877081226))) (.fork (.fork (leaf 1286173) (leaf 18143888236565)) (.fork (leaf 88521223397517) (.fork (leaf 103914654638235) (leaf 121506840682651)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121506572230797) (leaf 103914654638229)) (.fork (leaf 103914654638221) (leaf 121506840682637))) (.fork (.fork (leaf 121508719763613) (leaf 103914386137229)) (.fork (leaf 121506572181645) (.fork (leaf 121508719730837) (leaf 121508719730829))))) (.fork (.fork (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428)) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724))) (.fork (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 34636831121435)))))) (.fork (.fork (.fork (.fork (leaf 52229017165851) (leaf 52229017165847)) (.fork (leaf 52228882915351) (leaf 86440483642843358226989070))) (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 86441664369572064459407374) (leaf 105014166282395))))) (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 122606218043535) (leaf 122608365592727))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104918) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 35736342749213)) (.fork (leaf 35736342749209) (leaf 53328528793625))) (.fork (.fork (leaf 35736342749201) (leaf 53330676293663)) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 53330676293661))))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 87046200935750735069642768))) (.fork (.fork (leaf 88521357631641) (leaf 88521357631633)) (.fork (leaf 123705863954589) (.fork (leaf 88521357598865) (leaf 123705863954585)))))) (.fork (.fork (.fork (.fork (leaf 123705863954577) (leaf 88521223381137)) (.fork (leaf 123705863938201) (leaf 123705863938193))) (.fork (.fork (leaf 8265006124671624741008) (leaf 1335331)) (.fork (leaf 21442960056323) (.fork (leaf 23641983311875) (leaf 23642117529603))))) (.fork (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 98417364983939) (leaf 124805644050563))) (.fork (.fork (leaf 94019452690563) (leaf 98417499201667)) (.fork (leaf 98417767637123) (.fork (leaf 8338730055520019054755) (leaf 1351717)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 29139809902627) (leaf 55528894275619)) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (.fork (leaf 55528894275589) (leaf 95119098552483)) (.fork (leaf 125905424130211) (.fork (leaf 125905692565667) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 125905424130181)) (.fork (leaf 125905692565637) (leaf 8412526037914533249156))) (.fork (.fork (leaf 1368103) (leaf 30239321546787)) (.fork (leaf 30239724216359) (.fork (leaf 56628540153895) (leaf 30239724199971)))))) (.fork (.fork (.fork (.fork (leaf 96218610196643) (leaf 127005338443943)) (.fork (leaf 127005338427555) (leaf 8486322021408760414342))) (.fork (.fork (leaf 1384489) (leaf 26940786663461)) (.fork (leaf 22542605918217) (.fork (leaf 57727112241189) (leaf 57727649128487))))) (.fork (.fork (.fork (leaf 57727649128485) (leaf 89464347826477860678582308)) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678565896))) (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560118005452542083208) (.fork (leaf 8560118009301034107016) (leaf 1400875)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 32438747488291) (leaf 58827831894059)) (.fork (leaf 90068884478223274941366282) (leaf 96218878664867))) (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 102815948431523) (.fork (leaf 129205167038635) (leaf 102816082649251))))) (.fork (.fork (.fork (leaf 129204361715875) (leaf 129205167055019)) (.fork (leaf 129205167022243) (leaf 8633913990596238000266))) (.fork (.fork (leaf 103915460059301) (leaf 95119232770189)) (.fork (leaf 103915460059277) (.fork (leaf 130303739125901) (leaf 130304007577741)))))) (.fork (.fork (.fork (.fork (leaf 103915460010125) (leaf 130304812884109)) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564))) (.fork (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (.fork (leaf 8707709976289488437388) (leaf 1433647))))) (.fork (.fork (.fork (leaf 26941189349415) (leaf 61026184060971)) (.fork (leaf 61026184060967) (.fork (leaf 61026049810471) (leaf 61026049810447)))) (.fork (.fork (leaf 97318524510375) (leaf 105015240155307)) (.fork (leaf 131404458762415) (.fork (leaf 131403384971407) (leaf 131404458746023)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726))) (.fork (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)) (.fork (leaf 1450033) (.fork (leaf 35737416622121) (leaf 35737416622097))))) (.fork (.fork (.fork (leaf 35737416572945) (leaf 97318524526761)) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 97318524493969) (leaf 132503030849681)) (.fork (leaf 132503030833321) (.fork (leaf 132503030833297) (leaf 1466419)))))) (.fork (.fork (.fork (.fork (leaf 63225610018867) (leaf 63225878454323)) (.fork (leaf 63225475784739) (leaf 63225475784723))) (.fork (.fork (leaf 63225878470707) (leaf 63225610002467)) (.fork (leaf 63225878437907) (.fork (leaf 133603213598883) (leaf 133603213598867))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 66524279136309) (.fork (leaf 35737953558569) (leaf 35737953558553))))) (.fork (.fork (.fork (leaf 66524816023607) (leaf 66524279136297)) (.fork (leaf 66524279136281) (leaf 35737953542185))) (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 31339638497305) (.fork (leaf 66524279119913) (leaf 66524279119897)))))) (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (leaf 66524279021593))) (.fork (.fork (leaf 136901614182553) (leaf 7084382990303170461848)) (.fork (leaf 9150449853405433594024) (.fork (leaf 9150449853405433594008) (leaf 1531963))))) (.fork (.fork (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218))) (.fork (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)) (.fork (leaf 103916399648939) (.fork (leaf 105015911276699) (leaf 105015911211163)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102816351084699) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))) (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (.fork (leaf 1548349) (leaf 35738222026805))))) (.fork (.fork (.fork (leaf 35738222026781) (leaf 68723839311931)) (.fork (leaf 33539064504349) (leaf 68723570860085))) (.fork (.fork (leaf 68723570860061) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 68723839311901) (leaf 103916399599773)))))) (.fork (.fork (.fork (.fork (leaf 139100906021037) (leaf 139100906021021)) (.fork (leaf 139100905906333) (leaf 9298023808194401697964))) (.fork (.fork (leaf 1564735) (leaf 35738356244535)) (.fork (leaf 35738356244527) (.fork (leaf 35738356244511) (leaf 69823350956091))))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 34638576148527) (leaf 34638576148511)) (.fork (leaf 69823216705591) (.fork (leaf 69823216705567) (leaf 69823216672815)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69823216672799) (leaf 105015911243935)) (.fork (leaf 140200551866543) (leaf 140200551866527))) (.fork (.fork (leaf 140200551768223) (leaf 9371810785588751548574)) (.fork (leaf 35738221944865) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712))))) (.fork (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))) (.fork (.fork (leaf 1613893) (leaf 97926681079912863791333380)) (.fork (leaf 125907840344261) (.fork (leaf 125908377215173) (leaf 125908377247941)))))) (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))) (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (.fork (leaf 5302198343) (leaf 5839118407))))) (.fork (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430101703) (leaf 15503843527))) (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 1646665)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 44535120453701) (leaf 57730333745223)) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661))) (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (.fork (leaf 114912455614601) (leaf 128106595147913))))) (.fork (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 5302231115) (leaf 7181279307))) (.fork (.fork (leaf 5167996939) (leaf 6107553867)) (.fork (leaf 7181295691) (.fork (leaf 7181393995) (leaf 6107521035)))))) (.fork (.fork (.fork (.fork (leaf 7181262859) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (leaf 14698520779))) (.fork (.fork (leaf 13758980235) (leaf 15772278987)) (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155))))) (.fork (.fork (.fork (leaf 70730204155725631133859978) (leaf 1679437)) (.fork (leaf 44535388921925) (leaf 51132727140427))) (.fork (.fork (leaf 59928820162635) (leaf 59928551710789)) (.fork (leaf 59929625469003) (.fork (leaf 114912724082885) (leaf 121509793849541)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693))) (.fork (.fork (leaf 8707854109071898083468) (leaf 1695823)) (.fork (leaf 44535523139655) (.fork (leaf 52232104534087) (leaf 61028197556295))))) (.fork (.fork (.fork (leaf 43435743043599) (leaf 114912858300615)) (.fork (leaf 122609439695047) (leaf 131405532717255))) (.fork (.fork (leaf 113813078204559) (leaf 1712209)) (.fork (leaf 53331750395977) (.fork (leaf 132505178579145) (leaf 123709085556881)))))) (.fork (.fork (.fork (.fork (leaf 132505178579089) (leaf 123709085524113)) (.fork (leaf 132506252353681) (leaf 8855446076609906966728))) (.fork (.fork (leaf 1728595) (leaf 133605092925651)) (.fork (leaf 133605361361107) (.fork (leaf 133604958691475) (leaf 133605361377491))))) (.fork (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 1744981) (leaf 51133264076883))) (.fork (.fork (leaf 51132995624981) (leaf 51133264076869)) (.fork (leaf 51133264076821) (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))) (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (.fork (leaf 1761367) (leaf 52232775721031))))) (.fork (.fork (.fork (leaf 48934106488855) (leaf 52232641372183)) (.fork (leaf 122610110881991) (leaf 118211661586583))) (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (.fork (leaf 66526426882133) (leaf 66526963769431)))))) (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 53332287332425)) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526963769417) (.fork (leaf 66526963769369) (leaf 103971162662587912732344344))))) (.fork (.fork (.fork (leaf 103972048106303450790821912) (leaf 123709622509781)) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 123709622395033))) (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 9150593986187843141784) (.fork (leaf 1794139) (leaf 52233044189259))))) (.fork (.fork (.fork (leaf 51133398212635) (leaf 52232909840411)) (.fork (leaf 122610379350219) (leaf 121510733439179))) (.fork (.fork (leaf 121510733373595) (leaf 122610245001371)) (.fork (leaf 120410684874907) (.fork (leaf 138003407790235) (leaf 9224371956933029675162)))))) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 53332555817045)) (.fork (leaf 68725987057755) (leaf 68725718605909))) (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))))) (.fork (.fork (.fork (leaf 68725718556749) (leaf 105180088500219139439820828)) (.fork (leaf 123709890978005) (.fork (leaf 139103322218715) (leaf 123709890977949)))) (.fork (.fork (leaf 121510733455517) (leaf 139103053766813)) (.fork (leaf 123709890928797) (.fork (leaf 123709890863261) (leaf 139103322218653)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 139103053652125) (leaf 9298167940976811344076))) (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701855))))) (.fork (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (leaf 123710025195679))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 122610245099679) (.fork (leaf 140202699612319) (leaf 140202699579551)))))) (.fork (.fork (.fork (.fork (leaf 9371954918371161194702) (leaf 9371954918371161129118)) (.fork (leaf 9371954918370892693662) (leaf 1843297))) (.fork (.fork (leaf 53332690051161) (leaf 53332690051105)) (.fork (leaf 53332690018337) (.fork (leaf 53332555800609) (leaf 106390194929471084095537184))))) (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (leaf 141302345490649))) (.fork (.fork (leaf 141302345490641) (leaf 141302345490593)) (.fork (leaf 141302345474257) (.fork (leaf 141302345474209) (leaf 141302345375905)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8302034753247350751392) (leaf 1859683)) (.fork (leaf 63229100073059) (leaf 63228697403427))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (.fork (leaf 133606435250403) (leaf 133606435217571))))) (.fork (.fork (.fork (leaf 1876069) (leaf 57731139264549)) (.fork (leaf 59930430971941) (leaf 59930162274341))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076771388835266596) (.fork (leaf 128108474425541) (leaf 9003074085041039229124)))))) (.fork (.fork (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))) (.fork (.fork (leaf 9003074085041038983332) (leaf 61029942616135)) (.fork (leaf 57731273252903) (.fork (leaf 56631493189671) (leaf 65428391780423))))) (.fork (.fork (.fork (leaf 61029808136231) (leaf 131407277777095)) (.fork (leaf 128108608413863) (leaf 131407143526599))) (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (.fork (leaf 1908841) (leaf 66527500755045)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 57731273498665) (leaf 66527500754985)) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 132506789404901) (.fork (leaf 136904835916005) (leaf 128108608659625))))) (.fork (.fork (.fork (leaf 136905372803303) (leaf 136904835915945)) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241)))))) (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 1925227)) (.fork (leaf 61030211084363) (leaf 59930565173323))) (.fork (.fork (leaf 59930564976683) (leaf 61030076604459)) (.fork (leaf 131407546245323) (.fork (leaf 130307900137643) (leaf 9224444023324234498218))))) (.fork (.fork (.fork (leaf 1941613) (leaf 68726792478821)) (.fork (leaf 68726792429645) (leaf 110016382146554406048989228))) (.fork (.fork (leaf 110016824881924623630434348) (leaf 132507057873125)) (.fork (leaf 139104396091627) (.fork (leaf 132507057873069) (leaf 139104127639781)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130307900350637) (leaf 139104127639725)) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590605))))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 9298240007368016167116))) (.fork (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)) (.fork (leaf 1957999) (.fork (leaf 69826438324271) (leaf 69826438291503)))))) (.fork (.fork (.fork (.fork (leaf 110620845065368920025317422) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 140203907735783))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 140203773485287) (.fork (leaf 131407411994799) (leaf 140203773485231))))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 141303419363561) (leaf 141303419363505))) (.fork (.fork (leaf 141303419347177) (leaf 141303419347153)) (.fork (leaf 141303419314353) (.fork (leaf 8892402629997261095088) (leaf 114)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679219))) (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896947) (.fork (leaf 8255332435) (leaf 8255332403))))) (.fork (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16577880291)))))) (.fork (.fork (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))))) (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701))) (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (.fork (leaf 68727329415221) (leaf 64329148571701)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 134706483732693) (.fork (leaf 2023543) (leaf 69827109511283))))) (.fork (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 66528440377399) (leaf 69826975260775))) (.fork (.fork (leaf 69826975260759) (leaf 69826975260727)) (.fork (leaf 65428660215863) (.fork (leaf 140204444672243) (leaf 136905775538407)))))) (.fork (.fork (.fork (.fork (leaf 136905775538391) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 2039929))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 141303956185273))))) (.fork (.fork (.fork (leaf 9187586568371679461560) (leaf 2056315)) (.fork (leaf 69827377979507) (leaf 68727732068459))) (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 69827243696235) (.fork (leaf 69827243696219) (leaf 69827243696187)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (.fork (leaf 140204578857179) (leaf 140204578857147))))) (.fork (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 2072701) (leaf 68727732019293))) (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460)))))) (.fork (.fork (.fork (.fork (leaf 141304224719069) (leaf 141304224653533)) (.fork (leaf 141304224522429) (leaf 9335178535360133824700))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)) (.fork (leaf 9408965512754617893054) (leaf 2105473))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841377)) (.fork (leaf 70927023841345) (.fork (leaf 70927023808609) (leaf 70927023808577)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926889590881)) (.fork (leaf 70926889590849) (leaf 70926889394241))) (.fork (.fork (leaf 70926620958785) (leaf 141304359002361)) (.fork (leaf 141304359002353) (.fork (leaf 141304359002337) (leaf 141304358969585))))) (.fork (.fork (.fork (leaf 141304358969569) (leaf 141304358904033)) (.fork (leaf 141304224751857) (leaf 141304224751841))) (.fork (.fork (leaf 141304224686305) (leaf 141303956250849)) (.fork (leaf 9482770506747171700928) (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944)))))) (.fork (.fork (.fork (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400)) (.fork (leaf 3162371) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (.fork (leaf 3260675) (leaf 3285391))))) (.fork (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3514795)))) (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3162383) (.fork (leaf 3178773) (leaf 3277077)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211543) (leaf 3277079)) (.fork (leaf 3326231) (leaf 3490073))) (.fork (.fork (leaf 3522841) (leaf 3162395)) (.fork (leaf 3244315) (.fork (leaf 3277083) (leaf 3293467))))) (.fork (.fork (.fork (leaf 3326235) (leaf 3359007)) (.fork (leaf 3440927) (leaf 3490079))) (.fork (.fork (leaf 3522847) (leaf 3178785)) (.fork (leaf 3375401) (.fork (leaf 3408169) (leaf 3424553)))))) (.fork (.fork (.fork (.fork (leaf 3195179) (leaf 3244331)) (.fork (leaf 3260715) (leaf 3309867))) (.fork (.fork (leaf 3326251) (leaf 3375413)) (.fork (leaf 3391797) (.fork (leaf 3424565) (leaf 3473717))))) (.fork (.fork (.fork (leaf 3506485) (leaf 3522869)) (.fork (leaf 3359031) (leaf 3408183))) (.fork (.fork (leaf 3424567) (leaf 3506487)) (.fork (leaf 3522871) (.fork (leaf 3359035) (leaf 3391803)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3440955) (leaf 3522875)) (.fork (leaf 3350935) (leaf 3375425))) (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3506497) (.fork (leaf 3522881) (leaf 3547567))))) (.fork (.fork (.fork (leaf 3227973) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975))) (.fork (.fork (leaf 3260743) (leaf 3293511)) (.fork (leaf 3342663) (.fork (leaf 3424585) (leaf 3162443)))))) (.fork (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3293515) (leaf 3342667))) (.fork (.fork (leaf 3391829) (leaf 3490133)) (.fork (leaf 3178841) (.fork (leaf 3227993) (leaf 3277145))))) (.fork (.fork (.fork (leaf 3178845) (leaf 3293533)) (.fork (leaf 3211615) (leaf 3244383))) (.fork (.fork (leaf 3293535) (leaf 3318163)) (.fork (leaf 3342687) (.fork (leaf 3375457) (leaf 3440993)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3391845) (leaf 3457381))) (.fork (.fork (leaf 3178861) (leaf 3244397)) (.fork (leaf 3309933) (.fork (leaf 3342701) (leaf 3211631))))) (.fork (.fork (.fork (leaf 3244399) (leaf 3285391)) (.fork (leaf 3309935) (leaf 3482023))) (.fork (.fork (leaf 3359091) (leaf 3391859)) (.fork (leaf 3424627) (.fork (leaf 3539315) (leaf 3252619)))))) (.fork (.fork (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251))) (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3375485))))) (.fork (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3506557))) (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 3441023)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 90119) (leaf 1105931)) (.fork (leaf 1138823) (.fork (leaf 9663807495) (leaf 9664782352))))) (.fork (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10603446279) (leaf 10604306462))) (.fork (.fork (leaf 11543085063) (leaf 11543830572)) (.fork (leaf 12080021511) (.fork (leaf 12080701492) (leaf 12214255623)))))) (.fork (.fork (.fork (.fork (leaf 12214919222) (leaf 12482723847)) (.fork (leaf 12483354682) (leaf 1695751))) (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 15033171975) (.fork (leaf 15033491552) (leaf 15301640199))))) (.fork (.fork (.fork (leaf 15301927012) (leaf 16107044871)) (.fork (leaf 16107233392) (.fork (leaf 16643981319) (leaf 16644104312)))) (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (.fork (leaf 17046757502) (leaf 9663807499)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 10603446283))) (.fork (.fork (leaf 10604339230) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 12482723851) (leaf 12483387450))) (.fork (.fork (leaf 647179) (leaf 1695755)) (.fork (leaf 1138767) (.fork (leaf 1695883) (leaf 14227767307)))))) (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (leaf 15301959780))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16912449547))))) (.fork (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (leaf 86871082516496))) (.fork (.fork (leaf 94567664025616) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 102264245534736) (leaf 9664323600)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13892714512) (leaf 123154966773776)) (.fork (leaf 125353990062096) (leaf 131951059927056))) (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 139647641436176) (.fork (leaf 86871619387416) (leaf 94568200896536))))) (.fork (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 102264782405656) (leaf 10201194520))) (.fork (.fork (leaf 13892780056) (leaf 116558433779736)) (.fork (leaf 123155503644696) (.fork (leaf 131951596797976) (leaf 136349643374616)))))) (.fork (.fork (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 94568603549726) (leaf 98966650126366))) (.fork (.fork (leaf 100066161770526) (leaf 102265185058846)) (.fork (leaf 10603847710) (.fork (leaf 13892829214) (leaf 116558836432926))))) (.fork (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 131951999451166) (leaf 136350046027806))) (.fork (.fork (leaf 138549069316126) (leaf 139648580960286)) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 102266124582956)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11543371820) (leaf 13892943916)) (.fork (leaf 116559775957036) (leaf 123156845821996))) (.fork (.fork (leaf 125355869110316) (leaf 131952938975276)) (.fork (leaf 136350985551916) (.fork (leaf 138550008840236) (leaf 139649520484396))))) (.fork (.fork (.fork (leaf 100067638165556) (leaf 102266661453876)) (.fork (leaf 12080242740) (leaf 13893009460))) (.fork (.fork (leaf 116560312827956) (leaf 123157382692916)) (.fork (leaf 125356405981236) (.fork (leaf 131953475846196) (leaf 136351522422836)))))) (.fork (.fork (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 102266795671606) (leaf 12214460470))) (.fork (.fork (leaf 13893025846) (leaf 116560447045686)) (.fork (leaf 123157516910646) (.fork (leaf 125356540198966) (leaf 131953610063926))))) (.fork (.fork (.fork (leaf 136351656640566) (leaf 138550679928886)) (.fork (leaf 139650191573046) (leaf 12482895930))) (.fork (.fork (leaf 13893058618) (leaf 116560715481146)) (.fork (leaf 123157785346106) (.fork (leaf 125356808634426) (leaf 131953878499386)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136351925076026) (leaf 138550948364346)) (.fork (leaf 139650460008506) (leaf 14227767375))) (.fork (.fork (leaf 14228774996) (leaf 15033172047)) (.fork (leaf 15034081376) (.fork (leaf 15301640271) (leaf 16107044943))))) (.fork (.fork (.fork (leaf 16107823216) (leaf 16643981391)) (.fork (leaf 16644694136) (leaf 16912449615))) (.fork (.fork (leaf 16913129596) (leaf 17046683727)) (.fork (leaf 17047347326) (.fork (leaf 123159530176596) (leaf 125358553464916)))))) (.fork (.fork (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 139652204838996))) (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376))))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 4] (by decide)),(m.upC 0 0 [4, 8] (by decide))⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩,⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 3 0 [7, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [6, 5, 3] (by decide)),(m.upC 7 1 [3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 8 0 [9, 0, 40] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩⟩,⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 26] (by decide)),⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 11 0 [10, 9, 15] (by decide)),(m.upC 11 0 [10, 9, 43] (by decide))⟩,⟨(m.upC 11 0 [10, 15, 27] (by decide)),(m.upC 11 0 [10, 15, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 0 [10, 27, 43] (by decide)),(m.upC 11 0 [9, 15, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 28] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 8, 28] (by decide)),⟨(m.upC 12 1 [13, 8, 44] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.sepC 13 (by decide)),(m.upC 13 0 [12, 15, 9] (by decide))⟩,⟨(m.upC 13 1 [12, 15, 5] (by decide)),⟨(m.upC 13 1 [12, 15, 29] (by decide)),(m.upC 13 1 [12, 15, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 13 1 [12, 5, 45] (by decide)),(m.upC 13 1 [15, 9, 29] (by decide))⟩,⟨(m.upC 13 1 [15, 5, 29] (by decide)),(m.upC 13 1 [15, 5, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [15, 29, 45] (by decide)),(m.upC 13 1 [9, 5, 29] (by decide))⟩,⟨(m.upC 13 1 [9, 5, 45] (by decide)),⟨(m.upC 13 1 [9, 29, 45] (by decide)),(m.upC 13 1 [5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [15, 12, 10] (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [15, 10, 46] (by decide))⟩,⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),⟨(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [12, 10, 30] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 31] (by decide)),⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 47] (by decide)),⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩⟩,⟨⟨(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [17, 18, 0] (by decide)),⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 24, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 24, 0] (by decide)),⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 49] (by decide)),⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩,⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 0 [19, 22, 26] (by decide)),⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.sepC 19 (by decide)),(m.upC 19 0 [18, 17, 23] (by decide))⟩,⟨(m.upC 19 0 [18, 17, 3] (by decide)),⟨(m.upC 19 0 [18, 17, 51] (by decide)),(m.upC 19 0 [18, 23, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 0 [17, 23, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩,⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 29, 5] (by decide)),⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 5, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.upC 21 1 [29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 0 [23, 20, 18] (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩,⟨(m.upC 22 0 [23, 18, 54] (by decide)),⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.upC 22 0 [20, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 30] (by decide))⟩,⟨(m.upC 22 1 [23, 30, 54] (by decide)),⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.upC 22 1 [18, 30, 54] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [19, 31, 7] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 55] (by decide)),⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 31] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [26, 25, 19] (by decide)),(m.upC 27 0 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 0 [26, 25, 59] (by decide)),⟨(m.upC 27 0 [26, 31, 19] (by decide)),(m.upC 27 0 [26, 31, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [26, 31, 59] (by decide)),(m.upC 27 0 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [25, 31, 19] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 19, 11] (by decide)),⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)),(m.upC 27 0 [31, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))⟩,⟨(m.lowC 27 1 [26, 25, 31, 19, 59] (by decide)),⟨(m.lowC 27 1 [26, 25, 31, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.upC 28 1 [29, 24, 20] (by decide)),⟨(m.upC 28 1 [30, 24, 12] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 28 1 [24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 31, 13] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 13] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [31, 25, 13] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 61] (by decide)),⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 1 [28, 21, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [21, 13, 61] (by decide)),(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))⟩⟩,⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 26] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 22] (by decide)),⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 26, 14] (by decide)),(m.upC 30 0 [31, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 62] (by decide)),⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))⟩,⟨(m.upC 31 0 [29, 23, 15] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.sepC 33 (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 38] (by decide)),(m.upC 34 0 [38, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.upC 36 0 [37, 38] (by decide)),(m.upC 36 0 [37, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 0 [37, 4] (by decide)),(m.upC 36 0 [38, 44] (by decide))⟩,⟨(m.upC 36 0 [38, 52] (by decide)),⟨(m.upC 36 0 [44, 52] (by decide)),(m.upC 36 0 [44, 4] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 0 [52, 4] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩,⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩,⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 35, 47] (by decide)),⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩,⟨⟨(m.sepC 40 (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),(m.upC 41 0 [40, 43, 45] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [40, 45, 9] (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩,⟨(m.upC 41 0 [43, 45, 9] (by decide)),⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 37] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 13] (by decide)),⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 14] (by decide)),⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩,⟨(m.upC 47 0 [46, 43, 15] (by decide)),⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 43, 63] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 39, 63] (by decide)),(m.upC 47 1 [46, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [45, 39, 63] (by decide)),⟨(m.upC 47 1 [45, 63, 15] (by decide)),(m.upC 47 1 [39, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.sepC 48 (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 49 (by decide)),(m.upC 49 0 [48, 51, 17] (by decide))⟩,⟨(m.upC 49 0 [51, 53, 17] (by decide)),(m.upC 49 0 [53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),⟨(m.upC 49 1 [48, 51, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),⟨(m.upC 50 0 [48, 34, 18] (by decide)),(m.upC 50 0 [54, 58, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [50, 49, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 48, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 0 [52, 55, 61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 62] (by decide)),⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.upC 55 1 [54, 51, 63] (by decide)),(m.upC 55 1 [54, 63, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.upC 55 1 [53, 63, 39] (by decide))⟩,⟨(m.upC 55 1 [51, 63, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.upC 61 0 [60, 53, 45] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 61 1 [63, 57, 45] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩,⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 31] (by decide)),⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 55] (by decide)),⟨(m.upC 63 1 [62, 61, 47] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 59, 47] (by decide)),(m.upC 63 1 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.upC 63 1 [61, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [61, 55, 47] (by decide)),(m.upC 63 1 [59, 55, 47] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 6 0 (by decide)),⟨(m.bitC 9 0 (by decide)),(m.bitC 9 3 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 10 1 (by decide)),(m.bitC 10 3 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),(m.bitC 11 4 (by decide))⟩⟩,⟨⟨(m.bitC 11 5 (by decide)),(m.bitC 12 0 (by decide))⟩,⟨(m.bitC 12 2 (by decide)),⟨(m.bitC 12 3 (by decide)),(m.bitC 12 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 2 (by decide)),(m.bitC 14 4 (by decide))⟩⟩,⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 15 0 (by decide))⟩,⟨(m.bitC 19 0 (by decide)),⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 20 1 (by decide)),(m.bitC 20 2 (by decide))⟩,⟨(m.bitC 20 3 (by decide)),(m.bitC 20 4 (by decide))⟩⟩,⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 25 0 (by decide))⟩,⟨(m.bitC 25 1 (by decide)),⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩,⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩⟩,⟨⟨(m.bitC 26 2 (by decide)),(m.bitC 26 4 (by decide))⟩,⟨(m.bitC 26 5 (by decide)),⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 28 2 (by decide)),(m.bitC 28 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩,⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 4 (by decide)),⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 33 2 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩,⟨⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 35 2 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 43 0 (by decide)),⟨(m.bitC 43 2 (by decide)),(m.bitC 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 45 0 (by decide)),(m.bitC 45 4 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩,⟨⟨(m.bitC 46 4 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 46 5 (by decide)),⟨(m.bitC 47 0 (by decide)),(m.bitC 47 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 3 (by decide))⟩⟩,⟨⟨(m.bitC 53 0 (by decide)),(m.bitC 53 2 (by decide))⟩,⟨(m.bitC 53 4 (by decide)),⟨(m.bitC 53 5 (by decide)),(m.bitC 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 54 4 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.bitC 56 0 (by decide)),(m.bitC 56 1 (by decide))⟩,⟨(m.bitC 56 2 (by decide)),⟨(m.bitC 56 5 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 4 (by decide))⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 1 4 1 (by decide)),⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 0 25 0 (by decide)),⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩,⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩,⟨(m.pairC 4 1 21 0 (by decide)),⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 26 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩,⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 38 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩,⟨(m.pairC 4 1 38 0 (by decide)),⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩,⟨(m.pairC 7 0 26 0 (by decide)),⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩,⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 21 0 25 0 (by decide)),⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩,⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩,⟨(m.pairC 21 0 59 0 (by decide)),⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 26 0 (by decide)),(m.pairC 25 0 28 0 (by decide))⟩,⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩,⟨(m.pairC 25 0 49 0 (by decide)),⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩,⟨(m.pairC 26 0 28 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 38 1 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩,⟨(m.pairC 26 0 47 0 (by decide)),⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 59 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩,⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩,⟨(m.pairC 28 0 47 0 (by decide)),⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩,⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 1 47 0 (by decide)),⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [2952957952,5100638209,36243148802,37316890627,39464374276,39464439813,43759407110,39464570887,43759538184,43759800329,81369497767947,362875617185804,433244361363469,327692318838798,362876690927631,433245435105296,362878838411281,433247582588946,433251877556243,50583172648982,59379265671191,182524567982104,59379802542105,340888606314522,340889143185435,464035519238172,85771840229405,94567933251614,94568470122527,367281180872736,376077273894945,393669459939362,499222576205859,376077810765860,393669996810277,393671070552102,21208797223,23356477480,55572729898,57720410155,62015377452,62015639597,57718050862,62013018159,178140481753137,230921334984754,459649822396467,477242008440884,442056560644150,459649820430391,512426378563640,21208928313,28725121082,20669894715,24430219324,28725186621,28725579838,24427991103,28722958400,398961164933269543421546562,55572860995,58794086468,55033827397,63089119302,63089512519,63086891080,34536232497912903700554,178141555494987,204530908565580,239715280654413,239714206650446,239718501879887,459650896138320,486039175204945,450852653797458,521227842523219,486039173369940,521223545458773,21745864791,25503961177,29798928475,21206896733,56109797471,59867893857,64162861155,55570829413,208931102888038,195736424386663,208930563919976,490440443531369,472846644777066,543216462696555,208932176760940,204533591281773,208931637792878,490441517404271,486042933760112,486042931925105,490440978436210,481642737930355,552013629591668,244119770468469,230925091967094,226525971714167,261713567125624,244119231500409,525629111111802,512434432610427,525628574109820,543222907768957,525628572143742,244120844341375,239722260697216,239722258862209,244120305373314,525630184984707,521231599505540,31947657349,33021399174,31408623751,33021464712,31947067529,31945494666,33020285067,33019236492,26576785549,22281818254,3664450022650534889795930886287,66311590032,67385331857,65774129298,65773605011,65772556436,66311000213,66310475926,66309427351,67384742040,67384217753,67383169178,60941766811,60940718236,56645750941,302267762492004626020765854,274910391472287,266113224183968,266113223659681,266113222611106,274909317206179,274909316681892,274909315633317,257312834621606,257308539654311,556419732115624,547622564827305,547622564303018,556418657849515,556418657325228,538822176313517,279308438048942,266113761120431,266113760596144,266113759547569,279307900653746,279307900129459,279307899080884,261711418069173,560817778692278,547623101239480,560817240772794,279309511921851,274910928015548,274910927491261,274910926442686,279308974526655,279308974002368,279308972953793,270508584964290,270504289996995,560818852565188,556420268658885,556420268134598,556420267086023,560818315169992,560818314645705,560818313597130,552017925607627,552013630640332,30507002302834934255472677865918671,379611858025047785011482833,25962752060549764190518612958613715,25962752060549764298613802255945941,2317670402008590994683928187096,3723878398533908715133967536346,290175845748689986590642395,33945864616760112255198,35421892403824187412705,26861702229152078008547,374793864665728548109258983,295012731564574974149791977,2525699939344351588941450088683,25962752021863400147132925538177260,3169281252668854065077653868783,27451673835331179581682,3367337155829698736959615799539,25962752021863695240977312612389112,311907879299243541086212346,23909610725211147211003,2416152829,4026765567,6174249216,10469216513,36780085507,38390698245,40538181895,44833149193,4026896651,7248122125,11543089423,37853958417,38390829331,41612054805,45907022103,120960507810072,129756600832281,116561923903770,116561923379483,129757137703196,120959970414877,129756062912798,411265404080415,411265403556128,391706724319651455163306273,31289353326164871090466,33650536567599693697315,394124871286943072905269540,33945864629959086248229,472847183614246,481643276636455,468448598135080,481643813507369,472846644646186,481642737668395,235322603573548,222127925072173,508035851194670,516831944216879,503637265715504,516831405248818,2525699939344351588937154498867,2525699939344351588937154597172,25962752060549764262585005237047606,2357267556681259372349974155575,2337514919485463383937099796794,101210296636,696978715159895089184689961613275071385918,2476167837747515523381427867967,2525699946428766109927489311040,110874169665,86178107714,220047817025446136090661187,37635807919851809476933,2079954478262363281442927645000,2079965361398734984301899256137,111947714890,86177911116,3060342529211794655077980967245,110337102158,111947911503,110876397905,696975387951878086046353748768247048573267,139587144321126226558567657786004550357399794487637,3733767402735228284338795843926,461828554846805744978694488,473913975381508598435877209,494455678061052546466845019,2367220645020199975997378335068,295012731600610359648588126,2060145022143449308805405741407,2476177510334592010144664064352,113021456737,116243075426,3733781910583041524623104545124,301056917940763964056211814,2416744296976998214624686018920,696978715322273208257674721511243397075306,291385511383846930658562412,36750364204313750999406,295010370147117758516138352,278084965896596592349352306,30586784912573650032239340662952307,291386101679666085457367413,126291426936989628764777006963582243192,3060342529211794655077981491577,85080896343200216257398988732896514429,2198811229291259196762999067007,110339330432,102823137665,116242747780,102286266757,113023684998,110874038663,101210362248,308311653576219430940381578,30550979072081988686221,102284431758,3773395991840173693419877044623,696981374102783336584288512231770890441104,30551231273664879989139,113021522324,110337495445,696979375635865440794415236090395668844951,1862087914042038434918423728537,478750269027835068952154522,484784271504135513069195676,3723878398533872666537954611613,267197991683150166724317599,3819501137640591777,3070237586602510439716137669026,101211738532,3783299521305122794240196153767,2129479333536360204796164313514,470287788290532664729211308,105505984941,470277161668759962972721582,67797605706495997883648211980384342450,3070244840157428127491185906099,85080896402656397139494066357909393847,302266581756288517379789240,3723877189608053071708579172794,461828407236833154376339901,3763492480381354750471275680192,10304702164991478401066422056653249,111948763586,301056475002715806500065732,4120019211105230444883934450117,10304702166201142054406405964435913,3050424501049752422387882791370,111950074315,102284038604,25151356591633120091278263918105040,3783299521305122734857978089937,25151445801896717317554086385226196,5397352080218443683328783474561547331010957781,4169529558678970041954773570007,9817300338970708342938067867996634,112487010779,102820975068,3080149578991026791500423827933,284125610047548079492993503,295012731672674566863458784,3723878399419406515654096589281,10385831768338971542009828030419427,1881880445346907620353327534564,696982703330274003277621201394617241899493,2466266734841771506305476989415,297430878405763610013012458,3050428136091370625695795515883,1733320387077744297390018793964,696981374102783336584288512231770889916910,207959003208440487017452016,26043228021892487421968038046601719,696981371668389068341547113952125842887161,3763492480381408740881655828986,302266581756288516842918395,304684728327017044555895293,307104350853677382780359167]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 460773033213254698241609558120909313898571545990194342390717158168340942144246908275859397787842070832423866632914529096188222308996574142680093849952445909574489245378177577517248694734354337867560223912446977610084141853335925298017036433911570491615172937116757253584725888061329765992667397046884066958597682765966493975742341945944021395934171305871765385804621274810439319490900082341365065752809916601249189663584485244719813894421644594895906860457798924706948090075565941123870703901195469382593585594500054953461950137988363660801677120736739999487522309903365086559254668371036429022882175795936909486954644359856608589547451390537375461299947724268496517372165688203218977438747686627400377148818960967610116844371406769050666140724552350512199167703574519970430279455164101388078309180992460486395310245492029871519820052156829085962012409189809675342602043350314008356098688320406321112682671426334866314062583624251066333634667142025637243939977541220691673141477765916594535747482315815861198106450467485243758495842429140254774416458988548288257915450839646843077529400491695196218272211326207856381677106481865294633647181515020051891368001272950573333060933261885606089290314873811060845517725456370338796111978987982135357985291021216454687321086496064727468476387107952778477315907127593923961496546271636207035754923027957310047755953753382429122292513193069064155420020322379073142714144479872054285376516417504293608860453211633326663678573037719123162945833568261086011920772688588110316475672376769103952889316107483787813428893430878251684228763565777114323433363656017426535843350739993917493175213103926697179215352662129252108305809707316186419004193964872596751240677594763491427043072433240674380640412931964765504558171935185010482623685041620424481954311871240788718324773062361163833653471017642106277030836819465577651465269593563806381035732304803234518759802855539872573530754259974110798455464847471443347001350297430829745608819480936475266140898203116196796985737928457792793235434209800304561851609209683654630527812570580994347725697687339698045826126897194714312284560466128025514388498520291015386334506919061253008255494104984854820538863971190174440100267246371951635090470480890460564647394458502729652635582277049178179291626121943068641846658657059332112918739540987698264775124749414622030414874205485994797683269767262125132999986204615601748541368601612929678070410615130844677221576916166182425978430862092285664462108694089841649971081715914222580437537806827396644273877479811102021092519717043975690029791844876658255788887236323676684248471579607443002323688379870516382037343486450148603199136621627115826784204940284101480694441958329618772605142013403654322072090386416402644538101912807419672481095234895733697705383248170106342499436116471695159650539390232661190851710097440072357829994808135090586048522701533385670122019197407818557431296691687774621328256486284394969349977572657974875102555087844396067095209474087315184962325585217721876242240433777338554133076848113690854058347575682967586424957728272312654839679157756816765929731292131202583817163864704423125245046167000672309805017559246445970590415907645200088120915610825843481538119722471712605464104691576432386921443431600147983970310568222634878989841978674647101113065781250856643483403578406859254728314608391589435234025465651814759435792359225874625732284567519613571427694525360893668716311004707077796510663977625053909774599007044973387227627226222945438172743009663537190831820455980952653322554996048339757458487972302635133072799611055244999377690462500722255942526967862792237005462437265814520656276926350974161786182196228611657892963238545849317660758328304873666140350815054804420930526743879793059666407540522642678710987463528749480633276214048551778635110910990916125379775753298401583425776335843606268526928014250851486925068708195737857254582289205126479359744508857883327121601987660672072311627060084800654805366583349150930521516495192160839446367096432736944610708908777612145504572203908932411684998534993277432914310443452682279891046511096315389449898209032086652679725060805846209670517080614048676128575794149198405656894046155111426060232648218635985858933352993846285077268432482061728546680652588353431545569844791492892164098)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [37488324078818037895682,307100217846256132972483076,37193104116044647141897,3733781915305984538622387294730,555392668548685884668290331002590109766156,16815420743458435572145318164672261282710884884,25151356598886822673028004585443861,3070237586602492414317411734039,3723878398533908730519077163545,25151356598886822673028006196384282,2357267558304590876233798455835,57159562523592106204728568221783953951,3179170265135377921183987667488,308312391481982579375968801,86177976875,301058836456188620449813083,84416119848346442007584596206913098336,24989077542822864908519858592584289,70456386216624323759461067773664432741,372358007887384040822149735,43204940494870398008804077117526119017,115170382443,11463786408084605601213646211310297072612446828,461828554846790351815905902,59818018515166774244110451217749119602,30992789678531565930422283925426803,3783298311641415349487571767924,3119763659362643182765442077302,30506011840789780536677421177148024,479948568225676996370371194,4288379048182891887777912722043,3733781910583041524623105069692,30506011848043778176238361639555709,250273620792726850219020927,361473837903443337249165953,70452816175774495827795735522111001218,101210690183,114741616916614465504853168477511819004349599355544,479958604479581744309408410,70457359891139638563532955323616924317,696975387951878086046353748768250269405858,631607277945756658586032111525664624612004,4248716608564269051576838656746,1127100279975727031215082469417508452438773,5076008401641293174260513195187647548078576028559711310606,571733533401487125740041675792066562626362,769316567060456177357554353807960662564043323723780941,37339939401337136354127,1747827821989295870412966774312010400830342,1047156360093335316708429666397624067628194876126807221945076592311412562874441366634438628351]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 21036000797198547547962557150702720465209366569916641276555246129151093000606010996164200559879259238123592254503988792046265043725697425278411227551768353740941410237029945812791335516390576919191773605132665556237396191255077971071183202879410127665015324644219692135835699468731073558031550009554334567681153929182352765280409423052299651699824715784743449591670756637504083114890793204520561432112114857856834985135600226527123109436872874184978693718735021501132364939974215634779092440509340828905586502470446444228869524455834042948403316657604696014046475022938230065752177833264301468308550306054202493788655901608885308134838463589704673218827175513122473306947659863203251699060836744013167707468035534793666032755357908344834182852118805265426687089537688412129514247033115247369443605592460058890990172123932708265268643882855281732150062411642133498004429196896886145857461848765857682256732366807172489283317867481357318687359923725498995769448919312282609944246469627714264591901286831898282840469416565275177800785963112664445983345605994038297446582720500879591033404109535580132809067199051001216909370413778272091597856628488119281127246274018626985174280354893205123160879018686601428208684935026668024756990575088853832208489626519227972601618346755306707504816653340053386781573619789098316393463932539260576687941437125914570509193658867030518460053610084837306984235542954589938023002120104951274367517352744651714619901639074861364072886784359109613926384180174307249500724986056798098514333447446850582064456626449212649882284736006956283041632878722948594663367342158070327626380558604067372306817996211539044778854981710528029262965563391643073802385726558284609814007562268954571578476512146720980050257772623915403230976071366267063377333006979876459086368777499784674179755124548838032056342193965899155988325964373789662434067194424390122658353875249961703352733874106827128825278119873766640747012585547294125794116816052134780139294589662054022795938625455945761222093677376974105864518048765790885658639395590689296965711564350519379534257720519821285087554288086818128813082141435518559901217137359656663839070665213856451721928299631935600225811933482465374703283618767733489999624379145698989461946831950896381224726986891743938123261197949081428265967179516385807861894537535127169516238195800786437800044583513890603869263003485792410809052700509725234175407758443691126582936821834212035487340665933513859086934581435540547554048859170465893262693874567708083340001604249377246496657928199457157742484418593140613002201357120831809159276492719817072300318552088633978113225256718821292793710202839863140999308300306716293553057815237465391654282876200124986533167529669983838417082824243702081743492573095603134311316266563665701580446574414942978128149070750524645514080918946999971977793276241809549106212491924251512595092787368637819174212555132849460229233056268982344095299669758)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3733781910583005487027845075980,30830520495764186410572067213317135,116242682898,85080734143412216007620653001469498388,3773381483992360453135567295509,455783925748717205942375450,25151445798269497118827035401425952,37635771961429442106402,1257898213499594034883698889768,261155133526676654000935978,287750321236769538634388524,3723878398533908723922275439662,3723878398533908688737902826544,116242879539,3070244839271966393151471260726,3763492480676610742045980365879,3783299521305122741453168022588,115169989693,3773381488715303467134850044991,84567299136,5709671416650001142840271284790201343992960067,3733773447659456241663342318660,25475914764209097614608468057953350,30506011840789780536677421714019400,25962752021863695313052498836362315,25962752060549764298615999131325668,25962752060549764298616000473765094,253892933046530587658666959617190630631,102821303528,696982703330828645146361929322973008729324,2416735833167861145130045183214,3763492480381300654491941311729,162184964378319173067663356096038966514,113021064435,374776154674522877107836149,3050424501787622185336264856826,33650104151658132509948,20528274693986792055417306857510141,110873253118,86177191167,3179143669062061910572315120896,10304662483201962970547870919431426,25962752060549764298607203038303491,302259202175810550217938190,461828554846790343225611543,3070233959825105641224507954456,3723878399419406482655862363417,372366714822651027402134810,4080405121582948001594859328813,3733781910583041515824864040238,116241765684,5397335743342004957008384139956039195459458357,3080149569840360739476367480156,11463710174864637415328973864183651337134970208,3070273863969513885511768937825,19229903306034513293341548658431330,571731539559820266956078559138598772413795,305895129976429694563030373,3464757989264803248125348032678975602896033882206304332552309325469032,3819512132756870505,34831632655246777521515,3050424501049698372594478257517,111949288814,3070233959382329738058779628911,454574557099129818909021554,3624823851101936661010415195507,297428516934256594264888693,696981374102783355927101626065837685216631,83086648750900355681845256572353123705,374784271350003903954097531,2347400303698572666690706478461,287123632921345234632269049637967238528,84413117695186279659306161701256828289,301057360662648111433389442,489630011036498777707058566,3466348180898822679940456748424,3723878399124258614864468776331,3783299521305122770042350179724,70456386216624325530816945786311742864,9317956058027188911068416241286539404453251273538647954836,32470161148251430589846,25962752021863695096846731642181015,30992789678531565876407676504610200,454574999821002989960435101,3783299521304906568672933287326,30992789678531565930450872033056159,10304662526724178028491843487176096,304674690433802035743036833,116241962402,299849025120578736619820451,114096772516,23909826915584906827175,4576057476125529513,33649779844097590302123,35420667275173707650477,36601258895891119216047,26861378024972473800113,23909718829193849738684,2476109802223759500190170060221,2505820363166608626787749041598,37487062721259958670784,2545476756826886822871376991682,33059484033738884519364,4540129834176255430,23909772878986988361159,32321614270791040505289,3783299521305050712447506159050,85080896432399606458278514808098428364,85080734133492973311210014730942715341,83086648750900355681845256565642008015,37191554706249824998865,102822352339,270826244341085788651361748,307094019379952799304160726,37486702611429177890264,470287197922664710911759834,459410703171527897864082908,295010370147117757173962205,10385851581424081578169382155884002,25962752021863695313052498836493795,85080896402675740690495679971961869797,30506011840789780536690616122512870,33060384698677232178664,30507259758095331026126583596062185,374785156793719442012575211,51628990822559898579648122077944190500646784123758562203964908,6302322142054135332880434634082001218721176934520487974381,51629113404246428964977887284885379456341192941631010090817006,51629113404246429143383848873130364588626939122817902138660335,51629113452142761515822943986871682780895570960134778047993328,6302367049980142602905539763271645013792115660022965638641,6302385008912262125040598650150869431477861192122053727730,6302310167971042274831237546307034487877919896214409876979,51628770125240159304171615673593289922340390081369452758472180,51628794672114519291834547691411356554694283266197036700308981,51628990831543750125608417559830831794269786464804676201387510,51629113404246429143503634912588822667327935215720455896077815,51628524905002994255499890943274828135583928628726214432167416,51628990852497299100021572698117061240919889274482026075166201,391706724409732243803739642,51628990822559899516333866924571534844491358197682935847753212,3763492480381408751883483223550,85080409446555291025279223808734008831]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1288313878262433531830489135198943484970248891440106096387708501367969747810455980091543675658687983300717308281103272223123663507981785201217089339929516783416843424670399277926858251762414465536459490509322466833726511027662198435315712484786130440368488569831434352714656807122893301550011234537535335050044688854732381488224340093080218575906762937831835136580271394692933107769283153910352522880124877842609488710156209604865228127077909419516373868897626720358632540529645605577309041847900231067647078313444201449384884464944665345166815038173504621327037719770876674213433621378745304980368227728448294830254466367621621129117929342001965763115650161639568665635742972825490187524638822224478811137450802796605579103796270153137209244344934045310176108355852306077318300160802306763464387741990178146332134285519374911626761349659130126032616472116875135023275030442189736633857190381783382551462143019641134353020745671298200598884013896506928825708729983670631508341722660187480721907435880172484080497979842857012188250087565358375940138061744873300031557440510950187697148001132840437498537035128241862599348915674201182750267881989894400494065399004646137380019424056119147738683011603590142628233459139972138496346869184332377828204058558389469410574934585541763626749530557663529219911846754482663142480383022042986826320239982903059453797220887038363768106031595241420051324389189481841811965387177734549583054110826870563480398549224098543289296228127616697891993695273722126946944066843609181962665919895518273629201788756307099214800846997815151622674857418950312359160587830308032320525229159628476467213574091264307801761977404395166214350756881327506652288213503460578614084688655193236215157090925700801730089570723101862912972518190892395496129460302884679648844940660222899428495130672898460211413343920120843799976339648032425203991630449320075958336466035712571984914953420169794914628450545296162651247591547473257495954922108010222450352429946614546292352398421931545726832943028890793578978589602338506369876303663809276831386861634176296957781925794252113768238505727170335794030013740648756293604143557279067677336105450502246879042145240200764072464515489637872143534922550242975655241405551753486940390376773384660776221943619840683382637092299517396369760791030955473375298879259258864888763837387985463702921222414884442409157658214294699011949219064551416232824994229932438382483583231691067887012108887927483317440223166063371225897658366061132617153576850046884244254522007385822496597867979604951836860975182430932129432396580075283089371857546453994076078032137190356625407731945671190869304734564281495756754706754369549187884281462876154482467028505201426011268682367688972761887169639379961556008487352161867321064317965425853032516760524665224971136095883629870164644552145023428031306199055812654897616537835764483092329223470028639873611462448344639129585287934113775417846869601038238696468359445729533067990528391712088424223957050170079987990150643314334144569788691653993527354969244675845420898844228266813747757881968034029127059317741469547246520784371822280826565703835082618049000333356182380321073681140194283538110826519643646848669476162835039247130880819303532541639875395522561853033465504090583868675401578290756502000926998977145318373226831883232255858472734011509119837326020419456233890695877197868004128286800217695905325395272156497271941925518749645934120)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [32174472690159508329984,34535655962384952006145,29517817271173190391298,31584104809011551475203,31584104822205691008517,33945288085635041662470,360275537912893099765470727,340930363831955191593768456,340930363327552033328272905,442483380261475680100226570,336094069753274360757032459,423138205676134613663028749,308303831273901293110203919,308303831273901288814712336,253902021312832249476519441,454574999821002981101966866,374785746963422407639733779,1257898213499540007081870235156,1198400920284492276967687263765,3070244848864345375677988148758,1267801729533547841065361479191,3763491271455336935668464653848,3723878398533908715125376587289,1257893369531489613829794567706,3723878398533872686328894494235,3783298311641415378067088447004,35049271596843900279592537636476445,67796956609947007405797159546214553118,696981374102595161235098419262847787505183,493256788495342665231177248,493257378863210619048629793,4278468282136083506145896502818,4090301396164705704361229620772,115168220709,4129915477421837873158001595943,4169507793586349827613654259241,104430671402,104430278187,105504937516,475112864947218479671547438,475123491568991181428037168,106579531313,106580186674,107652421171,484794307758040261008234037,108725638710,108727801399,108727866936,489630601404366731524511290,109799249468,109799904829,6302322142054135332880434634082001221229934128544986994238,6302322142054135332880434634082001220049342507827575690815,6302322142054135332880434634082001217983307171572105909824,6302322142054135332880434634082008475079999721499388057153,6302322142054135332880434634082001214883407444278660929090,6302322142054135332880434634082001219163898792289517213251,6302322142054135332880434634082001219459046697468870039108,6302322142054135332880434634082018146486556638532785706565,6302322142054135332880434634082001218278455076751458735686,6302322142054135332880434634082001214883659692038088332871,6302322142054135332880434634082001214883407466269699774024,51629113434176155174453211450436627392401907765297799392171593,51628622987707476646978299923516516308749691402221802837284427,6302322142054135332880434634082001214883407461871653262924,51628623005671524557481645014576473919431607202658570537834061,6302340106832885890545524802331853725969569126669343823438,51628966314604232049122809049122020962719394922626531707885135,51629064394318847466009743983331758582507736817740710164076112,6302322142054135332880434634082019355412376253161960412753,51628622987707476646956520522399754000688842922196645886826066,30255578934535570724435,34682797512225863112276,4863988756925355607,769311085983241383497877232354746391478135693241521754,299849023030893115283379803,37339633152164432025181,422944893955448308706315562046292394352316659614057818793708918369,1267804147680352996499180033635,1198451700629332496592531134055,2505892906980683546669371758184,19797969280834683930489893802907243,276876482852898319552910956,37487135036140255417972,3733896767833694501869481629301,6302310167971042274831237546307046580530316952068714436214,295012731618624756815861367,3723878398533530386369204688504,3070237586602510439716138194553,26861197825993812514427,3070237586602564485112032073340,302264220284781501363099261,302264663006639271734515327,2416735833167861145145346496130,2525695107773648276458404779651,4576066273292424841,34240472021809630516875,51628622945798916973485427357602879820283848797920975742342796,30831778316589461103425851427264143,28383135627484355588541787425651979438134242390784692483490619804883621520,3773396000105323926129932506769,85080734133505068915752721102109677204,6302322142053823122447655205358019719108081715228433487509,37192960029468036306583,286545674791597047582168729,3464738239393147059135948685716815619535630728739996830482621508392606,2178967920740494672309856376479,302267467019816075650635425,3070244848421623515705372251811,696978715322273227600782983254887592302245,478748793378407555699512998,287752387290192760381085351,35569592490168375711401,3464741532812668767936518319765143078626020783660874275344826817091243,63810651965122397204138449283530167983,2476164203885642158507327035056,2179039251643550627919248627377,85080409258360599022162506002838886069,2129510768264001333967905724086,6302196416374713413623915289197518316948086894582289438391,2476109802223759500195002422968,383169562539996314090547665756871221550233069853808336,32764300128355721909970,963764743854241134697293525028045867194067,3723878398533314149815147075284,3070273862641348312204681221845,2476167837747515523384649094870,1125555035717727387621891896995810424908734679542142682,2416744296976998106865030305499,162184964348604980624268238839980660444,264782796933714012697237214,308303831273901288814614239,2179001772729533281170834888416,270826835087190140470204130,290175256011325970941253348,696981374102783355927101626065837685741285,308312391481967185406957286,2228558066273847025726294824679,277154422952952319775224271699651991275,3464738238990774982033888021137742036277257308060607567178532610414319,10170294133399294109311005329875657360950990605,277153449070441320806481346283101099792,696978715322273223973710376501422668945170,443691420259010822885676820,383169562540050774555539197003826170395459538651518758,1743228743095269751715900167975,2387020430027524740010880538408,2416730997464582686614689027881,2228558059927122110506181629739,3842681951956134581177951196973,3109856503120181183861853427502,2387020430027524740010880669487,51627593042941652284352665546436185571190460748568905037158194,6302196418201679690495580765790297245314724865188511913781,37192005138780329482039,275660470546840765208893240,4090308651047897095818109196089,3060328028448395935792596391739,307100218566825491315857214,3109858921414632362678089488191,304674690433802034132424512,3169340504202357646005953632066,26043881727984345999176293940336456,27599608148458812938058,19148892559436573398894741836928843,317309547632615659758158690172641915485339541842368336,317311739751245410837715791247498266083292263993186133,2832520458062155433599218325335,26043881727981984815934859117729629,265987294976218825673774942,2753286254460964184187057280864,1125473186273193690495435806302118689965776031868655460,9612937585880030404177053209725538007038655396531092526956,117291216067217618419757989511375169434893341104000,422941679564303586308460168653220766282895228960506961600819009409,6302322136938344357114920331738630372414431404531622647682,422945295689956374085498925600101989004341800440392211727715178372,658856453806637001160085835856969646348165,287759176754973586400647046,287759176754980183470413703,31878856388623303710603,4107742508908418956,422940876217955933716751195692018456850914747943935790512736606093,295011108088942715088803726,1904776276067391777540680765997639731629281942748479789785516840425488362459404178,696982703249649489134464017534816590239635,696982703249649489134168797521465664575381,37045314008291889780631,2238421686427551918456736683928,232514868253280351973542693311745237628652742562045419860943526811091325982622,499305107644886658792232863,5397357526731373475494443725714463767805499296,295012731672674566862411681,2337443590648406740186888837026,5397357526730481009848130093306693315467614115,19554580314809042693171859540842406,2337507670653596706381431478186,295010370201160965587343275,28383270470005028731064196712074292212098800774869944271764860191383001004,275662537807290264305571757,29694556988227655855195027222861742,3464711907703981736257742930850986729378728214592073095744786904946607,422933242330383646920851545473447602477747904290066312110670124978,2387033729982698209565729757107,36455018197933184128949,6302322136938344329891001344261119981409621848797771765686,34831632655242214119352,76332696027358731559641257202510552594109107528916596548769721,25962752096817538851017280992876475,35126023839134861465533,297428959638095568348846016,81853548034146537164925943344934724333082395023297,422945898438839553993753833209094475371211633563260030812647888834,2179001774795568621825156585411,29518339723916216670148,24989077512599129068293971209983941,51628696595393059406607263521927750623941432787079088198424519,28383378327897269807678815314025186799416681751295768611641521917587134414,555397985947615214664174516283795818289103,696979375635865440794415236090394057906129,2476109802076023400422259464146,25962752060549764262578406019340243,625317445856122726377570487789859473246686134416380476117007603673,13955308070362652726132898336479194,14317775396168736609713656906336584863557294064,3109856503562993133419739551729,114741705673142131389597112736167535688108504750066,618735427626834912343670876219343544386398467178373366647053490175]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 15936186181510943450047746914364213741219492909545496669022048390826161132041244419714446366349335345713652937507558579208855257738473235551251775121890513795843102859235409088748966318249769230453396810741145147654839902898850130934661334317502277521004452894318196958281667884086201618111456677374597943769035561213847592422009998284125332478841770745011824736212210468687795764273230719981291510615652765113635934398691111412802299351412012166362306603708176531076002349336449068006890734854953601681772567516800727354277930492079703104329192077669583760456561310379387946741126495956327110837028345434071572025492796340225002133745417496504501544251128665557617904338024910188252598933189788707149486607272522940904692079956778908356652114634807887577510478114859704672686694722863608937436232846964051994928978987704087678057694223635718964656362409170121845429046571413334213582280123780309868905859291150742327910196080888982460640884395860529412484976884878238894199615840911174837335597670296584924916256535339264627157485002665922921607865183775798876248609020189565961909973705600429634328336733769284259565950351468437028519658752817315419825955599465701704140278790084206857081716535248855303622185631441662772954170159550717850160377197711883038553825282772252969456729246065922391145654536474803530630223053425672871894390466152951583481018478675061714292601618408136205372284597217546503218522925651747279315687276043799054738676608428652496881894806879375723070625063828099032129619935928320583811343571368519307504637995072011789239674256459412060099709482206093215692820833054116541713407160055052340552428209561123150721966361602833976161592083263847597750562896987316971793664469744406013592510526926774545703289942327643675898424737788438404133180708711610161912803920114741296562003132618632485966425284372537035061415021430858900061286046398276775881622480737028577614236820044297833603177656649391755093899983770963873988436131866926449932839930415863647589707049405604106675761304112245244053107398547237155871805574660495978637482367642899130299869654728702607114409919668106368494322810376260979799584141321631977169533303531580713663170519326413432282405698421544478587663133545006947450337964748237147098053199984250354287468816096276308403959688171835026574654264050964510005608019493258550495248969778524689584170464329606988503015170907907478993326455134405654487169873206306587120533640744634481339744404797406911469210013839805589779364879840816112515151482981966469614559759623829666126014520965077448424632078180928023490943868954319595068508359056237982497980108372087845289578537834809554914687729541068325163621082277260970844336260861930459872622477624450138560245109938135991198978047320569984471784716272665324676840640727696565100850338115692485497936139540643226519558232498078550270605242316646173664061093060453067512265681293922033278906867344447425824848883191056100236911365216626455269902108915948778965621545970719513985812133672649241080312851047261306679279956579828815298919258848384059258469266261908259939076503544520384618410003661674313888471828337536645734039558475782046447358318179414712475508803808223367732046009149905618401290018709650672662246751510061730074020658761794188691912130170734535937741717061341949853190730354211028745463883529221656388784402664832746925536954039720027197029423331707119028291954640112025250207047567591182423028177231627281650215642471670352775078475576084651116322397702238928144154959759687032963202704314294550637198672998470379287164643190516731326688656782279995652542774226750242235467649720853194011406351036474559474677381849167671203078951830587108351425185377430416336884116429537658375784709849720751433287648745824409226722)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1747811206639388179090441706963499981150223,308303683537808117436684304,10225193418219527299371861103900852836386578946086748231716,193451598171349688572155941,3783299521305176813237878626342,28042438110221288937512,507767735956113064852330537,25070326037989090763924726962755631,1747775316915128980677936634074284507207744,2337443590648406740186889230401,227305653569578170133059650,3464738239995773309742032420353035855830799017816098230614960840677445,6302331125539949017473505960029729063262481092016661108806,276488997460540019818099756469232900168,25714074064434744971474952225306577451899612429104711260411982,51628132535253218253017651636025216060927382452099871562569807,232516635262132785344321382568071256302400586897502615427126733237439828367444,1862070986719092325309359888470,67797605706495997293460516603259197528,5665069925587676673362733793092482113867028590,3783299521305176784648696469615,2357323175976059072650696005747,85080734113695610434880810926968805494,85080734113695610434880810926969329785,28383270470006434875454613465073608278600992646885633279823472897799002234,461828554846816746537982076,3060338901991577922423774582909,3050424501049752422387882268798,9612973513974780909763491410909780671424127598320796506239,19311171596153290128352630305921154,555392668548685893131951804069488195934339,62276107467147748232643990811998510291053158996045869745510537,301058541308287839143499915,691536856231969060364920366684918390986893,28383405259865537566214787812665518077296958531158653210438730361609689232,305895130084535885419649174,268414002169590742817282201,6302196416374713413617268743461446013179245554225516943514,51629088965136988332093517328736498862633877727849842883205275,10304702164990592849198520632842401,454574999820996384031807651,167500902667128020416826783050263828646,102820190375,25962752060549764298589608973473960,206039913258080851337445453150632974505,273244834714925284021344426,696975390548056228293004827296912768932014,2080011867345974132072969990744461946951856,4050661917871631396599383660722,3050424501049698372587767830707,18243686561005654557808087485114705637470836920,3773395991840137655824617052345,24989077562165678022353925388409018,3763488853161210035830299433148,51628524928949698583166735258042204119640225905788669148829885,23204334450932379557535878146889919,74445774203715787254945616538280204480,3783433726238289540885537298626,27599482034482358163651,2416716488878863553430177355973,32617663014660034664646,374785156793719442013100232,3070240004454149668973682399433,6302373020579349669830920511229766220458008409223569119435,3464669121371492696739397213334907944365415301744547817432355330889933,3464669121371492696739397213334907943959767109671514408953410305169614,2476107384224384182162784327887,27599554059083795339473,3723877189608053051911195859155,152367255363134031826592872712167949470406375839957,28383162567684566463956571408267463514233737376392452132207429001088899288,299849025120578736619821274,295009779797257610433042652,85080895838114635599865756829499791582,25962752096817538851015077942565088,232514868293735082921870281018757091133126748927894486505669676516905554581732,374183153098463745821511475211967241250153042697918696,28383270488110199274443154895532451501870588395212004150726894889085475049,3109856504005751019983640271082,3050435381382074904257051629811,3050435381382074908655903447284,3050464403865959064571037161717,2505892906980809517703680072080,5709649609331364317484795047654022818803423636,3070233959825051595825124317589,305895129976429699126925718,769311085983241383498931917667433281764321153818860016,51627593042941652284352665547166471161586496245323765525027314,44214974365898902536844484252674918008472383724020,2387032521352044518912463149557,2387032521352242679496432884214,17039446328262478808116511819330506884757199351,5709682301693920647491898338134494794155170297,2476167837747515529981718927866,4120019202840080170391631829499,28383337896205996949264681308301959232493821816890933052793417047729281532,28383337896205996949264681308212745359340401087001182029365693400390867453,3050387024349290319090063022590,220051063652389912952740351]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 27143884494574221122703653418026858643998128590490961701630664413926586471005777608658356252895126110802174406007600134837363412197129581412220746423975355468773407678600584137757355039397636701286926240265451572347581375494735007539590272068733029662235714588902366885555605477507711918878789152275470494462567124107504221648193367637884123960963776399844950378112316860437110205174746422917010466280408540018279096598516768181554129215397981181537705580098834925306189111184830975546735861481054944996102931930504839963203570777174977391217153250933477342790916709699224632721811113010544600152507413630380105335454301742523956287362032777288444875085615755050512026519072580832377299650987471089666648965611037317414196749596211041861552961707466545175668319251551536504116124105487602815624333152972172080987835337701894583036256425636297867107867692235426025057538011017760336956789559042783900390527748329057904246172730351083795540113931748526933680745836496194885846687805649918744353274061153498160894361310644497400923058430862788230629216502385094381206262173641608968106535407423844205505045057980636937067477117144741498099408292270462347359631415334261475427685025093135717398986830787073892070495798858369825417597778052008381011836159404485699883336552291616801185268235912464548555381517716825011982630762736426311233862751533631509266496645813685452109511451152455681040777191346582425934315477235763240104265936922322086934670301404580414877727399431298556381705932905011762311547880055448816832453593109056165970695699329324936771948194966162640055094136375661263864466828240052352149828112668494341858807241427588963640415602766908412394670810563391703455011515117321991094132201238696986422685909434917221546453942484013214710931404828456814342312934651387802947004169150731291406817513273107193950438505182457960170236772378708721397318956628040460302554198138648374185915500575749537243035168156037460112576041758897731872664815972127461967828330322578534327222854689680158667377283892084871095192081710655516692910826141831043493841274735728373160296464705186725781960659813477249512806741039335001417120437305350444105358323809136156964850220124727911593097856941339585776803607534295480675087855107984749799870399962816866306454227484945634423245209752164997330414796610986040326236677967307887091250847288919522614885357388409477131467510813408797035799996451352436029125398604842299844889843451483734725755348521805614635669645808978100213888917020309739141758020201749803059278918763756645327515364932053960430846585398575542388393348494645534575671444808929388824131657375593486167329482690094962108473509460837513217535817126666429314735290425203954747183255135928876805380989915191992141395374369385424858098474433493571197890351848654923024971760316903728769434659699933359913811220460812498171248299652095202358173496692076663795353979054725687193507747048339866105880944632026338180276549662556141637388424839328112893412414980433298117390053589266710033310682883633299473091925916504113043167766148222880048614136189668598451321016913223723452905315886917444756070548577713997511247432288117531362947750623160305033)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [297428369414349415783275009,3070244839271966386558696987138,28558890586300848794977315641629187,3464738238589432837719914648905682367153273510355827651245620008884741,2466271568626570575564973414920,302264220284781517201021449,422944692793920701199923676079870818025093939022164639875308231180,51627593057908160024539797634571307238958549799747095574649357,307102579966246302905309716,51628990831538268513181191430199096196310564459224776813353494,422944692401553943116836124453990503912487969287146444344081553946,2248773312146818621128288048869790425094692,3464762924773918137973487949701438428043710321652861426456591563266600,2387033729982914386746694343212,35049241881443712377145271124761133,275661652363574724636482094,84415795567531677508404396564602952240,3351078359224916530,6302322143150662974292185373951312482349527397120710318644,2337443590648406740186889230902,3070166259093691409269766527543,36601619197035313535550,74445774203715786664649797383481399874,383170293290662524400346080925110632539191517112375898,284125314881608709078587995,291385954159734693022898780,3723878398533872664338930375262,422945697424467438833067811090625074294992431286288562605276830304,422933242330383646920985420732676756487040248486524205739787197026,459410703171492704633395812,264782501767774641478081126,2268154009510857614275298368104,304675872592684220108511850,25962752021863400147132925269547627,4129908220029492986305799395951,4130006146562728697613097966192,10385792160306032874741118528526967,27585225986602111447124855753579129,37487062855397693561466,34388009943404070902395,162184964348604985494857252019271506556,3723878398533602450560311925373,206050948117094091949500404585345522304,217629079942488143663766146,228514579479236175826655876,226094956790448451650263685,6302379024063235660954736851046611740797603225680209025672,6302322144612521423546264782125278818161321967221870992010,36601078573765005843084,299849023337181873363262095,25962752021863400093087526690986640,25962752021863400093087526422354577,25475914764209097524518883861437075,247857539806734889492552341,2386996253282290156061313079959,10323243193606833109676427832760061685030465207014581934745,3882326258719940343936451811995,1862054061462415769924861598365,30698553024673011178143,270824768637645866464058016,37488323869908681136801,37488324131594596031140,3549205980934085287,37635645810052944599720,51628794684083120594059409170622450405259349433301092644723369,51629137975063108998446685683290610312215047317683275518220971,37340443892473248225964,35126834603619243170477,6302379018949095109120614109888933190423807039628528360110,6302343100354105104624257167928778848248078256336109083313,35569556421802632583858,51627593042941652284352665546436254898253464694850668513761971,47815762257045511871156,422944090486426177749676153734343305567325730092999449224659901109,442483380261466868974721718,276876482798848542256011959,454574999820961199659195064,379621155166037737070303929,272040041236183747312163514,459410703171527889005484733,308311652477198167364377280,301055737187024657055357633,264782796915679820830972610,243019918301084286475344584,454574999820965605759785673,305891440501511969968036554,2337507670653596717376547756747,2387033729835088219379450682060,422939871734483866290545962212133330040562444544239130003941661389,1257898209219372883058202286811,422933242330383646920985420732676350799230467418524714110465383132,3464762924773918239752462508681521353224894745855825144235189687589597,3050424504739029172934121659102,10304702129925102784113584255572703,10304702164990592434862950156376800,8600633083084024112648552952437473,10304335654941447557899518831368930,19797969280835568923860868998011619,10142403270453049909069244167625444,7789386226204146541703005213367013,33831970449157917228006705197619942,3464749761139390346585875879775688014405750592195448244425068350053095,10385831800987052239343518724266728,10385831800987052239343518724791017,9087618921352024811390322480585450,10385792185695836269885367168309996,84415876746671973370733302711711668973,85080409565416877166995646704291879662,84416120006802767036113277992681085679,253907698650631607918955630976775789296,28383378327897068523476730904918083102031624483187825746452750585323363057,84416120145504035689041153405901118205,85080896343200216404954926920842091262,85080733846238899944036504130804292359,59819560017913150879960194246011722506,169496854308714830139764693340192054027,2052663664323876836022251746954880496638732,1241490983080968519200789682732888321465101,696982702843496172789390761326740383603470,14317775398827192630992840816747663542198672143,46773628239745643809881306854939173011306607483664,1137445807864647083870656279453923267145172274601892625,1248192555934793988723529972610682611881254232887859986,307103759765233473282513683,305890702577699229794442004,211586961295173613380836117,276871612173775768615230231,696981374102595161235098419262841076456221,257528060955965180505430815,696982703573979861394791368157268372232992,3723878398533908723924691360545,5709671416650406791040807536877792238129650467,3464730012874574107179094379123631524123155530580073962705645512989478,232515751771187364041848724743109479897733622827215051855357965681035750710055,1802652282389344768502023985967,2228535090779325331316591237937,2387032521352242677289356565298,305886274782577214113618739,2060180080992452322434877004684,2228539926335264039821157899149,422939871072439804498809191145327205976568174859536037574976740292,36601619005720289909702,15416364608281867225941056737024968,3464711905293329464594581213333472784568609652344843651636627600874446,3464738238589040464981002779468003488757304015901818148821502281423824,279289906552890390252821461,27452034198047490153436,3464723427039352030775506953338111739184229747413400810368694431816702,37191987010030463196159]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 40675054892966284756096746703394868373677473982456340174740115929673193807579565604459345440479833805313039128659615412205771668095277306299896056915340446651057062757943756727319447092653198107447866862381233551734885410167540632586231993993623094116725542271681425880180752585539263489911150908711002181293254534932529189412514822764140903919696049837192782432041818305042207347804188745359959908392387016963929413964918873054792134861358179722298598947671173685103047281884871999820629273691758463176769166993746110370662035475593026620670055904558133793470320492347257645807076857478985228895210826953358777824058299214319164945617437411410553814734106670809179637559353547488598238715621384594513106500514067980966973137356668865491031020565741106731574940579686270469074083448723088160831381424116667605436740469680234832741099863347701851866573828003864394553427547458865093319779022910076118755295523963137412648973955880831134711217839704894041222041204409439557449960696663751506311871825128591145670303785322976328527371916753854751881168806411621485994356848629507892810321186890535135997594410414268041075716437206696879449270877576920052246841970919304046103014516136178776601070277361908452616468015575749051097390789621447925134257471556446267889293817086415036231676662578281829493210701412637985478827059516226625768515752612146050685647809443957162738574433571241574482017913552868046636456476255274196550838996303048321449764044748270714148997522106607541476443833751682198427046221819771593981589338501277918412887715006825319816003558097686149540468086838808929845071702636009724602370046794891897188850377670311030503154237358786809421917773358060715397563671203530993294291812688017192606834367075177106678589441669072574813309440772833974702727348118585585268388967001191147060233535335539575369891450597862160357095598843673341687731534025693522310055186546401208474306052329969788667294018695039798837974415790854497429832019764637595207953921287320164494316622418538750418715817832636962158563113572531990292526941510070952542044146007074303748178938127199604349571956524574676774308201083754659675989475235933470771701841718535015279252182257831985581688317882395520962312317349681505430416724475261213593381688214879481429284358738136021604275038528579212787760909360852981037145885985817136298578529217560627685624767491614317010320471385436319104525517964637778990166330576726316356919484129807127607467469437284509876029169208813104380383003735507259228878541392571127077308608797828373980670830289352774491250135812394402995635225199389907393455836070982924701233763933487673096474077363354058792875825546577818749257978507647659208799655876958274200890729964050409981294281462018760116797074547055461212796388770170468180894335611767167728637584708215223300040420031780633712734994834540953263600134588172405796747726968029365824868049997353251497556405533189616956864534660795452549657534841615205390782634423031583398498562284423671962802463798616275988620607956286297865926535752988430095806248635782897839926389878091843833723338446321975651280843325699873651684598501411130529092799836512790254963842622592777770333181814964302470666670263374312519133066798372713626920103664681928717651930957275749123330401250258223803968266849315230361583116715646793543408664242924353225856643120274719272234353673913300635997724957432672328956710291361395351789166638988564651824787568284311946190391167627292672265018)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [217632031421548735164193792,1743228743095197694121862142978,307104351141907755173977103,232513321763290286181068653937729191783084509336381555358353787191691809430550,3464738238990774982032061054860865053807522012684510884405947858721817,3464738239995111265680240683581969049706665695281716578731260856540191,26861702106004627692576,284121477454383237738667042,307103760846097396468325411,461847149182795861154798629,51628402230522437072608543840982324939844193258197433927343155,1128483882054815427291976250097356114758292156196822088,51628500415006259666090751385094552689790545027275646446115929,137753666422673856860522377429902136530600011209828,696982698705854903083654755735878830333029,1677063050133350916569641457095297316723814,3351078393316220011,3070244840157428127491186433242,92085308522343476854872094996874069722931422502112,19067327102048428221171213665705217,150907894869622587603185731867889738111368883314015,13871934742031161713619331778801004199894818151,51628990807584986982120561721577688235284332595956725381340522,3109858921414632362679431142763,18256357546161547930448517523709292,26123742447000322710894,253902993706008952314042989545632243057,232514205631711165740977731685494846815987257122074467076734272619743949397363,422939871072415858525009319180924979275868451809975886807485390326,232515420500824589874091596273059805048608980284352145403255505331229237222903,19554471362787696783898525771013626,422938665868882664282302657266831856961481521234110022765285514750,127826279168937280237459594631563334923923468134247808518175997504847592981501585218903551]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1174695289060835724915590416995148046170041177833845573637544853874017820263749971089634595648282721978823939597891396248217699224129488784190873383818550844495308064014222902119311716580285600269068764575163906380330067455861351038850611565182455344645364134020107579512635003285910929344468212346251892660710748541492238185012539957471759232618557195146306826813304580796691955102544424014374040680955201164693831234464741331890984377656166893084334976503330447108916395723725648082417644793640369899520166916729854518047672021090875470431713702439283655212596151472844446924415585916270007843508805091683777867852816354297976369615827267042768988934188920307954187156119009094005114776459489932795389231312206832901330505183433118237022328109654962249644064409428479765203861164425233908192159420503356561218939834390920740943480540090285052265241487726271979832785462534204223262815357095688276074225355313301508639949852604283833167557923944131049756660723039377632488239192112661312686650597069565914023879949477934867687071287901867416272704008596569256046925235680693984060745221526984847363021525686260417404741793739374669412626488368466726095593724978299081971829403617223299205850714063809734317159436819803058908333334793136519889198811116002222298485745243116416757234731953823341282842014901020066966732527581532010310380472152787031245672510755034164253990122630316064800661851326983532310141125350481489299034331248821332426795343346321339951261167241832361090476132204602580882326871511571529978332020937914735848314886367092177896872548107706460338284985280440184219017760726406884816554719072303167034793734731115205029295456827335357605927794484839501799708359932700422108259898189100833371303547592653529950381043247490284723067940158898234620133309151898287083274564731683126848957706470767235324310122190177485336024108153891253802197220302537779790529003955937432090774859289891204906185797617010235085593715675162769308569264927271252143588557570429150747549214528287800605204179595373860717189295749776214354891720688524875352627281282815121551194839671808496316818831061042769435081880430987045934402423762545237045689532870798154677823089022130143924730353739681626256952360846187797868594260148670502685344494220005404398448220133261582094960440663925030798452112542320812446605971743881304669440566206986510457391710318206817431839254545595793944160988215470156527526321690059948643484552288450566183331824861376718789959574641897091499228218478446920576717792347310824117186989852351847646129278302187506926512961874845163728819410090242510411123748033410486532247457432524804474935754809442963272889201316456214663096315545790509077502792853715562669791140059259957509210311571316534428456375191823405070226152099466913038729825469729631390495715133839674679959256578438249199259959302034577218527373450096859001311089879860756669884424556437744951007087254904443637964234236426557884467166)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2047298245255517245697725011624088254586453,6302379024063235660954736851046611745078094556098072977253,2505874764828293120124231491437,212796772756690750714388334,28383391788120932275279247281938331345366197287531117536763711573554667388,6302295194155214108899373537314868834064619292145048362879,139587679539010991618061380283449617961382667722626,10385851542738602978499239236575130,374784418923954293264588700,3464769506390143228439234954241246553584605481701467634321649764179873,305894244640800547561447331,19797890041790804217986280237178790,85075865770821159674155958126072831912,25962752021863695295038106232692649,379621450422038109479051180,80390975988276670066457851955124010836098901417908,35130401162714250326662263813971893,17201266186720526109506817352966070,2505892903733876423708277284791,2545474339565615470362938056632,3464741532812668767936518319765143078707170239996441899656676780580794,422941679515263729366127134518478336249992965656608048862756904892,374785747035486605189783486,10385851610443466391306522017341378,461828554846755158048350148,232515751838598752456091211324800984299364245769786598269057625557815824523207,10385851542738602906435041685708748,2079954478262417324638456094669,2198807604727427660518250979279,63079919600645620181841024996126413086758209056459001547595734,2525695107773648283055474548695,1399410589795486789484453142734697555501018,2505855422014891020492617424859,36601583168240442187742,2505855422014873001692840206303,6302379017852611927635149489867780347777819613094831497185,422933242207778015513907717897616886897953342858525037888676339683,730416145005474574574114663943723623212258854901981159,28383216540236858839156955431960227346815100980491872300907674445418897386,308308849382854663074553835,265995560126504321954750444,217632032502421442363006957,10385792183276066169276841876660208,379621450331966117467987953,2505885649293406934004113481714,2337458098201018027696659275764,3464762924773967288589236276886056349773203167958543816653149106905077,85080409416844729344488270072202436600,160191284663678515975019082395018633210,468285033373239776586210792628156408995836,631635859755516942799583328910709858902013,422943086052026892338860870507996555263157304569385475567523241983]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 9522782331965717784104572994223981127814412169561242408165750673221032361466873003564116582744976165904590346393101783274857418659401397906296138946525515664391999753347238537584462025985048558800092981266139924513439801277632417562699144566329674044716746084082998137530504893378889564187042283408837204710898857422488148636491576311027540473584347918082904995695914161283104752083437241143908120834907832425669017657886772187604276114060773087089183415684345103892005220656231971917865843743530240622091682017665196089958322125317463086834486248445297909614764406421740233211087858464173377876306984095724247781747147177770285261725854251512272928395953194126215291297760783120401195556604317378940929482451669919195249194545185845492453888095990827266453990044550129150704397612521851591304363565948744365933411754170585306011746417472072552809828055178217364665388217088104511299477668575866240744043585720977208013770807599937451782436674411406760583778353943535702290057099152404851258580337592135394711319337045634284617722392721401975815680713630909985335974383587320929009344439257001703363116892411949237342567508701566728665507401217349153759719699686203483913308945709770942770159920330837791061355281943358862812313666685446545590577720168069221201723186377494383415089228772057341573490375652853062035730993664130990500054703295036705988255512535926592694426472332319242047192818908426362737590497484555811750828094995754817360551715016704562133116995189471585115185645946477903189945675592951645669360236226002614915432843067693566031396975260835985043183044506333445647664818118070175252907362386532595574417038116621379765069004811070352014755700804553936317920689354652337291760837478963714389791841779685149611343462950317993226515931674729923016956578971996911001630802228040651184855089418294521732349034655847660503164734169152815079524052782749954349399536274878123228705991262497672552158444001004494769576175692313949569277154901162564652308810010074506834698244820778887180728573112151349233225849814677453927576042962598726674288233647320865568101849909295299920191828237415042861172321036858081081146853596837503411633562287587676805149105270659443759791670761174487702020039408928048342659000609640172724129120234805861886935998522248907922585978232462277214924975243215670668147020385454198039201396888568058724225038035935998800785214689185889633942721980505670521556425218670837629954510153704776956150407992671092554359250283169439820437127133692518535684837804309649592920937119141221809831375737755640181834480451211163274069570731704194990396553270887213321731508842033431056541791670670878357198980053731636245996651466390455022722405890509090599196552625330541139833802879176030831247871157051794271604291513619712888470581865163383540779120577646636677043915168804811777116482210452003139912925315567603387136566638648943294889327480038200722534921865564496914908416026989372697983302658216814633371642512687465758154623685443050783097051868581169107364712421481147085)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [383169560621908991149091840032848311675872798493057025,25962752096817538851017276697387010,2386996251363792715008245800963,2387033729982698209564119113732,3050424501787622185336264335366,51629088923226966844720213973251663264627179023742831865143305,51629088914248597446459475894072845751077440754169954782453771,422941679171984728212391048590553936932565051065431014970219601933,51627593042941652284401669531235424189260833653302399216164878,36601582976923270946832,37488252021223999971384,2387033729982662174168150745146,28383351367950200652778799653573146156499221726677591700872175899817320511,290175255597014609049985108,51629088923217466861070111118977107897857340457631453243809877,6302379002505328230540660425341510063088668839088171032869,20608730809592634609883454291452252,6302379018582069275856496819152339033257818152672343400957,275668145167014355499393534,217629965962682026211451391]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 101003968755251217979239126897734548847406036684724544449666960788388116233864551680360953697360756664431008362617401326055808580198050241289625984917448931326783032108675990657602381758290537007596678337422815843643983161557176235203718783106590871100384489260728192241856874617285963670732579115452806273924785689775531491561749509067845403387394037639184123486621687803444143399391443438990969449286396306145162339238732962125897567735360244679207378718406972956051665810215591800023255972033600605600368154250516436475521276083741033286446726746480207358456625582903176730432493661663364147576611146996576178408835897276313067347002461477602410916979702458070784654578328767202131862994803341054193095197830951398515938790647367934978654068513999332244103235334209715917937967343414159233068605718247439837004354850541253200513322722141616576542095702254323907172997558658781699297624598399376551356396365022323118487202673782636137670718341258959320125759968147376394343664376006534449172860920805970681281760296094809983729211134263637800693553685327355096547620070253583986147488043799271974264569800646005440542113608596839304063327903681568882464657461782027417417378683565217243176173394510741611586787329622838499953689755345194373235620571466943667690408254171135291717427449147852724267239165061533492673051583941513088767119566813610174593864006342358161616790307308500190137609640274559892725057864858839323656534459099890650278898126925155563089193807993575225694551717589099714942840398494697762549277872504758970439409503663337465169360719122892082209110192497213100316572060391091509472649750788200710813472331455141145696629994477045358578722439914086907688865420487870571042108616513441991581828286580169732493475131538553985444967910819358646727282301586354243427980276320605674537386980664677559487230098900827154042853772278142641651101483682387604149902408913357371730723943576805732236713619163831200911213901943832018269908664260818854545647183711493739215158548543219845118815762922930576067719087012697804342225670489086796326219737210664607298099346125603591141430004560389962205824829542440509445652881376915272317073470815616429267300938326761003947336250023245812275986002480296935508289580200862954710916743538815806043937611262338240790290136761126986691060895490790975690806907962561210987468040503493660607989371686575194367457827092593510528294879843156831248804756380013777106787097459202483105926767799017254510555104666374559518603861946554609320086962726904042664251735408475472552130872130270080006599181652595158685064464157304780417089676995951427319819242228325863603572767059397469128040478407874309803185945718963053939146693112258226689665941783838369434485859129767646088729170743267933372047741038138970646753758270480254403553447728011095033230067390531083847960493112382011215553070311533431220233450541887051513012500234287770032040968182860731482077333818112930506734)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [270825949751560991858008576,23319422911065019687426,769333374329263700017170462077821052262737190476620311,26566049797667009372696,11330128952832582254737110693599470854985785886,224886768354003506501788192,51629088884306447045753807480442094215576716884252830899413537,6302292200999860855210196893463336943459685819907130565157,6302379017852611927635149489867763416175228911374795317798,2179001770368223919152820527655,116070898748993955215155753,308310915688318925056418347,5709671387402847277358333035455413774404756014,84416119580945347859700568580132839984,3464738239995111259693929977074598672355855101965612456079640593998385,227305653569578170133160506,51629088896279068458768564185068160477628973037268223304966717,25962752060549764262578407898849854,10304335691209517672548142758535743,28383337843539404840598153295731340302554790086027621014266313016901673539,3793203037191682791815397777988,544818221991935632164429915497727324033257734117794374,3050356800613450073411470664264,3050424501049698372592063324746,127827493381459083143519603965503673130709492525879027647225832663940417458828515843285600,25151445730569651220407800007074401,74445774203719413442108641271005520483,85080734143383198392956350007671038575,10304702097283367658654854294577776,1693330138695022187753662765638481763607176,3842681952546502449131768652538,10385792160302638583755159471170302,146232605647891251157237260398805656320,2525699947904559663630645043969,85080896392756504340539633194451149627,3723878398533368230394339828665,85080895838114635599865763428180501435,305895130102515090966094781,15416483468659673580700263795696574,4278471909355921905637562000320,302264220266753909519623105,11463628500450274102356965198552577066563642306,20527908196028086056361049107080131,66504034169972064027454395122262738539460646872004,769328624448915150663698802725439084131607688351359943,6302379022966574160625286586266012020063177437503097709513,28383391727231438111650358451680129589478106639883723816318596574612857809,232516745676572963476140233365712089672103993954668012851620830373072208176092,3464669121371492696739397079519545722786916358971493645536798124057569,769333374329263700017170462058471597474335669041275874,769333374329263700017170462058471597474331270994764771,6302382017948804488202010702664517627861738877213140624356,154181617830502561534978605633451869865964558886563886324500502735533398951993442898519039]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 17020078944354395689038945501122819191385318978439915974319108600951121472918738190156304016156480452699744697227013065044984424751200098351515674857671063780211177164439107843286841403353919051212135771544948353820059805171134543884467651463347946148241543203023703627973319819968231392493803811208253328075847415257736868733438677426273124177195873953953009381396047860269615308701281892172338343767612272099580860755656507940830179442789792319900389627936416844087777890841593534988733582304726311318045769856635939289569269793978616495468330684518830793763166368032177819478490229782735962452276657644776335189370092063717044131606935564375317046874942495838562784165715521360522604531064687086107964548458722559452625755535011398300557014081895632436064450386108670995436049648993183510466461089519246288156463380047801475301467112699376245997002939886874445428945476891431142817350115898276334451168686670590380160260190390051523454525238213082850757318927503415443780176910164677398092188011175811847178018317080883024563702458549491788276940817169860960559109153676079979172760224825373324339220259375393294435638553406540120986909507850692256767429695056044509031435778068414423775353082412417864794245240516389966999107335853389534837502052045829342284260646404383900753766585402130123030277663769933259278203810545914709560330134536584860833168167356941878601783706517051564649193691904866400427834096560972690684271339360263296024291265742645029049302198141350035173191234864862331665213247818679921097011067765314147460242608298723099780751199260076401134105295948514751544190194034601419666246806705984870406013493661602075765474888562722336479641881450105406605246766152063113047052751214751199971862554372035404965771516808817753529126455778067475417582596302682705889405593841119044395115347322921729581155939058370047613607060370772831551458445982221785831005827343002019875592204408859659775871287465858607966013464158461081257163622823582851468798230382469754577653833035897468427883949981521309518545596919516399510428102363813571858305409636913178948887381397661343689071587585388842527104023070782896070259422520503276636785441225678487333705138722688218491698166829630817502431165669865275093616573731663900571785838934969217276788875751856455419319423611220552717114786151414811115530995017041575133710810167463088979265558352147472038535057313609998461794762876362466473387363437493978787270036594251986078436640756368882512886440249689650833852524271907005412341022688626550564257531676468332294281937113985201600262584244508230345011232345259406828025257501554013987806426723844472171304982026667934816588454265961034502518517246094812770812000604720714702407576271235047762847390080271357775749276311685340719267070895253752954226005924123550115572692874225258239057478109831200208902068926825496222495032769945267696707589688796124931603232408682376210597084528576580642159769169168526043307684734735739323801115473536849042046200976560712172989893318425868992945851197)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [422945496557077203506678646554320407207597792310579395733254087717,20528215263190548771623417768879144,212796772756637965832397938,51629088935206531550205489299971134233369579300506498827068635,422945898291716988915275276341435667046256684628945908100412777695,2525699946428766116524559082788,2179001770811017847712174941479,28383351367950200873482112281026252554407114191585184921284994689613997395,2337458098053444077306006513030,6302196416374713413621256427230899128431289938325928191379,2387020430027470696815352227220,291384329783294536016405910,51629088914248596911208924022113480261727717689834081933895063,3367314186239072009213235209624,70273874339370873889767893923388814289068385297899659889563477476930167899019578162723942270290404780,2337458099824367543776212198829,25962752060549764298607201159259566,2505855422015125207673240855983,23285474029140240649479316111664563,96247609995705983247218486007613880066112521786205086437348493291024824889264206900170169220165936568,3070244840157428127488770418105,769333376470162461665463958722977621617181711165334970,15603934657900435060938741973226448859605188260524901805674864863761350633181041436092,217627899927345770741671360,1904777180582647476475338442982663382038412893695044142150725649262107018761905609,769333376470162461665463958722977621617181711165334986,290168762036732729633908171,528258591670136588853538537273598901028037647288976080933011891674,1904777181686980884265800191377337699952524147364591715522811103208730231391430117,3050406367162404153156858848742,769333376470162461665463958722977621617181711165335015,290168762036732729633908200,2248855059668559393454471633003997666289129,70273907763064634406103693370516856457559365599918501970566475971465620601505323851253255706542122493,19797969288089567157960726309643775]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 506448990453451601539070099950755435206665378989081606600597379695649517336311299583371342465529759261314828809598939166639009877522397409430649974923839408003594745327632564231453230232898881600324880991960159268019968548707838907095894635782293949334347291660064749223518371480701894961298200722831936884636137495911483941279210940142347628868938229271201229029616458207580606874519946441608465516576619472912672570648990648603582809422900139263115967871958518857121502459880238271981918821072789855955243021210250563736155136812458351593883000737912100559677121595023428574293419904824539484617402656433771213677455486507422746354512851553230812415491263635642991913870957099489799107762345088367699735804334834841874751474148232678874216794849999488679955098707578753064732912130139408111449388414577810484229076488510472772001965712229017270423548816233595935280146622884082296712841212495562684311797988249270798953422658360509152982501458743121654539383681987423830470002002950669589929126011284788452753529128480354185526049758085102159405418798036975691879651621163534240558613882850677310896499661357317830354936093135761682710955982319582715039376249390642559527128252025812773105684166556625320570982165028910597123350988556547331356594892581091676702145546988888672858367122649676600224629581518928743438834024151515319259081631939561165773005170382878361017240174947647640496335291653320291667830637261244613944809852381598115853634421457279810208036180228196379828542012073207305866696843252922118703588263129099823346426528924954323604418579645488728159643207363185527972086649928178271276271263674344576456581104018097359184435317017591571727531890867155762267758911224876730863427071008452606168016926610720808882587154183761759571326107214743897535317672910132190372775240752877225812777458687216001104829374221188039743818538242387221043900125405063806933152618731761431699627903484385894629260237704470147381628573948542727012358324767714283612471759460524586058410330455906371108754781595286723200517910247144859083576582784311612853622384242422643475190613327103870322445653572311369261170307399353290625753931012384786698802844373072364901852107871423752362830022535160483526899015426845697414438340928375581171275122545743764745654483029492871371277389761462905610690203023740699676318951571144908010163384118869786861156934317605004661146301527579716862675991564279352422583297482895266385546928987992503330431761375099930267246979686532564585553485195045740968601223560559632317028270429938543289374996556465951637786797242430297452416108167405546496681572477539916743149667370266720034057576893107354910187139359691025627542397705247635575456012221429717339886242122398483913638531081822667470809526921197603716137460318505595853583345155763017893726276442874885536190022871842781308172732798730389822852740718208637487657780092414493988564589703334148965896)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1267796895158452968055236765318,275661946304400851691808391,3050406367162458202950262367886,3723878398533872686337485448848,3464669120166117503084083475861713585598868038367796622637860045072017,3109815400085126236027799545490,374793864827864733374981780,45749042318667342390934,3464669120166117503084083475888936174952543115444866591232401501988503,3783299521305122741461758977689,2466271568626570575566047323803,187009140372638319641438998021980830235293498289656057694971182648030702761379031853180572,25962128096456822802554302876919456,307088411101245885639861921,187009140372638319641438998021980830223315395397969538078683518950800489102608934572795742,232516304045696487734764311167211583264277504436100376198555253630637469640546,28383337897851501604671601796585559745625210066129095511147854513592117093,84414172786542092575845192902076442470,3723878398533530359980925167559,6302379018582069248632577831813471882023873114581320902604,28382569432400834585264811833367236788270512881561822048838474737712834509,1904769039061800980120299129550122323608412562254002279750194759585760403319465937,1109328481019049873395005073362,3783299521305104727055732287444,28382569432400834585264811834080866087782887200815765558876351890322499541,28382569432400834585264811834080822527651669326833589238612915520050178006,78947133620639271999412501728281448812428011017645267800434647,78143664598509776861641520682110867511166909520753871382783960,80554071664898262274954463820622611414950214011428060635736025,1904721992009544801669033053746637231735578870633591225922711816347164810106054618,81960142453624878766053680651421534792106075930945033036146651,79549735387236393352740737512909790888322771440270843783194588,81357540687027757412725444866793598816160249808276485722908637,78143664598509776861641520682111273611115843820710900052305886,78947133620639271999412501728281854912376945317602296469956575,82161009709157252550496425912963774017472417005210853471037408,79750602642768767137183482774452030113689112514536664218085345,127823729119577628797114085883497760392375525932791425221009855038335406376279852863137762,290413231359889422170259375659781078898565036214169901141374298658668831516643,290413231359889422170259375659781257304526624459125318030179042219080909268964,25317308723808541500220907006347727386125704342364927256971137132150117710770936686565,1904721992009544801669033029226708577881368025934887805816683015996683016837736422,28382569432400834585264811834259293827442939644563371387759197571556452327,673062991537416212893666721079002157626105401133161547007950792680,370025925411778009753841144596546036044197635655753463999374390495947996211178,1904721992009544801669032882068218692005002839407589194203609190094726305767696364,232510008790227636922489386442219399466211695397773726671684115779612938807277,127823729119577628797114107276262454300530470602089730214023836571539514964485256543086574,422933242207778015513193783677851981038839362703953412177412794351,28382569432400834585264811834259359169633567864626451947181875263648770032,1904721992009544801669033053752623542441933793844892832324550280684665299703900145,1531978877932653114502668271796067764879164072608795639737884946587715687657823396634523019253,1279412778944826854577843076090730560545744642627553220668920445790047352749923183874759862262,1904721992009544801669033053746633941840220966734120658456667739985215393544480759,2387033736918908172859996252152,268409573870058940658460666,388084079742191779422971899,290163449374439498061228028,37340209683285479630847]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 77497588961952437550723142181130146752376511303214426006418519383846854159537020677056239687774656059852774287597069597844639084080652838098134289589970380750257061665434780688020818602938924090482733389998887526497449803488953686788456085248420864165142059273209877743267798324719733731785836350285761707356481822677012076336713277736104857099695064548137644432287437847908161597096458156546833579893346592874349966844234794718974496674008141194930090410412547865475298090519705312500240278196096362817012033920614594228407509937891616818395041234998684271741186416869248609264285467291554965330009562939137611390529506124267714597654160779477824688058515887274615539442459532931969493947634631650499479040530902352172557757465335865613725558854673769515736853943719295207196194205718286482048227898778050946593204360431086142534343218211468820307890085612120201391499226431723794859884869264422878757135082913897628608426406425705639553135160162667504434995607235838395607752761058826266697101794907961829505422262034324143138850398635631589661222812785394346668099071467445528299679091413450395513793108111717889506314181581759360651647649254215052482037854307102251071552876995010514332697390286023572376312603119734162495356736118381759801623881071225838326562267139251019150007680653647738051602693461022666731312443385347820435508733051823777772382114368159208837987844513659117801968304772057087863676282952166500480495815511815947649812397950852885941827617982704825110127167837891512037389641631633773762931425508532366417637918500044323611453925487737092785158320281852744288380628146853595078958502083805313030065016766410278409260029645538311130291018999410683512093342924421163525134186262374728678560409514815559723626849190625677969052038244363055188439156024627305480112019482810376403528271954261892948994838098929820708474584566177310018188226030149272641941995939234576645387647356221571566548821754707653028608207497942460782207825336526212150244987983593480129550065769381082471535087617530315193685306744667039237256389565798783779198164677024131707438985345124661626625579150307018818983355278192124291347856554195584437352052400961251120798945785791450251291030472192300510004025489755237891690995451161762503994640785684332932725202611867549357699520295150895520505921454519462314471541599455272636467069901162517614423271924089635988407971942416754886195284863746596108164487657247332482005530570587350524990393581356275947550102936266504884139496054933678476623453482598469054849004725158871079345556917865396350774106547403107959492234005111279546215441700859947357005756440254399306900537562187259673723005315078039777491572843278561407227573477606779709987982447205155728223829286138930190802440138045069970211469563347519631650758041019484950157380155719253262570233579353151710185309195317267705694445134071254762097280201210695021066085494503450735110633708505452226913107807660854685673669884492246201293644830409996046774574616853372909641828086852847254936707916437232510336869670883822262017772006695271809674162092857176612913380676327678979968994496)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [422933242207778015513193849012731449574433521137065822290825226242,232510008790227636922489383445775622992385763092740030287531672239851360692228,56377825827973983315973,3464738233366246603891255291426980128544273862998154253248788597057544,1802649865276115912289163094025,2337458099824367543779434047499,85080896392745624008163101531878467606,232510008790227636922489365486843102051391948169802388657419726159891428223001,84415795567515961177601501204367517722,28383297429953503834135327287687709098190597412520288782781709436776130587,253900693147267739824007196,3723877189608089100496201885725,224887062078755809370220574,85080896283817785163665322033730824223,2179001770811053883106263672864,769333376291756500077218973610041330224387544459814945,372361697218184384223160354,154185806769592401259183769642884363230767055908796666119611610513610566064166001241630761,232516965885359746094191101280688132532177127192897516374915757260840023402551,28383405207203767203552067347013397615885813126130644359902913698506745915,4040782583748739252703300102205,2379065191300214146418764805383971221995072018011641463791328887548607402321586245,213351479115639299944514897552012355659,1715108210177338258720696478599544577173590,1682441102953482770619957652218176937109598,26861305789239030294630,26861197702846362593384,13827638161251022980858019092080544924147722345,85080734143412214383964900943617304683,28383162628572855227892834572643532384091571399818310288009095186220361836,232510008790227636922489338546252625765151110178380311384769283546822320728173,295012731672674566858254446,169496854308711203362305849452667938927,28383418776037962730021948361938089638185059156781026362288520884038969460,1531978877932653114502668271796066961287524338719925535419820012220020901927199804846965467255,5575817906910601542046142820508365289637423224,45939749326537067706881581883527125617629666189423958963029536263687579781,2525662462938605010069550999702,268409573870074366037436567,9991746630297145963135248026884663756736440476,308310915688428876219197597,31436620943808122169504,302264663042668083249227937,6302196416374713413621256427112000064556021679815050700962,36601619005720290306213,308310915688310128426199207,1388508925008278467346330362501498391308458,28382569432400834585264816584808757288225606185695114988646341975411468470,301057360662522765765617847,538820583354279380921662961180010948271576405371267263,28382569432400834585264811833277924903161108078233858295816100871162439873,28382569432400834585264811833277924903161108078233858295852136265251170498,8578105253458574828388014549021861884461097382415640717833644489522477832035089311803041195960519,20689909974073507089612619948697807,277154422952952317414041030264829389013,308312833789489383155116314,2228560484125450226187356776778,28382569445565272900999063255876930694240627575224626788334895798812977488,304685907621590061551495506,304675872592813963555416404,3464738239995111259693929977074598672274725463551005774383851588856149,232516304018746415701772974379022374316133777947354168118527461848318754466135,4040771704006748634177770760536,3464741532411204006026189741857564217994439298984919848986457578711391,28382569432400834585264817681202665030115412544425277064096628606858733925,422944692965566178951841790735038870610804482623243890719813052776,232516855457406678511412134188969631163848133289174127248377278572630075812206,153191160296772827974873005145586385210046185389614106712713109705589217040347971507661170,3138925056691776361735027753689613995559418578805827119484,67798417171256920748978227516539087230,307089591692866605198649727,28558900523671824005078462306888066,14605068239851836117954946819598723,15603482558542191015272718776341504032305734653935396991585831662897904883869723863453,10385851615274890025139938101012921,3138931044100125487893367404670953082552917337849596258754,526859289203391141149380447996189729151819044812237253,6302340107562476950673283576908474763372381263370724354504,259945322245334287285594569,270825949499359412725262794,252571494337902819915676777259990657484,27451998048306876819918,51627593042941652284369002424010924955414409734597302686099919,4107678717906168273,275662536672268804435388882,33059159596418252712403,257527470606111626542819796,1257898209219372878658545166805,2387033727768998828933336574422,28383270488110199274413222977025918690953598595464409424321256983729842648,2337507670653596726175056701913,17201434550195303089539067218012638,3090491787574284851101184937298306565689172893355093659298234513201905470919616991,3464749760737459634185895654474458050917545513925349513777170739407328,287133369458513521128449748148562962915,25317308774468684901853592148818600392808356239113859644122889504050687317621049960933,2387033736476961006795447577062,3783299521305122723869572934120,422933242207778015513193783677852224427754606523998499544428227049,12750704599530864707409788476971310252201530821863209268419267684220082688663073877608166432123377,114019022134567955132745066601729846307509201204004037762376748980769662995770652958694563958401149429,28382569432400834585264815122905668437442008348200397533552175578978855414,9342814253794906134891663837504775531083794387887055350271]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 6527556290410754525222795526311840199379880705825216831902140598588359940037103373219706283676546704474727564484398308871688745307151660275400970438362982136826610933340276521423226871910390145751531376294942766465328677774396216302411577440748586080901505154365248227887391313027358218494612627736266674389540396322167425027507888795943657546803979853999615478913622268821147596343583541186361579542667803858658944827352315813643168013792010082230049494239780379739914348774493642209496684052107708390841881260974581408361422433829602941765880294929281486295155264103851418787215761260973706924529974489277407022517943262087853176126206823317876540087558623183347995750291220838526327508865576587325820115807611781092912372781790365131157479113052235776556261277682360792593113597965343723640550094096714377444454960632893390071078718180613820274693260610032608166809685270275441973402535438850861989515137973323804891737527025893680802441361579069085522129602140898321275878568266473964535394048147138048118323281129198312736993169720949193032385858416861486275933917761475577694929849175543023951120622845488865211701314294085975668745753073712260930002839634534677451526768806137375676471958932445928235183991829492109277644165103354944741329016083760758132241287616434131558029776512500665989996527393862788851562602752445866450757244531365218320212104713067141188200211763803373548761207597217135073073340975575924919989022319198623395881029422632315494539655079634106152046984787844333644965074362102768268843558232898344328716965417045116895572242195275418764312664563694903949559007356788626825061761419340272834193366605436048455998949933001619612045846302117572228633717425327730543783328254563462521345317598524284792066781331539999562214717029394870798385632334332817294915538129825590813777514150826823778772586969997904728986927810689735025360421972386091674046443398423882623455858241413129076926114990301737616400241409580178585333979546135386478613679949318915279416221536414234015278649646509998058503800452544239860221331024957240864504799902063221860863776566868409151609162086977754296061041503792303153381083268058136734658895357247066195984905091619002518324709032959434139455946960734197074290401549166472479294511937630452685378161833698794148770204856386608570808300255362653504907917039113007412325918324354777036589999841297171365950959022219410915294558094236909396970743880136036539149521022390820066815744791260911559966156255535816190684297232815907556925580886028971285831176337561965219755569943013028866496633341816311273964320806809864717217481813993648803814646852126032032975611634702442848720954858455192725886409082771786226577861796754776703387013508853498755550485084941943987161795341005380745310525800362716082229256115227549916010716733224827401113603760406670872025788215587260658067661672641569170512678538296903090756122936647053822011469341867688687581949899358744055975253304133755338788019911091115094881613622877298709981917905210193335079096980405552646890579343231299514050595393500322489799078637430934069612405554072707409297757721053298236739905854851167858853164836479995067884048330207181225183140031230697046367687419776261391337972850105154310637102)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [153191160296772827974873005147394190641551366767309776576397331291498274211882668545747460,90623093402726339833058907257743038218361736309257,224885735786915266647894539,422933242207778015513193783676522753023247406497829626063145445900,291385805829104797376522769,2387020429880185005392179800594,575666898832037027792114726182286006580761946609043294454078927581324521781230862437707272098863953750575,4715863235232047331673002865543428349751186527762676772424563075111065879254931306482477332570283540423584319,1904721992009544801669033053752625004389820174224128683355953299575888793683569227,1047131988947579935105959022952967655475298573235783432126625352941709064509652401772978547294,18256278296236598025810060658616929,15603482558542191015272718776194363509758154706493889795608284374537839192145276381804,102809362170055019020335992689077347368059396447887706509587418359788375332933901383909515388801723019,3464772798805328623659340497796058188509937315470524830896495621614235,5910015262789388977668317624396251103765808896110203251375,3464749760737189849112150655195111291206934915211472350773712445024958,232516856266313684237293254474758183908925578834205454527637430658828076362435,2466271567593498765285663091396,51628990840521753702444918942667635558311880082602497850780357,422945697007493949495692138491561962884582034637196516022553979592,2337507665930563710560560655053,2304958254188331781347679374999367798812589317383388072854554263292222799442291406,374793864665728548914571984,1904759990706105242359211457165467688953925407839504010164643919309880406364695252,2387033736033464457321937742549,16530282385046878005976,4716004353915147459871917456693056575815746959199443209742901901058254577062645162996928583776684951077169930,1904721992009544801669837282982338525687674861498229036875962292236980988427938578,422945898291588266061905845843775356343993648084078271642736044822,37635303532075701676837,10313859557698835181105622330791738242820927305720488753982821305318925126859930074793370594781990,15603897606241130527575827737666273122109386843154429680320243923538789580454667529150,127827493559315732653776014508511047453153366206135161754215644248598758758155802765110215,154188903379843523720020898415400690547255071648359302685895716768193026971513369326988247,169495718384799617595987593078796200920,1236260128716436345514581441159290972972379443826338780,8578361952818326610416857172548946009884204737116685717442390915683251535353855525001121462791155,127827129190327341281901180826962109416320097019121087941183438221629764333176420870433786,12583345765460558534043280696671843169666455332650617804811826638566360568951486759149052599938047]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 655587618679730399506869530125773574459062672701150079122727654689839024827949407429843565968304500504930621204117608119653702502739672894946024078279999925960255531976834166095044677679935084144309538163059926704569057382146283424142800451902136994950871024950916869060452054159998358924042635888217531624779819439714231576261155662839008649737895808497199544195930048586962614737711177989254847121564692376117925736951213628344433047522991448963214701281097806249352888823448208786786266234066800365340456628224553013100608721650423126356590027258745895682809159784761052732670964660429157829715443037123572734781197267174082103866979133923420267792827874590642152963656653414972718959613163372856268963261268611625852795376092590493749422191159473451333523048900950517318661794417022768200613171064368490287298388990080672679379924387156811760375149241768290170264245640384119600978142178279727363568061583888154331232132489474353428754622028522274305294672277747290257448748495861016730353462587695184933425325694945712439349782520467072738913379648535665616473913779333524739999326480773633833316850292389342357544487317710934983907831796507147757926114567831006535427176693159230569779432062466091314413659123501752173638362125887470704679133903806195215030353933995866319856958797365092735899037676757198083519001459000283594676927249479001138058458994014000488590045338014824883924326691356067702702871729250738675928163359865054437832840571673588536434424789403074572489654041679700260003293135275794016382137950496617113036161236023889455499030479243669763185363972288125198536328577905639966976302840418048628953047544366936571017687119321624470729005857828948201722825035278495218647745843479912719635828688121046827251115358935335420007364011382974677586884541170870978921500835035599268429564381497643656095935807813362364441672950634751489743825534171448571835238294064756308393933413408625190213360050076642026685816497540150805231418387165066197273292893075485160886201657368056227173387077550611579966107694875701725590972316480876754854051103500950017294580298055290224292118328542678924678541274184772036056796024401302711067605995039923593645282598989196591205523929383111830346785442367525897795709580396367040236208478228055168589813507359307257902030679001996688479994846279435363891096606488433695979888168016851697756604102141970624787155934479610823470972130083053711858594502676415289216017149400566501957512166199583921716403416009853328892500901010467761964090129280300640396911378978482612093616185877158937758464009747342594962988818512471170590697177395301127101446224481570791748599355058232939147497708272551227654217469647200332581036527945443285255976829829547824701359651930488623433794280242402058005575339125962116792572723780467557175516088323133787781863748077486877664358455122558057285433383455635080377074809300970735607417696176496002580420016547644268830602988390136496153422)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [8578361946847776322138199906532465176295826867515333345710706575946216153573501280798679957285931,5068866587834828849537828976419776972106374961372159781701005065497668,70273941117487729649665892193873561390911987984389727809260016983170012009058551816885265677059140715,8578361953812973164735062042024122446580412005024469435625092941975363657037718091049626684927101,3464772800211963370742072543490284371338040319075527394693949808487584,2248670961509706490331322045985120718826669,232516193482892669545551021648256613502064708370748600467398506499513225882852,3853517474600563972038534602753409625931113554623526851693132207424589360067372313610541500758579188384885083937742826763,3464761279268453570429248719634578474618237984078192494410879275937147,232516193482892669545551021648256613502064708208449698669659550540573929942511,51629137960093676827775321343982241987993507481558227476590064,95651932065285539372573042972330425088063266483134651633780678720837567536919391579964931253493232000702862118947651384937694502710049811967]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 505991865286813139037608775528616389021288953012138569533102713372365178623949967525867044180792310550226747179889937509936942354106279278738108313366246529300761193503072887638115149425697232896015671192501369268710256068637108628128122316531144314212673394152718031251188904172705251594027027939877159133030571167217554250586607354982606788274063421746066447829128049103091749348780437734628242500653932447443612290463672125908410276940895017047563998990314149385670254906380494981871584725158334909253590194719245544938543190758848902986557360743417204949006099620312090773103576850735740899935944079714442847059310941704214956966051238174281350553826243885250110132166013137917380544027962970833015023706191916986986220932550624612380447412418612702695876811326486547810581949990121055507402259655874703925024036945151981212662806313758673492886045945658607941476216613058926205523080529034138772632031901260106126212549165524119115960491791184272429901097103742832000789708150191106839374406029992908313425365066627174251785577895173229312209087576055352457090133473380482502916193187509295603268638608536863882344725647542973687927036649711361185946806174160603878397487040118231779014542640883292325571795131071378402726006218832621106637813165902962329454802906899363820755064161240300500814246453739505757276732698458943210228788051837290458455591283531503566719845169973011327692553730404055634401628314694376230811708117266006457136143961975969763003763479295138024409517754978446547157574391012448963355792068401492081568199803984400663376960481300715456933859730706828715810095074616661075740620775992237658376817771867900942429211780848380416530420830375199904616682263967799832661317554462962255423577513181712077584725217964179781796544097835931060040748341647302112709066368984281318552867160764717151496118389625131566918441615980994094256300236727188846233514967049247922938799070677335570035604323380817680250217777070798643965835481437008546177614430537248883024625687034332357123219534412944275664133121968329603257188478551399972804507857289159262374864063498524814147188748354494657378248036585577178567342189458582715252603525554789965568590014500572575919882663611818826291253502171054432166116449365200110956196484554220355985277710317722220731317076785647388141988700671208435122089620121792727663315604316984135985881401074222149514963934629844098609358592467859193058963720134704843142424546995281320867459114837552413276065458400044966570044098344007793445719728380301417932909795388617104408677213725218295627451867904483065818724689133378168010388784944888067686886386458615988098693830961384067019942957873020406038283144207480870040511263336663702868300154351302570756005506866618324650703891321116210595634597939665085161229371168242595207987756)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [377257298287876568737937614416297188194479112958385455247935422189456228298322,18700092809664651852401489886156517412298750826087618318510457356528146609106508262995,769333374909110297768320338834826797320189131089030740,769333376514763952062525205025398512950871159519620693,769333375979546067297790249628541274407310483376090710,769333376247155009680157727326969893679090821447855703,6302379012005311880643514699896876836321435860029349867096,36749967916137334845017,36750166096499361033818,308307963849053923833491035,305890997725591199973977692,372358007833314454061362781,301054999191141112865402462,461828407164722774384029279,285334092911086967051562592,305890554174958949322239585,454574852247034997724982882,291385805793076000358280803,422943086076585732012307433758496962146475192127458673718893784676,1267796893239991584389442711141,422933242330383646920851605370455177948479767397761297498284273254,3464669120166117503084083475752836522005677841987527105571102873267815,3464762926983629708073564626045764568273467083573715999307593780866664,51627593042941652284325421022061944528129091899623988348104297,2228549596708515042955090210410,10304672454427731124352693495115371,10142403258357445366362873000668780,10304702149267915897954249730961005,45169180348117432831279436596258039255166311562874905258296605313801072238,10385831768339709429784969992777327,10304464451482189035130752357805681,10142413177598518121249085675253362,3464669120166117503084084055762787754910352317589588016325316774669939,85080895838114635157125884663571361397,66506130614249290321850681180973547257814326455926,206705258046713362281417404018794933879,28382569432400834585264817681113391247991039823587396871141341854280396409,71786750255154611560057517348058443386,84415795567515961472821514555293183611,137754380133644461339352569591962416345732710379133,65773996975153634300358140117807177537904312856190,1257893376467573485131124584095,769311085983241383498688528700195320380362742679514784,51628990840523947605210506496652067503432410596743365671562914,37635591797640520969891,1257898211580556124493024374437,1257893374253964196285978586791,3464762926782394614695247421968612590593348401221853878711714164551337,1257893372925798622978890542763,422943085855843516038903894282757776076630580186658654794116542125,10385831803403871311273408169553583,10304702135972683325216325318258353,25557103904743619926763001089076915,232510008790227636922489383450525547849853421510312320443616451683903728725685,232510008790227636922489386442219667260276325757912260852157872423268809649849,2786653345415567154309734672635508033980658581822656662440896643701881614318644923,8118424147247227822468564654867767109442514627,156201571880732411681644672838252244805,26861702297321798938485,6302328118864099899480315965761539620639739408563964260214,3763488853160777663870545047417,232516304018754635791735497918772196318068253914160707609029311354355722792826,232516304018746416304742539905951540970375565861806218268422081906190132227963,209397914170020928456648417511341068389428957008515575336310844759981507526094770248298366,212686865177167964631703080961106030463,3464738238991412548071201027628344302327847509548278630356449897000835,28383216540236858839156955431960227346815263358614572063126416301269233542,204721720537254611423800292325132119944,20852704107498286742609279648051082,2416735833167861145132461109183,51629113308450475752533955595462351861325627431856170153062374,4468072241212076008,81121816020803975778069534929643003122013058084853,3437801333003920263903363134625366477941932030972794854323697999425535]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2204153571059746891870875446952427597181316786368313089689754502178207771739927574611506825248635667521319080183872670135634126702756360526409709398113597865180021594562049758655246946188798594313992513922763903849942793674979819783944846668567690852461567709345811053347472809941102560408558644014836271734669712334918269881874392605243669701096760459582702968420210682388622290243782905684304446582740611279456285173250885296467838502600378580010076911391493223967566648062887009190971940666673537482568069890658673110699386119451640285942586508566034934003371969712036339328579075898101277628408598231685547532386044273646668779165221403064933952162258864446457987215873233190267404492353088390632125650044799639318017199826365145116137966067949423113521828195070534972605245149528723510576075029567874338863496394226168786474337601096963338091472521401509025974616327793569553245353904608599507788934462591437368919451870074195494518994579197942892541325658170252198659388563883661089280561105349400920865252264654290571076186086421665457840710084722871978194359176591047165760376702118995436207796216680123721345802586710509732343848852917450309359025427610703018609443335109124143322447325828032716872597055769750816093156807881852086763498493217132681289974121409099961717423170034066825804406356312128856285221771145612812856889077513809128593237058573924564392520468209080670560044219731041132187040713385926001804676610094634486312475695331418431227581592307676750871515616959373109601195540266040899364926095075753272759874825066775714058958688613379010198455163884903563104136725244728190712500366997015525056858493656124082889142745168152043516076564842445204329302838523389057132601287604211622064164507957577642998678448292726540724411680168995969547435006743528713714177004984099501117057157592134472371606709517678933761460200799940357999409836088532394717105581918073155122896207251801549844465052637651686150421935016657424920725736893615761646794455489110942729406756967458782567479370404200423481368956122110369166534517907697209717909175510088293235988295320875508151309207022791122830985676423454753318637827813196622609990088668996756343699587430600249345040545344381636595975735249078758369300665507108603560747349917685512753923107709998645761127052360261529765284615714120849562548838266847060727900035151453369501572226723511392685468215923741048841310408865421608393547994922723787647637698428174006469520560222725862855731758378504227978617601762035187119637783828297875098139073238529892134747536982240569220753377542875478666590986433683512310679472139248538448050585561547083677759676884849742101678442807001767700693692225406600205061667326482382268715639921474730814234346322426107097113067222446589198083243278542669659059887839986735528113595343964360075184670454564636362754813083303026143960345547267744711289132649251907978004863899752282001565183878754678583672390743995853152067465291393984093837057715385179729297064953784707658511067971938923896882801194288242525416960154242681056628217723343468106148633682290282453297556578371517)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [36601619258610112311389,290163449374439498061230174,270826245295851111630811233,307094018911444295491432546,2416724951802412765802888605797,51628622945798916973485427357603018476822098826104718845325428,422944692573199430004522183968478333246397403747693736728341033079,290169057184637907912798331,769311085983241383499094196753719499593500491800424607,3464738235776898899502583774988873274810263754804896331232141320171683,307102579281661762995990696,25962128096456822802554303682228486,150905709053525359383355825625541112575934533087508,2248670961509864946656350574660313175961911,1383067065025964187909910856265319888892226,6302196417836304281160196418008366645854344363608015941997,291384920349360462299771246,422945294488327205969576130519987691093451015911117170617812824569,769333374329236476098183123197364992627370723892310522,769331549593311799345417189874841441290901932635107839]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 273534008363174532423276197184331768077516231535168150864781483136699567142066152834035035694340345421889945378473549573394049606318836109967031926797002182970730215003750953506424331544289047495526427531575198732839980558889308159127088205288102907130084895190185732920275358814826907956034097185956866126039826752561167693980933520145153353532280635520906488568434757879442104056759248346820221341071430583298508632829400348545013952389823195229924969069149095328717598019217114001687143307803405415178896117523258030862322421905975081362656565973340252225206873995434017350328839822617545845542866960949512595339548653176271901117630063265333742205547079697011824413251386086048356094250125484235083045368085771617609581933028771861719526206559324619193710862114657965793098166364235552844939467605519799517738234294135525008789431623895773555162904045797235387453263068813992260424077537925275861758446858722521725676935075673321944917620925078633425906650338356889206719112611226691553098837584256575192396761176014911497362391145231409054558958357500670203017122178657083249919729359089539652040989299843950610076220046947737033818128725704531258169808274021608946170428039513802208368887706661505487808409821589147837795005250233409616095384346659857448423882881050636539453017636739326242205061195475023149476216512486133636703898482290900370002000956325643335651910278701607734678194464686437531330274334553573151657442099992693140173784770746053663610412107232291464738332851130888608445202712823333167718529440971100995110387988898849480753704016217386612418522039339701889305448728208176573622348367741971735098520301198410754070808859229032214604712244256796774137178355987140138420523487130761350555123798119993222270110839870853418397711359998127913659638035623342556765641451332404012501788593205407736975407031121295173456325488649530749231181366524947071494278797185141423999359706289232390983895314662928569436109137251438851929890482108225980352828750490724302254047416494928538233867261532648869836598523003386991196081360290300059059031635676952827525938292536210593368079403027156413699495017742940093304913150274716077708217984382855758494324101726134596328184154511337266413308018077409675608104370770405753312203390441906297906667442254910486029419388528431713117831740878377952863726284811955848639845196044870763067998654120657549096690382367329860551819311087220265247727657885009787985642416067430179284534578574310497258032485517284343449790407384700373686673222185499129465079278921778993351617465259561097249540448541284512603648819836072793970192707543749657948159675893568396283884383984515414901184753922242474652732466207737972821743743186994380221653744801192836467864028983271407901180866722652707280637794281081595660796409077787616138251285621709775285539062213545303098437540076655024895937273454471862899980854212753319471131061906223848252899134069283478267719766777460)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [26861702259938403594788,28383418787563124280605816256643186086842325287220536372570796633986740785,1904721992009544801669033053734661320427206210028196042595286080747388573875122738,85080895838114635157125884663303549492,422943086051993958129991429824200988095879104078128216792842416702,93910044675688645446666772064662790562181874496063,6302331121520195093947964077521630355329429404582329758272,220049883060769195809976897,2416720116099134412852191736387,33797804220431612359238,224887064150427031392006727,28383351381112830746296635208426790705307073665312201060031798832325243466,36158483019121455379024,270826244305052601908146769,51627593042941652284352665546436284606393603578973303974933078,2525627403647438611418224439895,270830672514492581113639513,51628966188880014218071088809607536339410289993199928093225566,308303683483742931675689571,4129919095638926508367939777124,422945897654132980977957731771379015649940414643622986158227894885,2179031993956508213441542369894,10385831803403281015463050269536874,2505848168460459721477325632108,304684726615631593969070715,304675872952972190298813053,422945697718667662159742523833279173908849505967939172270444163710,276876482852898320895095423,2416739461273719648348331487872,3723878398533872699523302994561,25475944480814817207829395441791683,207956492793932798521291460,1350402616338675437877422097699664854397640,232515420487362719501274555388560103469202206363886548981675234481050679030473,51628794684087140883255265985580927853520175619919699143602890,1904778990496676931111096053382992458003057964110284818436951686667489644937261777,287133694214766172141049007438925542100,207399393065439571969809670196000582759126815755429777853056244099813822137476541680136928,270824769051853881242333922,2466271569954772120498770588387,3464769509604289084072393492904549525113436716761376518740104568943333,3464721778320673391830834187750044566891531506927880368785837878719225,295009337021345648611603194,696978713942564244240671073714558177653499,37634745028551598256893,227305653569562776970375934,6302322143150662974292185373951330622878496188411017474816,2545475545539379471267854168838,274495966981184685871136544758338827015,5709671415984737790900041144030294450558186260,383169562539985425053913739992918777233044778777981729,143573987109859426045422723119135863588,422943086052056827912682603256576325205980805568809923753945641765,232510008790227636922489386443680901103542598234857676610108000145679059202855,6302196416374713413623915289197526781937581391011011408681,3464730011468503306478029597962997018668810742829453623804210797916973,6302259276290975064629256818291251502722323828478267667247,310731571052487992084411184,310730685608772454025933617,631607277945756658586032111525663819477811,46408252830416905764208795625849718115499338052421,15603482558542191015272718776341504035595629859384155125995075873507639572900568314710,287759176754980183470486367,3464749760536592378653521870031712789374900188610074139554321634997088,2416734624242149623488997405548,769323143817775159777755687500015664705488694107485150,692809047034458263261222129533302228055050572481405714961054086142,139579071418691269235682817470037517211820790723583]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 4869914345059602804445484128147205861047764605318628024109582114386915393814545941498455465564364478156234113713209782846095438077334543796749594369934367308604130597073951531708847632264657469028194396235862367957848499360722828327410424866142861992057810167299537602018867310768337016007566860155932659546084060985413375513298871953373674217959650538028124564323206851487411286968086680756069240764894936027665085413175844531921225283443179648935772370945557505987631707220314621457433757761039062627135599480971951850740527832167831614547712768217007422356457065450535966674452920269919661521210210684022281523572537540619053077724596622296634152051520902421602809513128851031728253748563503336555682420291416594448138147794321569343614350334742781308685854069283716313997177604142627365406075840132205471109397181553368372458906243492762072998975807551105367595055602935478836002891111278774603103318567524392678751093729288130463609948652514396946295862283377915255971254015748453944565152220430207262873565723109346537920834336751462393255589019945389399798169966817445323709127910272560182615211704413314490366206710414670582778197722543666986076890872479124027184468216585267034685219149237367314361651687406101163029437834118700057791380858001339192528863627474511070361354369975449132009879162687928649010254895978324651515926525653772545445769506859013553690556646025196579930353516628443094039402240762638140645132329385258098639256790319168906191586974900649968357323500123944488643839425926471270042773698791693476802775818302050434873047048240538744495135457207453189971288929666417482946273919084544812618085478994210584815484303072427005149152822425800971440621540000065840875997896867336100811504383817407313150451640618707042380128897126839354657774742868175516956354193666603389819127473695677052535237052350980752579880858701441342522503096068209022832853052611851192154573159351933980608392256132879834973770902624890271019755069230019893472355463432405476100232007139146139762067579972046042720036430544112501436235721857620354532089224868064376132900797213476245906842723692568843670582345094129779751134396097256711914631910646458692604116843697657554061196871284300124919926471098132503024322151342558821874921839297115454056812927584265118710297307398086189319812655014210187689702722530257645048310775357278954939579542346445147870377235132954419032939306427393941989145396339140138098475743420284826487200337844041878287973053653621873641425686379737076763775649017254982394156779353816499594346804091069235290134917399836977200556224066530805169537030933373806143920683479480762700414366501677595023726042931820483885243381005765763703043029408735473203312929022642277212884255920383476785816435040456280753123744422278946235190444252213742073944345213403996179256028643182315962818452389304028440073457081494137638280728314849237056644291598738644163422263908047329034692402705320545702316418099456215221022846008565939080352051935589347976971857592039907511596947301017798759182178346525161607788103219707352766919516774771410434916772)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [25962752096817538851017276697523200,93911516579318256808808067321779255903707146269745,17039457217298220089941770164178667458045916210,383170293290847659277059396910801041054619024484414530,10385792145795528748373012304933955,104452971084218373341820089070209160003989955340016676044588844092674631858167499075971034862516843596,3464754692630718814968930338080937611673745057773950182883358602998861,232513984330926413636876558340663949351565933326651350296170795396162217063503,28383418772750168006416490466188970050638604092160301761161056653921268823,25317308723808541500220907006347727386126730350879265758780515988769272425099575899224,20852783340489862610536642754524326,1904721992009544801669032980174875359890549523166040578471071754979459254997693654,6302304181294603518974393010817714962522764791275356206443,6302367043037652986437985058158818547108935477331911554465,6302385001969772508573043945038042964794681009430999643582,51628475790307302509045746865505660700121763164408032433321424,70273907763054685269961208888349169540370264350027194337459689449472773703043082924295608866645882342,6917767502568917767956737520716591311952620567719209477890500698089994123479786056482221015682607949236319743]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1566501148076017453525424400726265851341229487738039156743280804277737628575707263968126838724641290171082223251134362015905012006775737117617089976180199519097284261618893913138661172529872252645229991961629179075102865603074897481662335085640630553277657976060536560907438938768107430106306962152232728934963931919270143158727482267687852727376107196819111005706109462155455240940909134213696157919412065147221000856945795110109569973278677110915040705484675038465370343022022489336636915884380236090773762604669242507185306959994226487857723361187604012822264806968947363724540375163487272954781140208398822391425200348955388566503485497031306296683021808492137513538027136588586435019818931292561652198430830445131103375614837785404166688661790525027091612031226256299402348608046510649695531677662566799514638540776084388594363358849627769553367692425625504726843527905827772528227900227690362343759822918886592520706252926525597372086006060968347982967759002683785341864025959268347666909613411989533242558439498125764132451212825875786311701693625404390423433059414397524951982909526057122503055816966292472629317953919302453369401503782305112786405879436312031572529487146382743043864388686408883751537862414015024045724155721564820412303611743025056992235505746607547686147185542009650937860726942447596186523154702083659799711165037389917559921744808195766955018366473323396996538618730783474137015075886503421192161490708573243649208999460952610794417392314952727464298532938857509313425797602007583897890757691402843986985892482517984565792689886979918186937423492513018992668309277672672961009833114389606081276481938076553760666151030072650615717854876474277608018068256657695130508392472433696759437379970951976871983648944002225071720261614244852254859106789683590545251801479735363394265742980461848780575413522650096052618688104094589804231747673269907387971221969526563012533508175966671158916015705019059457263093255473899737930890613873662037422316395800097573878998855288575728020963205302515046413525482702190729089242140777792975836594167672566925805664235956401110835571840033143095879993392626626503354561922503480817040197710782091728482776918319401058280270750410135170153335330151522430297786841882907244010258614155814539727294609482455420341336174333198883464151626001870552252645614800773758096237980900462681166243562921188338082565144013039518462774315550667498481054075108529823023246465767155676598822928318692862662496780514315670629140439788233272329209360607805394315895156930486664136881799007735836961101892876066977173525674474043560746847001515495853790317673737472145919442964887620466020166004019004697875439458004150628731589604078214251815380834002016783617995608788861470374574307061543450652488909906757208886976773162481681237133403510315322733177006410093372850202036407654286)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [769324239944030381873931689046407649674249711723525715,10304702164988673973479291074098774,308310915688428879440492158,1047131988947579935105958807271745800017336302643937336819145257954818562631978828698587707052,769311086206259727843374275686004139795977240482985721,769311086206259727843374275684790344035927151986652937,769311086250888442159422870750627456945885916282795914,33832327020622881016240913838126987,769327528322714376405497647337281261311043937571747794,6302340091485735932581366170426620303717400714392571787222,51628868189990458921138765484958700220051572624027932368877548,6302196418201679690492922066409806125120134407112554231805,1904773562521638048817740501884633083338931352703504180022608925071009257914415103]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 22129531474229418266467302539629311052964371018776297895139237429094977175236669646619195276016138447127335026321438999973848047330127735590014191358820124044141560242134393313503894006729438077174517724059937592114170530881305390374245431134891480860480308244405603594926051022181605504703905351291111689687602252959371318790705020387938357937733531292065764805345146907623183968355350923219307531867766310097711756938705284103080404495080172137221771206612601751600189511064470661764176378163733978732642450903355349989852782233712265759651165682682565831938542480703439095414350578325280001887031542253332844000909856041550705289595057119893512382426971154933545648231643873468936604959503509052063293012969661060325959750454541357542437741027807155515676691842519356388449997922485674523821107678667645559197072498427119145216726547149212170541035625349132445258333700566604387492236276289793406680565885483217951759319908263396750455406866005799602909516751801251308930154119353018311804508653819796863825753535570334796584599823303491923423852147360286891128538005219260522403731642124142334833409429822318653765231397436210698616457397445376175883782316907382666415799553039274136602389918997622773837908444679707386606844101548842406508341957590473517466504216762614126902153030496099394376846234639233190376620775929743872955893621424984434298822423786777637671171912420977195193009686883580134827177979028087201275645214086848003493804376854246404459394843084260930507401098373644944138583285183735337032598276887512100879859722881621297312930692051773117195874974179007045092091048825016807168786593299007174505527929164098590864528681819284400842820128484438691240337143105145504343214991138953038742845554839717701633717148619978969823667488054536576774142170276714731389539228592100957383228782958075832372348098940855282277244643099905043470282276270097093548047629802409538264309788574328729581222295865420658695460277886099560462402061154069976728895703682292521999251981554051290267133429104113402127121641130735815000675695344223524796590829544761868693770573213335590978020797717646937518857375244796531729642791712384070632810779405126999827007274580543679617189902649658540998918761481380176884802708575954027276352018550213048071773143085450559098817116499325548359743614039527035992300210402811235209062466706156777438207645624694624837289786916369250145339831523725508535125854260478541386791801457595338972583900508292231293081818710474044230101535605950616823661992555123579677824414406097790836004025218172661716878780573231320345557890936973866206712526221632961400541904614904614987067358999832730389168812569919026930764229733677503641354247714657962569700736209785691871622631628760424774624854426257755739705192820754676991913716043854964120481304516612160371082027853)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [93910044702912564434005648887303292517306294647118,93910044675688645446656868544348507519982681504238,28382569432400834585264816584407262206883993943916240554612918470788200944,769334107622394540690474277131177437635140142406875646,128624543996412602467306311173311089036213342517759]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 236959089927665081114679147672088111770954720675595771438672184859918889802793749511960296766750296596372866084408628874974414174531051295834500784275109117219745167195086728887814776217957902666870631290403827651454080126154617771662073114687185866564881087441709635603111625513552938798414988645148958084345513110683869827018671273144823273266750345034386671784390481860223915755548126944686298990163506740513611423018425320811415184218629844619051098293592700082189047881109238193010712284278742957207667538194986940361986820399470291555799657404599674991012920606361841822074407961270548270130666437425146891010707287241478678024840601282951131605465246121558961479813246826677847433451194664344458328619616350639646858105274283352641047339281193350482476583127963525039102613906106990050149873458071362605422471369880599054458929256838522494714596142530809277540465876434441539736727002004069546375625296654897857304620946779793858113595354074890399526066621914930262843869593543847842310732885306396950520363788326173055379265914529578993911340148149297421296365201670175770924904267732575172179046299358152725073384460050109560786444854622218750170116189827465842988383177274225697167374849330741735366182113858398275032248993619367799371042382621249570979897816696710905993329511155268430506188099240474474300641131302615720938824581925691560045884658658167987772685441153959825659072765256594268214694947643370754483547848796734043647250069201594543509004910268442441741460351019117089985106132748299085443424771623009124810136668252861541198165486111733650923359186485459827635822541839041440618647688865311111358363914693069197700132118073418038631091259068022891980573394433632380957784201078213306710188321840305755592037746360036929349898510862369031514879044927009085845139117257423805811504007260451481504020531383481074599930853564647598477504644875085570360058890638370073335146772548125024262710829285303845809119462955637285883398592251989764661730128838573790446040883346457288667161578161920840494944396887882187603949590818891324346783637032199922049272143810511887450729703312880675128465085851676617628222849352043896185059119969480222028026508946488371721036527092156449684681135563564579271035329211131957410247135529703796799331007684794135860665055796976198767964502905197527717105754613572194577870744058872125821572462550280569258119831725223213871297170600948032846593995917122750959887663118105035113557560557956261865409237926966027277923248632226593107540370300932678143499617937410244617690113796443190005643698178332827491562786655593075737680110757379903636242891046785207221276854718372939779272099453317346433725951194994530901509831720872330863065984871776717303684968111813624197498332553430052047875138527080)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [379621450331966111025314381,93912765622503182043187286329247048293321163455075,769328991831647451573045092130412936625092040181725820,93912765421052697756002253669247021176063681411710,11463628500450274102359389691866395770591951494,93910044713804923407773940065375776919235077651090,11463628500450274102356965198552577066563517079,93912765660614807138332394237145004325679203138364,23204334450932379989894637319306046,769327529973067529064739277811038792130444801160297279,51628671949736898718228949459492496913558268247493154958523200,51628671949736898718228950124512202427676113300625254004341569,51628671949736898718228950124512202419211123806128825282378562,51628647429808975882472939837971207459763401170120463476898627,51627593060901315377777153257278058791227606668131175222262596,51628671949734706376548194239509758758504664757494591870253893,769311085983241383498769737628441235849141175631264582,769324605319412490680673821860209280564620497159240519,769328991831647451573045092130412936625092040181726024,93912230203164609788768407132170005579561247750985,769328991831516783144147451760443000775838241188526922,769328991831680118680269502222905420587405489930025803,769327530240807139876004395879437347251478938225261388,93910624549510315583882387756799872508374463855437,93910044675688645446508293975427733961517407976270,93910044702912564434005647678377472902677119941455,769311086206259727843374265788528454611008187163523920,93911962594222227421270896827218889256308091173713,93912765687837396492007471314214972920220660054866,93910044675688645446508298812311604040751518104403,769311085983241383498769737621184139156591248349117268,769324605319412490680673821867466377257170424441387861,51627593060903142344048575751450116386658424405679035322252118,3464669120166117503084083475839949473606309472755830756698773424061271,51628622993689402625544454181301234322250292051380644768693080,79750602642768767137183482774452396594721086331808785378884441,78143664598509776861641520682111233992198883338025992543583066,9539021557435275495805849692640486756734241884857650264923,9735180986666109269675718112115726332237440492497151343452,51628794687083219239783622284972773699518535482503692652165981,51628794681080465257155617139866708887006634276338874491124574,769327529973138307797058833011439174048790608948280159,51628402314331517714530506233751240845784576912341139134397280,51628720989594937400509426722661045243557587513638079650118497,232510008790227636922489383450525949448409182853379859108481813476157594844002,3464669120166117503084083475861730203545280718330489671357323922258787,6302334120888045343556727724489166639405205490286565047140,51627593057908160024534353116132664764313623756648004732631909,51629015228738052900351566073993415537335468420862365062708070,3464669120166117503084083475861738179886910139724908684958725007784807,51628647429808245087025560070706899463131399923473040998185832,51628500349148803100231938263383209563209776467015048612854633,51628794681080465301784331455915333645265932800769339424029546,51629113455135185404427223033523568620178055113582736175315819,51628279630878437050681209721842180721992955462943652411915116,51628794588292649350892743066012422414108041770430079142509421,51628794684085314006208602356933173230547677675443409191746414,51627593042941652284390782489335947832177332710636464882629487,51628794681080465301757107536927965073600155992108872813034352,769334106998175128939136312461184570525067389921704817,769327162947305043679768096397937424058638509851065202,51629015375419839593533549812190995593489080770760232483994485,422933242207778015513193783674525584179549321089818923661848099702,51627593057908160024518016239044822062496625731595593015671671,51628671949736898941247293804015885540175555539118607014607736,6302343100352454827698171186577973524788873520805903121273,422933242207778015513193854463230927113080116893260255899086535546,51628794681080465034137272795343320268856107366640927273958267,1047131988947579935105958807253645249568005051564409267313677305849911844730845863257207192444,51628672060495340184425637389097393806402607514002324083489661,51628672060485108557872614633878946443059240332667358041914238,51628794684081293717039969460962034660325058926491467878022015,232510008790227636922489386442219399466211695560082524730869882903733956787072,3464669120166117503084083475888963428670132447608414219563925373238145,6302343098160202371701816809272445066788629376692829600642,6302322136938344357114920331738637626264496997486023719811,3464669120166117503084083475741934192280408700956281530250988875824004,28382569432400834585264817680934985286402794848361050619102064914503547781,3169277630613869799247730162634,25962128096456822802554303413795787,11463628500450274102356965198804824825991052286,1904721992009544801669033053746637231735567981596957300159968888271511082906205183]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 13677172991885657064666540637324417028611931742530219780704986994992092522807216227858379204388758171262288118881106435004631640202266999520411252946577262681722692547572480715419871990272944723624057471731963080765922364758251681398806374429445733414678845901013149113584890754700124501031079651310156213290453839147878155722625685437300860293907491179548057848939012371943913341571398944248457709324512209447569428353176872572087370609780006567868764660213168560853169437592765682026748125617269066189598699452984916810822949418929179250077425993033749336782176240560033274879114168792131852278987584475443182919465084252832821625546027257851670960903261869300596265042360809019009161279246000572706078028883112946321291046414549519333314048021514009672290395148377241888284899442907493209354348461565808430464730787084060401157720133332892522721120340319691445827142823700081042525322353016625687841598848334787425405791294459587754560094464886606423832803084606510683402291169897342506964105229260705139849925412628245192160564496094100157168544614900743233562022706601262208096563348962045603987986815135730205318237686844217203070596226136923186452961267230695192484657028081703447487886912575483510884391035408928712433031372309814765689695849842913000314890737809056098281079879223965711117628861074137834223733917750229061969756653460797429569205357315534334069403608365784817460157814749751486414043264398249647223989836645524967105424214976142583282066705337594325063379024336419813133316747365762170453193140607104732650942365455033096957261228701458561270063175808967741258950114552231423911712787414429997143939558589639854168721896479724552137536808166019101371095269130810596099165700349351710161027852923386977427616049748536724382637283651413043700184110803564788320438251795692757505522696312286495164063594120342968477195409838904234237806557235431967286975293158436777498279149858180617587192479028447522852466242636528118672611557447300218839682397173419883362241667088481619532016884921310814646220683055225966235141406953710177379188993027822231032809846478180962563443862410448831641332356195911645969780088904830253622196768909829211907060730056260158131455098431836308859156731700432105165059134116332194513844753826794064937181497055111746129612225972828571124204078614778718980974078899587521008220058316209571858176312632319499822120487880150281251919079104136837497287390567737673877978630287547109011802493248461455380895814886911682933759320489824298427673055914959644489030689680127446934907844675163095389017275897629885060498203373707101342604814665752412882011092835274304683737075814019883931072789141270265633220063476005956881243506338499067783985258378069649784220648239408650259059773019569014720671035965503092995056273643299634134576681770514125525307974979308502905635673151914426773756063235756596039253569909572185370591235579388789565227695926464056351177776651162563466054090556902669445108972353249300037064116412841908729866985479821237782604474775764218513208460434339069781575528232942617497751387324544268105734933626762611560504130552010482049103473024218146452580566548710772644705597035198466933037487958787729)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [28382569432400834585264817681113440271251916482399879528990010287047621633,25962752094399687247816815367076866,28382569432400834585264817681113440271248752396783894780287182398924274692,422933242207778015513193783671868832167903111845471878091758517253,3464669120166117503084083475839940167955485293721605696414341121850374,422933242207778015513193783674527612717640683570340412337377328135,23071097817172542261970279176583033653975870640574881484566000268098173587885227097096,9735180986666109269675718112115771068691430757073520213001,9710661058012255047941984559681370958047177257588024982539,1904721992009544801669032661370899683123462287240155737909840138679325172907457551,4327494373319885465059569115337447507657951056790181560200861165337617,5621571813343116175203585839514392438448525558903727290969763851058195,422933242207778015513193783674527612717640683275138444165111757845,3464669120166117503084083877307818860581397222205970229849014328278039,1904721992009544801669032980147934769101884057529871665316755022397332982367140889,422933242207778015513193783674528586411976335120418289034684840986,422933242207778015513193870799442995180943176354809901061648464924,51627593042941652284325421687406119016641491535918102977231901,3464669120166117503084084144916767224555995507991926832674802157009951,422933242207778015513193832679177350363745591862849194347582340129,422933242207778015513193783677851981038834526410379143302008323106,3464669120166117503084084189589037016522286504326708387979406351514660,28382569432400834585264817315738030938523022826055644644322633593127484454,232510008790227636922489386444412231975728717276485255537221285002438352288808,3464669120166117503084084189567258945039356344976440876531343204269097,377257298287876568737937614416297188194494401676515122817756298977124371184687,422933242207778015513193854457248184058718758281612555565243808819,6302340091485512914237020591926796977206184245961810033716,51629137966067929922767267762644272690607480667935234564865077,28382569432400834585264817315738030938526511450029911334656931526440107062,3464669120166117503084083475839956120638853092153991812696568478055479,3464669120166117503084083475861734192446351321555921942334513141922872,208713946784002256839533280177427561530,769318393937453834343271376931610070492759061666511932,422933242207778015513193865352266668771277833102203575555165502533,10304424798714567733427097402391627,51627593042941652284325413046450531374908130639951601113283661,422939670891748262935991150533329771246921484164132029058644229201,2179031993513732310275813948498,51628794687066775963662995492828972251252914841296283695889498,1904721992009544801669033053752620253394156662631246601198061060853558409922624649,153688483533182614617028387396143981095074719349258499430192728415386922539493558444145842,270826244899466171747712267,85080733578840223795401728937759358335,3050435382119944671604285521293,1047162825538079197583496461820473352203590430038015382666040422335888634823936344216120212884,422943085978449144156799999177205444963956344895020381296710172131,6302367047787533280539500554823453845571232403473472732645,270826244899602522196098534,2069065681616099900749224159437003714870759,6302343089391192547716399300050344532971668561161457286632,51628990855475472634179588545113733918644131856390761353625077,15603905021461503936207893079241229147727412317874895215131163702468636458568194702840,15603912432156761708832129334969951642408027898982530505407515335702690610277514526207]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 4420226644603831536788400458896998056339891274818616830388565528949358839924026347531395787248837952624373288559360809004437517504811481067696652430996072723427651507223587385700859743645496521712492073251510670595618517063144706081862108769114789525022937128218627479720413303632975558875972263790889567963135598968248071021531004464026706574484194217654210829615769720044098416966388815827319223752818086728598690884746795615908004463741617592640884509748495242960504700062495650643457409136931939781512128744884384978187467856200004371348315918637383892331923131644305089318175521757194320136050343909436773829481779936961032759748036635665705709374714238324598917583333890463310062851480482107941642570719321603709482443962993097102716302609556199617925144871327940232222112710574367493785562654126599492775078052176938969066939933439093221105281404434074528263156735380744558738995199107985873442202277501013072362786970183207527984621518040334794152588018234338858928638133943801455698157654739486805498323695742440538692250706419846021978837315873608480657917986898416457358774124605384990714501540748944791952877359106468564639935879770606618367221130781439291924358459805655384703645114658581115035953077135621330166341872304524891442942090189470399984775263186765182688103721734805579167983160145917842658166336558104606379989915975589259423771261718372894743344732990807813263406359251480156779133986128717829836432273457212607525584889193479989406008910111386774075557370918688565726047843218495296931456050756345412164529790206983130553097921283798734153351420099750892078799212883052828208379153502528726713152584369462687678905386813425032211812767710043124669985588573060425550437872245611358671441542689098412065667130164239225827407332283508525294092251735626911204457800628699307255951134219163709086638755677475201095179134596147041018594832957170971180720927198705454447459118925501119115758601720206321309521034133791960288885266077844740735718905927552917716043555083192958756667186387078636160058816453967320873471500524394000084941721874967058949106970584388619927420078973523676015011352455312933290046246987541066347193815263484279278302365184248367731645613219559207801491756336768787873130679917192004577151949104012060092716314772997044085747794946202727972828430296287529321380928499343538126594475970907252005386120002577765786820394234526910626548525200966301522737363800814127982829964999825718686085861913050688536620470087226935822249553627998913835013150637934602237808507064455712303429451490516571266135716809736390933599859252546907188729925787705491534987145284488547925713128536959408072177817824971671133269949398884659961681649598723599690629139839658479777024010984357235966686332509546944178641661621419550087815557341178314315223449277207119234700116138128811708629881981251136969321380550782317486752230123950855003818396931241742972860276698222988794227575911592250261127012662859416788318053052024228860412860706420147936735035671919948509707362785823016)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [769331915013126621159607001321222393258207078086131253,3070215825937757376390993591863,85080896155029703065822422508480446008,696982703330590918345087158075689385377338,769311086206259727843374265781268258018730966437019198,422933242207778015513193865354925124445922925237609794428325903938,3109856504005696967994166820419,1257864355311836881521593859652,10385851542738602906428448911441477,10385831735698269488255823994961478,85080409416816924345767013384495054408,3464669120166117503084084055762787757019722919996729639209455276310089,696981374021574437365432512788460351766090,153688483533182614617028387396143981095074719349122384489420060460507629083810315509939791,28382569432400834585264817315737981906624922622161601984714158462271798903,1257898205234696014747891711608,10385831735697826784416850179440286,422943085978449144156799999177205444973874372319138799045999640253,232510008790227636922489386444412231959395167315163459177809553918210666905279,769311085983241383498201750910821046530669621170978498,10142165521885649517986879575703235,3801447146244128453,3783299521305122719464814526151,19554580340197813196761967642099401,769326433356217692002006180918213038926197197787938511,304682366927719370751426257,51628794678087309948503418360446818536197208367853522965020370,769328991831587561876467006960843382694184048976510679,769311085983241383497796053160033075466478275642801880,6302367047789362115878327865551539035439799349143951163098,1904750941136160514382185411414770568251267983431710668226994922697330642256019170,28382569432400834585264817680934985277762569486845062846311896447163088611,422933242207778015513194001469866952225078134923900338405890604777,3109815400085126236027799715578,769333374329236476098182964734995335000600399892463355,6302367043769518983927473989815861187071302578613653913341,340167644704048724891325033280701842759255820205232100623330905703813272092419,769324971676109058650091884175332152956234472480882436,6302367044866180435254933784159037084261052122940038233862,31141382964436661780231,6302343101084856064850496336130484355052315975430352191243,51627593042941652284401669531235424194099045688954940414017292,302259497341767511475601165,769326433668520681585237400161775132636495699825180431,422942081593164552978370502303750112783084161205256698282223386386,2337507670653596717378963685141,51628500310237052757142537436656571313476201823964990398578464,769328624448915150663698802710925038248391834309279527,422945697399908589659414622950397413771608565784997360972768198449,3050424504739119251528302051123,18760801268641229874927539275502702482639905797937332878622749955407172697622928408380,769328624448915150663698802710930350982742656698072936,15603482558542191015272718776341504033768752741938470764167356008288622230074490339179,93912185601674212727502295252798466587451274346350,85080895788595824659891021650473074543,769328625876217289877999856218128308972589474062057330,3723878398533314187198811389811,769333376470162461665463958722977621617170716049063797,22828642209825371350375503758922224851307462074101217028909979603210164888411887452027,6302340091485512914237020591897086416263190984384140296064,380875801076542699844924207697818506930732881715692475881919932755476254211976,422942884081248844131775878666821074503338787143661243586029731836,51628672060485108513271124236736451679330458726836583443775487]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 8258410912513282379813322308452414148027777833985769540470867231569193400473045430410990237627999674649966946184534930050808589332325303206921508705406214174519776144746120212400714057651508462675903644053818045945187589981361841220855818421832388184038430730071609948964351919330659217274632600930472604527537079041903396117249325529692249700642137334619756817661509518732180831270343944780621670804945933477653178103518208416427219155845219867401530995726103667605459393557145662364834291480057839011286494288914095980220187808403741702313549021309767589168934119577372351309655669860435165816428051712172719311878892730501638993380080203062722080718636617489333176475837148575298067388719924203060885565088122316255348185098968179342654624330457179156779782307152710604038555177636514309051162878978663844098928009493185983595239053837319608616835440786991934136701110880247574895977298560639494038049048799622016859151264390720789731562070482106099432405929696218170610742158580862423973147999325909483956941198128699427635963714196437708916070908373868719268288118992695833053797886655528879258380504405769503524647463737966892410227749384399822288726010067445329505559321357726623372439252417184901195149423549712066577381399228951168909496523637781291144656821289137326947963214178683018340685173651397665635632652090469723133775668378665662808389995240321488228209892899716441157006573786979047760094353075978515378146668005533068732517851637475234386052824484897711459568536912587644994049059200767269579694786854112758292369736347466503507402589187870034864489522689923430069452072053435794855895307172359646717446177004558428261612917604329848589037979635860161314731871596394450838989161681492698130657291473837436608261510246598493962280381811941818604522824704345380154903956071318953313723296669698717312648584231204992011706095393148544238271413083016599506990406485540619574609388990034428235081652249398806494723659570830215255254943247655184056588317688444194482572449554373706914366887700842118116344192998744663869248582223200512211561723767894700493973004189105821006890038183813540405963591424396510995568658509374190693507144703767179337194848990300816814072392360110872136030463463998048852685175678117480844195155874064856264589308934126176830548091919322119337331249225067486798762609434262590056200886016867459928481210987704003596170669960803974292658341865395704655350363384289268716702813755781646027578181190697189958260915812307181052810073572206642647969651172302177921741090583483321725731494917594292371333472408257297621567221540977925638899706410459586590379241190995898035372923343415246603128240884148006244402711150459582275346620464712727032642215196979986550662356386023511638714066371679024098126799333174503615973987394095321795741240143232735886202346347996878419223135121932408892184755848193702863217398735843025258820483344563159712443996551425017848064502206864823097635077919476744161458353886589871925990680536901169229435123480176901659956270668909480584498276749879117265978748602530402935657952879159816273077603425574370773320492)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [51628672060485108513271124236736451679331196596599531825840128,2786699488504073651168884736196560650794367928967352589710948137850795042099839045,6302340091485512914237020591897086416263245047371683643531,6302340091485512914237020591807897912592956143713104478562,6302340103543347448013300551689828315282739925603570729317,575683305448828799787932985670360025540061670701964063857742714329341314759014562219146097623091389645311]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 912560803021070781659260947373852466732600298311902061749172577174159764094563953917920494781035283732953310041543850249188194877234280218420016098933512320776284936018471804817660966135488059179127565118361660674213566856987978192024207927531348542421740707286053803302807031756665640144123911310531059080652955761435809299629991886310566893170321587098802890110876833088166850690798854973819675311085340179857596844934818896824787434985590111082566647436537148271800155503485503647395879621785015522447676021395181075553808399703966162371552899050730958941478044450100391786167355306755589330689422882717188825812666778495471167953352981921642888772383493255390598930571859890245778486789447470169205925126042466241729785636385984210157436552546362858825004098747727863822841869415701729741070858850439849386793757804010156411201200132891714019134828289596068119642458042652103998656063253203277997933096008369181165507098350870932616108948668446336818637134631738811058344758490040745620143385373791180050972178574905013105423693279879420569682382337902859165133464364278907269301750501061518872175118795056319711890943461419725875432659950650646339103573930532683486499064957676645462951445298771827305616910356373936005250428791298113312070223974244856078698895615107654881448932632239974357813238077802554947105255879015656404430771913552310720687543808343821332747206888144271755439265930467046120397656421685597166329451698464119420854909578531158143956430562959738151692076857063108578553718235030350346592245163970458257544414253314691508822625596824605829198258526666957004601028397069249041610033929730755423058091145397805705549867104243059180120378977086372265939868507133988696661600170921909529809215231146912545191927758700814817992092454788262000152077792468402637656026117300531197632167925506771696213401364309135249649710358766682242490967501386184202561686383342076855924136992920678220435071063251598600935171470786500407900497620084351095599526629808536366366957186968038063332218928636476914118713115917955918927864053053547610815068419919390314933916011300382627758335095505524037693166852787012481686853954738832176477000801005637755609215266798980481897643470130905239815654521806018958616578192825028564450454106807876382623881760722616769255479645421326747701957058430211646948591419015392447785569791399020695947685102011588883577989003895971633586020674854983722932398083974219713570271419038793467856372086894457181553995563383740631270797502582022952451940037941283331965538455435639166474840177138002562985404253631845598955729622427859764852905412492884235963778598991057325285039962829802815373653408551675487278310079910234533494435251192767757947623230547790458214358545454730080828772551116752463334947658781224268)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [11463889843954371670837682525976375310750630417,93912587015087786278718842901778752995263107088920,3070162632316232565382242419271,84416120086082913803378940003683942987,51629064436213521848037467929655880610531416731349758831280716,3763492480381408793662777606750,769311085983241383497796053174547121349683134568612447,93912854934374333580380160780400013264933015044704,51628868240881043709511170554619446398696974348753875791823565,769311085983241383497877232331772225266204548713628380,380881433777776403074800924441111062672337095313036793718821530736521588818654,2525685436809362808860304556779,93912051998656829063246757186262323545752972083951,11463628500450274122185773133546314235773240048,93912854879929154873030006626260076075850101211889,11463960622686691226038082907894721118538613490,93912854803705904682739790810464164011134021845747,93912141234304730410149415821619376452648744305396,93912587194763522315262092381844892230795950080757,6302328118864367546538976294435518391168022712398592131831,93912854934374333580380160780400013264933015044857,6302370038752150583356318928506658718403512567845845517050,769324605319445159117531974972150910362191871425692412,93912051998656829063246757186262323545752972083965,6302334105175029425203013208074124378150063239342863991550,769315836309621173700022752871617093401376340053377792,93912051938767132485161587616708392637761766867714,6302384988816034737919013468784030325694904655872022332163,6302367041576151321883163152457743738207242133102820377348,769331912827599145195264770959727562098737871274164997,379621155274132930663105287,93910044697468046563270615331360330020301835649841,232510008790227636922489383450525547953299261541104965053209112285931885085509,190000548288287023251640341711963762837906968716359673125352171151174122437381896744715089,3464669120166117503084084144987552604800173684821245648086018460009300,769326797571901155471909280492144658981602504159314773,422944692965566189183735963592535836011767000823829296205368968031,3464754697251131615764051301817883805671867470589863485466772847772514,190101509330620783361684669043871073123,769333008953827143372453423723352099310960830976050020,93912810022539771584950258254976982758956903744399,3723878399419406489255348454288,11463628500450274102356965198552577066564273041,769311085983241383497795746150903332584103501618267123,93910044675688645446508258906543017600461082772468,6302196418201679690492920849138395594824758128208132752383]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 8310518802846263174730596007501498831350455248078292692423712579233379130251745179179570316404323156073480791784171882717885278788796938238276241563021441071351717681616509101307141439959190769168423578466534920978973817224022748665601078826101224917501897354819363788862818921379840233792764200634285452874693267580486431091550251237018676274692576200895198958972962344044190548354224183619668746315619566103019209947151442579717785723365445173530347869944186413316843180124438565124007604873825867739714711467476916217636883419002528726716509495375672025062527777418590291749536273116666382378160272175478184319932305560198337438256168819352830223353183148445570769953487025861836676988947639451580827741213156551372968636965519096083552614904577498483928238755207542813171877293078818233700928823030596691884478923416987872996158743461022652028979489002258205804657937151246405528019135405814701614884942837064901209876447672829257603811780216571214663572889004434639767657300863804044248886450351231127263066462783101755361226136634336750652962129356430595997203754696634871904733230098501616275514026654512020824069540971778757416853134052088203808761707825176316572395700634961579031279816478075034533056869410095291171022154265459143824755163792834087649069455702462438360720870227069269090686196869103261185031693554575286997153729768031539359330064139393284658683696499883648957315473318820361361097905092047932185310059582340623613861833354187741116691270040703249583477575975454986405912145628698430550337365302062463562635383843502213686317790248895245492253381919963014569401684690137538785054417094855969428554302566639860815336380910311855116566187479769151100483963586217004592503329140334165279331903752637116189973360170450934350946942809806937519781547928493972514965507420323970996014088329462624785847810877347649141244770555420102727290978542486653120595869486738642014232279912230258338688564393334369865114845139151121645271038941174744270036341857007089928395878237198637030730640924945467946421836047097120249211464498428669310810226465820640346483725692463874552098816058890401162375145152234753165855044813995943607595058440026565185217879531583441296104019382254111315379757147710519814790236603219462544201528524861370639759521990827915577729765737478408070646397812916232217602028244487517328504635153466535199544352384311168476029525849263713284379213609829141164508544188676800068619575994311566956276371522278725265780699077789634647333776827843229625212803386317905350996812500645746376518337564429770965516476091230949925928469257690269390436612192062159922410033780746885744852550798396109971554375463539610317359929695828909182294862397584849874627639769276897389854691595924085027518585016585644665057936636813232890742339419723279523177857756701675210705836606851686215020878003100586280921342966397292655819878382771937305263663389542610560394744165348455411741621726678981734223047213915432030055947507114212084093304482813223033091531877515095594084083123570419687737378466533331667863657202291272703439098929732604604777876)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [11463628500450274102356965198552596858579240304,769311085983241383497795736247387593273733368465638770,11463628500450274102356965198552577066564273524,11463628500450274102356965198552610052718773740,93910936759943095012606369252575540557176666113517,422942081519577827887877735234509666059187859653158183182462666222,628634368489743649755482553159924608237033580593208569294503593456,510158040362616814720324772015794560027227608556648814527485003251,769311086384692913350606609581703304495026367729288692,41966945282859947713068375211759646756551716390621970072897316473745491445,769311085983241383497795656962399514577125463921772022,93910044675688645446508277047366359671197765256695,93910044675688645446508258906542711329295188936184,93910044675688645446508258906542711329295189198329,510158040362616814720324772005821536936124692052873339905629799930,51627593042941652284325423016634114840243876111108834906654203,28382569432400834585264817681202594241412828305824429880493616530272503292,628634368489743649755482553160589627922732192820201105173278672381,422942081519494009306092459080736329311087917614658070134633317886,422941880578714610296753679793290373711780350130515951737929778687]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 25711806658334558394034393891167900300273345356834298985825393280396092315500343518869881624966826209104251594640403963804988375310998626068349823934581386317216248826761100254028038091149927612558501360865269973131419735701795956902451391864303043850855274825117453001588925664500048741813533791727134142063949771035687442057354904258807447436941331299653339219741422237834336084737815613334394420767163980879648874895465011226641033132533008712591087100748188494425295392098480546156324055791339202782571298059620213840869077385981667606413164734661918681749802109229285793274137961714701524517979160613114599016265906386129290804009796034199241500441074910747995427779673881073260861970916577469984498604644893390554711106432895152509982235984995695112542332941715794972149301167658030453472149429062225039908025892998733431658223076789672755393851957879507284421554522926214289639575117243729928313070977240907632469990133781456220555805287816653223566280126680723843572129840083061792263716510205840320871236208703515506672416019732441552277781866052989042029061323154941827360694707522167960267302377245043650900656162404145264445112240237247262340604740088848787512952354062459756015973768200830482101455724426852633405437394805779000225530752981479848169409379098131302919856989000116679892460652252470579617950635679819053608007242609644671618654254039373609752204372045523891045997396943133881933187036237746391109319877445757044481208690718806682218448874954328625265418113358300855192187136988015258350399108964918894088915537133032679261597890051079113107414156683120261939114004623675334213024142701987410531270483220380917928175828188633787711405990660683938523710315464035794023636941535771906577544255503420240507634591209220685387698090773703068122238530011136170842721655135271767064679684795897448956902999826357544024359668425608342577281670587019222809762357666540593250307313747840672425376879555301105060291665830139193304902852285441076907162814462125388216749321625251740559763034200411058964832608378422975493084643520908106613782828028104786635695737236698193424515472376299289549755411954352431505643228156562596573819259863062417894340944047721781193183569885872315342906172064441607970193263625650879266228817722411150610107419014904650553180637974344133460956781554742395444843828671017553788609443645113530577566120854509302409288345044702169596382196282888853507375984814608663011918939801146720041368452691111474616824081684857996239748896934793928782211459516872441544233040957569511676482760304719333983654420591056873640993235425156927133195866477358399808124720559599182434765006912096923270804446731158206122974272900357883216499855892721531191666796110717397088559675224413970203063196579283155933207885283428082853651536031948916380408961470079204376395316983271589446737403812420597808332622347033894882051230831397706107390254676371428104470578267067975750)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [1399368713433871350385371728338937630213823]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 192 s27 17920 (Replay.Compact.unpack 192 17920 1320500599844195705081462651387601027138081388684873878078965933117830962099317103547041593905695031674667332556085613207351343020429987925162469504958343156189534877750949324932931765706980507674516751492176090339390719976775566240193995402865915524948765466234442090722212291943328662711313989812494306657205106622560762626103595896381018440507785109397419330779581441287089528407467753945640085104544412247565951252239677822670825577110563176480632809777236514042970367042334699400674769535339599691235291635974234819349695913094267814756074999490628463008008248395979384270161572550092039991570149347293882943067258599583360967712452421864869911403743078085215044673549843153958917963321174526108971837896505906404959362684729877755132122569101047118156230701672154988036840770013479400805353660430939767220078788991973935262885647719815422864754424676267220908725121267397874715652873312905893103452214452828053096432409292316746344193952810611545910203482845574628370984520516513136584771250809495576467621545990497693929874379165190978645662570173977674401494070097232012)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178474632390853426782121135165678360742245041463627051662657390729232384 := by
  have h := step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))) 18111
  rw [show get s28 18111 = 231584178474632390853426782121135165678360742245041463627051662657390729232384 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have bit2 : assign z 90 = false := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 87 = true := by
    have eq : assign z 87 = true ↔ Seen z 22 1 := cell (x:=22) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178474632390853426782121135165678360742245041463627051662657390729232384 : Nat).testBit i → i=41 ∨ i=44 ∨ i=65 ∨ i=112 ∨ i=157 ∨ i=175 ∨ i=180 ∨ i=182 ∨ i=192 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178474632390853426782121135165678360742245041463627051662657390729232384 : Nat) < 2^k := lt_of_lt_of_le (show (231584178474632390853426782121135165678360742245041463627051662657390729232384 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178474632390853426782121135165678360742245041463627051662657390729232384 : Nat).testBit i.val → i.val=41 ∨ i.val=44 ∨ i.val=65 ∨ i.val=112 ∨ i.val=157 ∨ i.val=175 ∨ i.val=180 ∨ i.val=182 ∨ i.val=192 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
