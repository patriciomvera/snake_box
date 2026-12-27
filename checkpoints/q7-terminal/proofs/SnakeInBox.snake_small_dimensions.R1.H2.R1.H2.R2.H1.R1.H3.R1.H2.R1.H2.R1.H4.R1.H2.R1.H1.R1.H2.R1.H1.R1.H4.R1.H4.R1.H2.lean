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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (leaf 1275158531))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))))) (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187)))) (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 11545476112387) (.fork (leaf 11545744547843) (leaf 20342374440963)))))) (.fork (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 81923079708803) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))) (.fork (.fork (.fork (leaf 1105927) (leaf 39033266823171)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 109410601984131)))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 22541129293829)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 22541666230281)) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110511187370117) (.fork (leaf 92919001391241) (leaf 110511187435657))))) (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 7379454313395251101828) (.fork (leaf 1138699) (leaf 41232558546947)))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635)))))) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 24740152582149))) (.fork (.fork (leaf 24740957888517) (leaf 42334217805837)) (.fork (leaf 81000833945388945089052676) (.fork (leaf 86321394720901) (leaf 95117487743109))))) (.fork (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 95118293049477) (leaf 112710479093893)))) (.fork (.fork (leaf 112711552966797) (leaf 7527046280383705464964)) (.fork (leaf 1171471) (.fork (leaf 96217938927759) (leaf 7600770206283894702214)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (leaf 97316510998665))) (.fork (.fork (leaf 114910844559501) (leaf 114910844559497)) (.fork (leaf 6493974569610265067656) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016))))) (.fork (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (.fork (leaf 1204243) (leaf 12645793161219)))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 116008477155459)))))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 116008879808643) (leaf 7748434236364146507923))) (.fork (.fork (leaf 1220629) (leaf 29138736029715)) (.fork (leaf 29139004465171) (.fork (leaf 46732801122323) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46732801187861)))) (.fork (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)) (.fork (leaf 86321931657363) (.fork (leaf 117108257235091) (leaf 117108525670547)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86321931657349) (leaf 117108525703317)) (.fork (leaf 117108257235077) (leaf 117108525670533))) (.fork (.fork (leaf 7822230218758660702340) (leaf 1237015)) (.fork (leaf 30238247673875) (.fork (leaf 30238650343447) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 30238650327059) (leaf 47832447049751)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 87421443301523) (leaf 118208171548823)) (.fork (leaf 7896026202252887867526) (.fork (leaf 7896026205551422750854) (leaf 1253401)))))) (.fork (.fork (.fork (.fork (leaf 18143619768341) (leaf 48929945346069)) (.fork (leaf 48930482233367) (.fork (leaf 48930482233365) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84122774184073) (.fork (leaf 101715094462601) (leaf 119307280507017))))) (.fork (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)))) (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 50031738724379) (.fork (leaf 85232590831888008332066826) (leaf 85232590957988797898440714)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 87421711769747) (leaf 102815008792731)) (.fork (leaf 120407194837147) (leaf 102814874558611))) (.fork (.fork (leaf 120407060603027) (leaf 120409073885339)) (.fork (leaf 102815008776339) (.fork (leaf 120407194820755) (leaf 120409073901723))))) (.fork (.fork (.fork (leaf 8043618172539877081226) (leaf 1286173)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397517) (leaf 103914654638235)))) (.fork (.fork (leaf 121506840682651) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 103914386186381) (leaf 121506572230797)))))) (.fork (.fork (.fork (.fork (leaf 121508719730843) (leaf 103914654638229)) (.fork (leaf 103914654638221) (leaf 121506840682637))) (.fork (.fork (leaf 121508719763613) (leaf 121506572181645)) (.fork (leaf 121508719730829) (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428))))) (.fork (.fork (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)) (.fork (leaf 8117414155484147122316) (.fork (leaf 8117414157133615890572) (leaf 1302559)))) (.fork (.fork (leaf 52229017165851) (leaf 52229017165847)) (.fork (leaf 52228882915351) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 105014166282395) (leaf 122606352326807))) (.fork (.fork (leaf 122606218076311) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))))) (.fork (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (.fork (leaf 35736342749213) (leaf 35736342749209)))) (.fork (.fork (leaf 35736342749201) (leaf 53330676293663)) (.fork (leaf 35736342732825) (.fork (leaf 53330676293661) (leaf 35736342700049)))))) (.fork (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 88521357631641) (.fork (leaf 88521357631633) (leaf 123705863954589)))) (.fork (.fork (leaf 88521357598865) (leaf 123705863954585)) (.fork (leaf 123705863954577) (.fork (leaf 88521223381137) (leaf 123705863938201))))) (.fork (.fork (.fork (leaf 123705863938193) (leaf 8265006124671624741008)) (.fork (leaf 1335331) (.fork (leaf 21442960056323) (leaf 23641983311875)))) (.fork (.fork (leaf 23642117529603) (leaf 91820295217283)) (.fork (leaf 94019318472835) (.fork (leaf 98417364983939) (leaf 124805644050563)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94019452690563) (leaf 124805778268291)) (.fork (leaf 98417767637123) (leaf 124806046703747))) (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 29139809902627) (.fork (leaf 29140078338083) (leaf 55528894275619))))) (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 55528894275589) (.fork (leaf 125905424130211) (leaf 125905692598437)))))) (.fork (.fork (.fork (.fork (leaf 125905692565637) (leaf 6641602578041397330052)) (.fork (leaf 8412526037914533249156) (leaf 8412526040113556504708))) (.fork (.fork (leaf 1368103) (leaf 30239321546787)) (.fork (leaf 30239724216359) (.fork (leaf 56628540153895) (leaf 88859811120685952352403462))))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 127005338427555)) (.fork (leaf 8486322021408760414342) (.fork (leaf 1384489) (leaf 26940786663461)))) (.fork (.fork (leaf 57727649128487) (leaf 57727649128485)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678565896)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101716168335525) (leaf 92919941079177)) (.fork (leaf 101716705222821) (leaf 101716168319113))) (.fork (.fork (leaf 8560118009301034123400) (leaf 1400875)) (.fork (leaf 32438747504683) (.fork (leaf 32438613270563) (leaf 58827831877675))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 96218878664867)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 102815948431523)))) (.fork (.fork (leaf 129205167038635) (leaf 102816082649251)) (.fork (leaf 129204361715875) (.fork (leaf 129205167055019) (leaf 129205167022243)))))) (.fork (.fork (.fork (.fork (leaf 8633913990596238000266) (leaf 1417261)) (.fork (leaf 26941055131685) (.fork (leaf 59926672416811) (leaf 59926403964965)))) (.fork (.fork (leaf 33538393350181) (leaf 59926672416805)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596))))) (.fork (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 103915460059301) (.fork (leaf 95119232770189) (leaf 130304007577741)))) (.fork (.fork (leaf 103915460010125) (leaf 130304812884133)) (.fork (leaf 130304812884109) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (leaf 1433647))) (.fork (.fork (leaf 26941189349415) (leaf 61026184060971)) (.fork (leaf 61026184060967) (.fork (leaf 34637770743847) (leaf 25841409253391))))) (.fork (.fork (.fork (leaf 61026049810471) (leaf 97318524510375)) (.fork (leaf 105015240155307) (.fork (leaf 97318524510351) (leaf 131403519221931)))) (.fork (.fork (leaf 131403519221927) (leaf 131404458762415)) (.fork (leaf 96218744414351) (.fork (leaf 131404458746027) (leaf 131403384971407)))))) (.fork (.fork (.fork (.fork (leaf 105015105872015) (leaf 131404458745999)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))) (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (.fork (leaf 8781505959233624260750) (leaf 1450033))))) (.fork (.fork (.fork (leaf 35737416622125) (leaf 35737416622121)) (.fork (leaf 35737416622097) (.fork (leaf 35737416605737) (leaf 26941055115281)))) (.fork (.fork (leaf 35737416605713) (leaf 35737416572945)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 97318524493969)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132503030849705) (leaf 132503030849681)) (.fork (leaf 132503030833297) (leaf 8855301943827363070096))) (.fork (.fork (leaf 1466419) (leaf 63225610018867)) (.fork (leaf 63225878454323) (.fork (leaf 63225475784739) (leaf 63225475784723))))) (.fork (.fork (.fork (leaf 63225878470707) (leaf 63225610002467)) (.fork (leaf 63225610002451) (.fork (leaf 133603213598883) (leaf 133603213598867)))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 31339772813353))))) (.fork (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 66524279136297) (leaf 66524279136281)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (leaf 35737953443865))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 66524279021593) (.fork (leaf 136901614182553) (leaf 7084382990303170461848))))) (.fork (.fork (.fork (leaf 9150449853405433594024) (leaf 9150449853405433594008)) (.fork (leaf 1531963) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (.fork (leaf 94905178124557991190806554) (leaf 105016045559963)))))) (.fork (.fork (.fork (.fork (leaf 103916399583387) (leaf 105015911276699)) (.fork (leaf 105015911211163) (leaf 102816351084699))) (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))))) (.fork (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 35738222026805) (.fork (leaf 35738222026797) (leaf 35738222026781)))) (.fork (.fork (leaf 68723839311931) (leaf 33539064504365)) (.fork (leaf 68723570860085) (.fork (leaf 68723570860077) (leaf 35738221977645)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 68723839311917) (leaf 33538661785629))) (.fork (.fork (leaf 68723570810925) (leaf 103916399599773)) (.fork (leaf 139100906021037) (.fork (leaf 139100906021021) (leaf 139100905906333))))) (.fork (.fork (.fork (leaf 9298023808194401697964) (leaf 1564735)) (.fork (leaf 35738356244535) (.fork (leaf 35738356244527) (leaf 35738356244511)))) (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 69823350956079)))))) (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 34638576148527)) (.fork (leaf 69823216705591) (.fork (leaf 69823216672799) (leaf 105015911243935)))) (.fork (.fork (leaf 140200551866543) (leaf 140200551866527)) (.fork (leaf 140200551768223) (.fork (leaf 9371810785588751548574) (leaf 96716463925156082222497824))))) (.fork (.fork (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)) (.fork (leaf 96718788228421268288176160) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)))) (.fork (.fork (leaf 1613893) (leaf 42336097181701)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 117111747322053) (leaf 125907840344261)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125908377247941))) (.fork (.fork (leaf 117111747289221) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236))))) (.fork (.fork (.fork (leaf 8412670172895966150788) (leaf 70)) (.fork (leaf 198) (.fork (leaf 5839069255) (leaf 6912925767)))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (.fork (leaf 15503794375) (leaf 13490512007)))))) (.fork (.fork (.fork (.fork (leaf 14430101703) (leaf 15503843527)) (.fork (leaf 15503909063) (leaf 14430036103))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 57729259987013))))) (.fork (.fork (.fork (leaf 40136939708425) (leaf 57729796874311)) (.fork (leaf 44535120453641) (.fork (leaf 57730333745223) (leaf 114912455614661)))) (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (.fork (leaf 128107132035271) (leaf 128107668906183)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119310502125705) (leaf 8560262142083443753096)) (.fork (leaf 74) (leaf 202))) (.fork (.fork (leaf 5167996939) (leaf 6107521035)) (.fork (leaf 7181262859) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411))))) (.fork (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (.fork (leaf 15772278987) (leaf 15772377291)))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (.fork (leaf 1679437) (leaf 44535388921925)))))) (.fork (.fork (.fork (.fork (leaf 51132727140427) (leaf 59928820162635)) (.fork (leaf 51132458688581) (.fork (leaf 59929625469003) (leaf 51132458688525)))) (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 114912724082829) (.fork (leaf 121509793849541) (leaf 130305886871749))))) (.fork (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (.fork (leaf 130305886871693) (leaf 8707854109071898083468)))) (.fork (.fork (leaf 1695823) (leaf 44535523139655)) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 114912858300615)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 53331750395977))) (.fork (.fork (leaf 53331750395921) (leaf 53331750363153)) (.fork (leaf 101553901283135817486237712) (.fork (leaf 123709085556937) (leaf 132505178579145))))) (.fork (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (.fork (leaf 132506252353737) (leaf 123709085524113)))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 8855446076609906966728) (.fork (leaf 8265082710607389065360) (leaf 1728595)))))) (.fork (.fork (.fork (.fork (leaf 63228026200147) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133604958691475))) (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 133605361344659) (.fork (leaf 51133264076869) (leaf 51133264076821))))) (.fork (.fork (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)))) (.fork (.fork (leaf 121510330785989) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 52232775721031) (leaf 48934106488855))) (.fork (.fork (leaf 52232641372183) (leaf 122610110881991)) (.fork (leaf 119311441649815) (.fork (leaf 135804653068487) (leaf 122609976533143))))) (.fork (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (.fork (leaf 66526426882133) (leaf 66526963769431)))) (.fork (.fork (leaf 66526426882073) (leaf 53332287332425)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865737)))))) (.fork (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 66526426767385)))) (.fork (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 123709622509721))))) (.fork (.fork (.fork (leaf 136903762043033) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9150593986187843141784) (leaf 1794139)) (.fork (leaf 52233044189259) (leaf 51133398212635))) (.fork (.fork (leaf 52232909840411) (leaf 122610379350219)) (.fork (leaf 121510733439179) (.fork (leaf 121510733373595) (leaf 122610245066955))))) (.fork (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 138003407790235) (.fork (leaf 9224371956933029675162) (leaf 1810525)))) (.fork (.fork (leaf 68725987057755) (leaf 68725718605909)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 68725987057741)))))) (.fork (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 68725718556749) (leaf 68725718556701))) (.fork (.fork (leaf 105180088500219139439820828) (leaf 123709890978005)) (.fork (leaf 139103322218715) (.fork (leaf 123709890977949) (leaf 139103053766869))))) (.fork (.fork (.fork (leaf 121510733455517) (leaf 139103053766813)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139103053652125) (leaf 9298167940976811344076)) (.fork (leaf 1826911) (leaf 69825498701915))) (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701855) (.fork (leaf 69825364451359) (leaf 69825364418591))))) (.fork (.fork (.fork (leaf 105784551419033653416149022) (leaf 123710025195735)) (.fork (leaf 123710025195679) (.fork (leaf 123710025162911) (leaf 140202833862815)))) (.fork (.fork (leaf 122610245099679) (leaf 140202699612319)) (.fork (leaf 140202699579551) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)))))) (.fork (.fork (.fork (.fork (leaf 9371954918370892693662) (leaf 1843297)) (.fork (leaf 53332690051161) (leaf 53332690051105))) (.fork (.fork (leaf 53332690018337) (leaf 53332555800609)) (.fork (leaf 106390194929471084095537232) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))))) (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 123710025212113) (.fork (leaf 123710025179345) (leaf 141302345490649)))) (.fork (.fork (leaf 141302345490641) (leaf 141302345490593)) (.fork (leaf 141302345474209) (.fork (leaf 141302345441489) (leaf 141302345375905)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8302034753247350751392) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (.fork (leaf 133606435250403) (leaf 133606435217571)) (.fork (leaf 1876069) (.fork (leaf 59930430971973) (leaf 59930430971941))))) (.fork (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076771388835266596) (.fork (leaf 128108474179749) (leaf 130307497435301)))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)))))) (.fork (.fork (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616135) (leaf 57731273252903))) (.fork (.fork (leaf 61029808136231) (leaf 131407277777095)) (.fork (leaf 128108608413863) (.fork (leaf 135805726941383) (leaf 131407143297191))))) (.fork (.fork (.fork (leaf 135805189808295) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (.fork (leaf 66527500755045) (leaf 57731273498665)))) (.fork (.fork (leaf 66527500754985) (leaf 66527500738633)) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 108807751488355205487820872) (leaf 132506789404901)) (.fork (leaf 136904835916005) (leaf 128108608659625))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404841)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241)))) (.fork (.fork (leaf 132506789159081) (leaf 1925227)) (.fork (leaf 61030211084363) (.fork (leaf 59930564976683) (leaf 61030076604459)))))) (.fork (.fork (.fork (.fork (leaf 131407546245323) (leaf 130307900137643)) (.fork (leaf 131407411962059) (.fork (leaf 138004750229707) (leaf 131407411765419)))) (.fork (.fork (leaf 129207851638955) (leaf 138004481532075)) (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 68726792478821))))) (.fork (.fork (.fork (leaf 68726792478765) (leaf 68726792429645)) (.fork (leaf 68726792429613) (.fork (leaf 68726792233005) (leaf 132507057873125)))) (.fork (.fork (leaf 139104396091627) (leaf 132507057873069)) (.fork (leaf 139104127639781) (.fork (leaf 130307900350637) (leaf 139104127639725)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (leaf 139104396091597))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 9298240007368015970476)) (.fork (leaf 1957999) (.fork (leaf 69826438324271) (leaf 69826438291503)))) (.fork (.fork (leaf 110620845065368920025317422) (leaf 132507192090855)) (.fork (leaf 132507192090799) (.fork (leaf 140203907735783) (leaf 132507192058031)))))) (.fork (.fork (.fork (.fork (leaf 140203907735727) (leaf 131407411994799)) (.fork (leaf 140203773485231) (leaf 140203773452463))) (.fork (.fork (leaf 9372026984762366017742) (leaf 141303419363537)) (.fork (leaf 141303419363505) (.fork (leaf 8892402629997261095088) (leaf 114))))) (.fork (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (.fork (leaf 7852679219) (leaf 8255365235)))) (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332435)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8255332403) (leaf 7718330419)) (.fork (leaf 7718199347) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531))))) (.fork (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731)))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642)))))) (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 66528306159669)))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (.fork (leaf 64329148571733) (leaf 64329148571701))))) (.fork (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (.fork (leaf 136905641320661) (leaf 139104664576229)))) (.fork (.fork (leaf 139104664576213) (leaf 134706483732693)) (.fork (leaf 2023543) (.fork (leaf 69827109511283) (leaf 66528440377447)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528440377431) (leaf 66528440377399)) (.fork (leaf 69826975260759) (leaf 69826975260727))) (.fork (.fork (leaf 65428660215863) (leaf 65428660084791)) (.fork (leaf 140204444672243) (.fork (leaf 136905775538407) (leaf 136905775538391))))) (.fork (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 9372063017957162926262) (.fork (leaf 2039929) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 141303956300009)))))) (.fork (.fork (.fork (.fork (leaf 141303956299993) (leaf 141303956283625)) (.fork (leaf 141303956185305) (leaf 141303956185273))) (.fork (.fork (leaf 141303956054201) (leaf 9187586568371679461560)) (.fork (leaf 2056315) (.fork (leaf 69827377979507) (leaf 68727732068459))))) (.fork (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 69827243696235) (.fork (leaf 69827243696219) (leaf 69827243696187)))) (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 140204713140467) (.fork (leaf 139105067229419) (leaf 139105067229403)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 2072701) (.fork (leaf 70926889492573) (leaf 114852675792889672658419772))))) (.fork (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768189) (leaf 141304224719069)))) (.fork (.fork (leaf 141304224653533) (leaf 141304224653501)) (.fork (leaf 141304224522429) (.fork (leaf 9335178535360133824700) (leaf 2089087)))))) (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)) (.fork (leaf 141304358953183) (.fork (leaf 141304358756543) (leaf 140204310388959))))) (.fork (.fork (.fork (leaf 9408965512754617893054) (leaf 2105473)) (.fork (leaf 70927023841401) (.fork (leaf 70927023841377) (leaf 70927023841345)))) (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023611969) (.fork (leaf 70926889590881) (leaf 70926889590849)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926620958785)) (.fork (leaf 141304359002361) (leaf 141304359002353))) (.fork (.fork (leaf 141304359002337) (leaf 141304358969585)) (.fork (leaf 141304358969569) (.fork (leaf 141304358904033) (leaf 141304224751857))))) (.fork (.fork (.fork (leaf 141304224751841) (leaf 141304224686305)) (.fork (leaf 141303956250849) (.fork (leaf 9482770506747171700928) (leaf 9482770506747171569856)))) (.fork (.fork (leaf 9482770506746634698944) (leaf 9482770504547611443392)) (.fork (leaf 9482761497348356702400) (.fork (leaf 3162371) (leaf 3187075)))))) (.fork (.fork (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675))) (.fork (.fork (leaf 3285391) (leaf 3293443)) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479))))) (.fork (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3490053) (.fork (leaf 3514795) (leaf 3547567)))) (.fork (.fork (leaf 3383707) (leaf 3326221)) (.fork (leaf 3457297) (.fork (leaf 3178773) (leaf 3277077)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211543) (leaf 3227927)) (.fork (leaf 3277079) (leaf 3326231))) (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3195163) (.fork (leaf 3244315) (leaf 3326235))))) (.fork (.fork (.fork (leaf 3391773) (leaf 3359007)) (.fork (leaf 3211559) (.fork (leaf 3424553) (leaf 3457321)))) (.fork (.fork (leaf 3522857) (leaf 3195179)) (.fork (leaf 3326251) (.fork (leaf 3391789) (leaf 3440941)))))) (.fork (.fork (.fork (.fork (leaf 3457325) (leaf 3522861)) (.fork (leaf 3375413) (.fork (leaf 3391797) (leaf 3424565)))) (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3522869) (.fork (leaf 3359031) (leaf 3408183))))) (.fork (.fork (.fork (leaf 3424567) (leaf 3522871)) (.fork (leaf 3359035) (.fork (leaf 3391803) (leaf 3440955)))) (.fork (.fork (leaf 3473723) (leaf 3522875)) (.fork (leaf 3350935) (.fork (leaf 3375425) (leaf 3408193)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3440961) (leaf 3473729)) (.fork (leaf 3506497) (leaf 3522881))) (.fork (.fork (leaf 3547567) (leaf 3178821)) (.fork (leaf 3227973) (.fork (leaf 3162439) (leaf 3211591))))) (.fork (.fork (.fork (leaf 3227975) (leaf 3260743)) (.fork (leaf 3293511) (.fork (leaf 3342663) (leaf 3162443)))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3342667) (.fork (leaf 3342673) (leaf 3391829)))))) (.fork (.fork (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3178841) (leaf 3227993))) (.fork (.fork (leaf 3178845) (leaf 3195229)) (.fork (leaf 3211615) (.fork (leaf 3244383) (leaf 3293535))))) (.fork (.fork (.fork (leaf 3318163) (leaf 3342687)) (.fork (leaf 3408225) (.fork (leaf 3440993) (leaf 3490145)))) (.fork (.fork (leaf 3514795) (leaf 3391845)) (.fork (leaf 3424613) (.fork (leaf 3457381) (leaf 3309929)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3260783) (leaf 3285391))) (.fork (.fork (leaf 3309935) (leaf 3342703)) (.fork (leaf 3482023) (.fork (leaf 3252619) (leaf 3375481))))) (.fork (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (.fork (leaf 3473785) (leaf 3506553)))) (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869)))))) (.fork (.fork (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (.fork (leaf 3506557) (leaf 3539325)))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (.fork (leaf 3441023) (leaf 3506559))))) (.fork (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (.fork (leaf 90119) (leaf 1105931)))) (.fork (.fork (leaf 1138823) (leaf 9663807495)) (.fork (leaf 9664782352) (.fork (leaf 10200743943) (leaf 10201653272)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 12080021511) (leaf 12080701492))) (.fork (.fork (leaf 12214255623) (leaf 12214919222)) (.fork (leaf 12482723847) (.fork (leaf 12483354682) (leaf 1695751))))) (.fork (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 14228185172) (.fork (leaf 15033171975) (leaf 15033491552)))) (.fork (.fork (leaf 15301927012) (leaf 16107044871)) (.fork (leaf 16107233392) (.fork (leaf 16643981319) (leaf 16644104312)))))) (.fork (.fork (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (leaf 17046757502))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 10603446283))))) (.fork (.fork (.fork (leaf 10604339230) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 12482723851) (leaf 12483387450)) (.fork (leaf 647179) (.fork (leaf 1695755) (leaf 1695883)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 15033171979) (leaf 15033524320))) (.fork (.fork (leaf 15301640203) (leaf 15301959780)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16643981323))))) (.fork (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 17046683659) (leaf 17046790270)))) (.fork (.fork (leaf 83572547584016) (leaf 86871082516496)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 102264245534736)))))) (.fork (.fork (.fork (.fork (leaf 9664323600) (leaf 13892714512)) (.fork (leaf 116557896908816) (.fork (leaf 123154966773776) (leaf 125353990062096)))) (.fork (.fork (leaf 131951059927056) (leaf 136349106503696)) (.fork (leaf 138548129792016) (.fork (leaf 139647641436176) (leaf 86871619387416))))) (.fork (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 102264782405656) (.fork (leaf 10201194520) (leaf 13892780056)))) (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (.fork (leaf 131951596797976) (leaf 136349643374616)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 98966650126366) (leaf 100066161770526))) (.fork (.fork (leaf 102265185058846) (leaf 10603847710)) (.fork (leaf 13892829214) (.fork (leaf 116558836432926) (leaf 123155906297886))))) (.fork (.fork (.fork (leaf 125354929586206) (leaf 131951999451166)) (.fork (leaf 136350046027806) (.fork (leaf 138549069316126) (leaf 139648580960286)))) (.fork (.fork (leaf 100067638165556) (leaf 102266661453876)) (.fork (leaf 12080242740) (.fork (leaf 13893009460) (leaf 116560312827956)))))) (.fork (.fork (.fork (.fork (leaf 123157382692916) (leaf 125356405981236)) (.fork (leaf 131953475846196) (leaf 136351522422836))) (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 102266795671606) (.fork (leaf 12214460470) (leaf 13893025846))))) (.fork (.fork (.fork (leaf 116560447045686) (leaf 123157516910646)) (.fork (leaf 125356540198966) (.fork (leaf 131953610063926) (leaf 136351656640566)))) (.fork (.fork (leaf 138550679928886) (leaf 139650191573046)) (.fork (leaf 12482895930) (.fork (leaf 13893058618) (leaf 116560715481146)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123157785346106) (leaf 125356808634426)) (.fork (leaf 131953878499386) (leaf 136351925076026))) (.fork (.fork (leaf 138550948364346) (leaf 139650460008506)) (.fork (leaf 14228774996) (.fork (leaf 15033172047) (leaf 15034081376))))) (.fork (.fork (.fork (leaf 15302516836) (leaf 16107044943)) (.fork (leaf 16107823216) (.fork (leaf 16643981391) (leaf 16644694136)))) (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 17046683727) (.fork (leaf 17047347326) (leaf 123159530176596)))))) (.fork (.fork (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 139652204838996)))) (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376))))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 4] (by decide)),(m.upC 0 0 [4, 8] (by decide))⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩,⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 9] (by decide)),⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [7, 19, 35] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 37] (by decide)),⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [1, 13, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩,⟨(m.sepC 6 (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [5, 3, 23] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [5, 23, 39] (by decide)),(m.upC 7 1 [3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 25] (by decide)),⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 26] (by decide)),⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 11 0 [10, 9, 15] (by decide)),(m.upC 11 0 [10, 9, 43] (by decide))⟩,⟨(m.upC 11 0 [10, 15, 43] (by decide)),⟨(m.upC 11 0 [9, 15, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 3] (by decide)),⟨(m.upC 11 1 [10, 3, 27] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 28, 44] (by decide)),⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 8, 44] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),⟨(m.upC 13 1 [12, 15, 5] (by decide)),(m.upC 13 1 [12, 15, 29] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 1 [12, 15, 45] (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩,⟨(m.upC 13 1 [12, 9, 29] (by decide)),⟨(m.upC 13 1 [12, 5, 29] (by decide)),(m.upC 13 1 [12, 5, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 1 [12, 29, 45] (by decide)),(m.upC 13 1 [15, 9, 29] (by decide))⟩,⟨(m.upC 13 1 [15, 5, 29] (by decide)),(m.upC 13 1 [15, 5, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [15, 29, 45] (by decide)),(m.upC 13 1 [9, 5, 45] (by decide))⟩,⟨(m.upC 13 1 [5, 29, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [15, 10, 46] (by decide))⟩,⟨(m.upC 14 0 [12, 10, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 30] (by decide)),(m.upC 14 1 [15, 10, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 31] (by decide)),⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 11] (by decide)),⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [17, 24, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩,⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 19, 25] (by decide)),⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [25, 1, 49] (by decide)),⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩,⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 0 [19, 22, 26] (by decide)),⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),⟨(m.sepC 19 (by decide)),(m.upC 19 0 [18, 17, 23] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 0 [18, 23, 51] (by decide)),(m.upC 19 0 [17, 23, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩,⟨(m.upC 19 1 [17, 23, 27] (by decide)),(m.upC 19 1 [17, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 52] (by decide)),⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 23, 17] (by decide)),⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 0 [23, 17, 29] (by decide)),(m.upC 21 0 [23, 17, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 29] (by decide)),⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.upC 21 1 [23, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [29, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨⟨(m.upC 22 0 [23, 20, 18] (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩,⟨(m.upC 22 0 [23, 18, 54] (by decide)),⟨(m.upC 22 0 [20, 18, 30] (by decide)),(m.upC 22 0 [20, 18, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 30] (by decide)),⟨(m.upC 22 1 [23, 20, 6] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [23, 30, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 6] (by decide)),⟨(m.upC 22 1 [20, 30, 54] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [18, 30, 6] (by decide)),(m.upC 22 1 [30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 7] (by decide)),⟨(m.upC 23 0 [21, 19, 31] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))⟩⟩,⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 8, 56] (by decide)),⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [26, 25, 31] (by decide)),(m.upC 27 0 [26, 25, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [26, 25, 11] (by decide)),(m.upC 27 0 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 0 [26, 31, 19] (by decide)),⟨(m.upC 27 0 [26, 31, 11] (by decide)),(m.upC 27 0 [26, 31, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [26, 19, 59] (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 31, 19] (by decide)),⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [31, 19, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [19, 11, 59] (by decide)),⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 27 1 [26, 25, 31, 19, 59] (by decide)),(m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 30, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [30, 24, 12] (by decide))⟩,⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 31, 25] (by decide)),⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 61] (by decide)),⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 1 [28, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [28, 21, 61] (by decide)),⟨(m.upC 29 1 [28, 13, 61] (by decide)),(m.upC 29 1 [21, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 28, 26] (by decide)),⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 26, 22] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 14] (by decide)),⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 62] (by decide)),⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 37, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [35, 37, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 42] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 3] (by decide)),⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨⟨(m.upC 36 0 [37, 4] (by decide)),(m.upC 36 0 [44, 4] (by decide))⟩,⟨(m.upC 36 0 [52, 4] (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 45] (by decide)),⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 5] (by decide)),⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩,⟨⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.upC 39 0 [37, 35, 47] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 7] (by decide)),(m.upC 39 0 [35, 47, 7] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 55, 7] (by decide)),⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.sepC 40 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [46, 34, 58] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 11] (by decide)),⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 40, 36] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [36, 60, 12] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 37] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [45, 43, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 39] (by decide)),⟨(m.upC 47 1 [46, 43, 39] (by decide)),(m.upC 47 1 [46, 43, 63] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 1 [46, 39, 63] (by decide)),(m.upC 47 1 [46, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [45, 63, 15] (by decide)),⟨(m.upC 47 1 [43, 39, 63] (by decide)),(m.upC 47 1 [39, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),⟨(m.upC 49 0 [51, 53, 33] (by decide)),(m.upC 49 0 [51, 53, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),⟨(m.upC 49 1 [51, 33, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 49, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 19] (by decide)),⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 59] (by decide)),⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.upC 55 1 [54, 63, 39] (by decide))⟩,⟨(m.upC 55 1 [54, 63, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 63, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 59 1 [58, 63, 43] (by decide)),(m.upC 59 1 [57, 63, 51] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),⟨(m.upC 61 0 [63, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),⟨(m.upC 61 1 [60, 63, 29] (by decide)),(m.upC 61 1 [63, 57, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 61 1 [63, 53, 45] (by decide)),(m.upC 61 1 [63, 53, 29] (by decide))⟩,⟨(m.upC 61 1 [63, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 62 0 [60, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 58, 46] (by decide)),⟨(m.upC 62 1 [63, 46, 30] (by decide)),(m.upC 62 1 [58, 54, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 61, 47] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 47] (by decide)),⟨(m.upC 63 1 [62, 55, 47] (by decide)),(m.upC 63 1 [61, 59, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [61, 59, 47] (by decide)),(m.upC 63 1 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [59, 55, 47] (by decide)),⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩⟩⟩,⟨⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 1 4 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 5 5 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),⟨(m.bitC 9 0 (by decide)),(m.bitC 9 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 10 1 (by decide)),(m.bitC 10 2 (by decide))⟩,⟨(m.bitC 10 3 (by decide)),(m.bitC 10 5 (by decide))⟩⟩,⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 1 (by decide)),⟨(m.bitC 12 2 (by decide)),(m.bitC 12 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 18 1 (by decide)),⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 19 5 (by decide)),(m.bitC 20 1 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 21 5 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 26 2 (by decide)),(m.bitC 26 5 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 28 3 (by decide)),(m.bitC 28 5 (by decide))⟩,⟨(m.conC 5 (by decide)),⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩,⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 39 5 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩,⟨(m.bitC 43 0 (by decide)),(m.bitC 43 2 (by decide))⟩⟩,⟨⟨(m.bitC 45 0 (by decide)),(m.bitC 45 1 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),⟨(m.bitC 46 2 (by decide)),(m.bitC 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 3 (by decide)),(m.bitC 51 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.bitC 54 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 54 4 (by decide)),(m.bitC 54 5 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),⟨(m.bitC 62 2 (by decide)),(m.bitC 62 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩,⟨(m.pairC 2 1 7 0 (by decide)),⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩,⟨(m.pairC 2 0 28 0 (by decide)),⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩,⟨(m.pairC 4 1 25 0 (by decide)),⟨(m.pairC 4 0 26 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩,⟨(m.pairC 4 0 38 0 (by decide)),⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 55 0 (by decide)),⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 25 0 (by decide)),⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩,⟨(m.pairC 7 0 41 0 (by decide)),⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩,⟨(m.pairC 11 0 28 0 (by decide)),⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩,⟨(m.pairC 14 0 38 1 (by decide)),⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 26 0 (by decide)),(m.pairC 25 0 28 0 (by decide))⟩,⟨(m.pairC 25 0 38 0 (by decide)),⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩,⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩,⟨(m.pairC 26 0 28 0 (by decide)),⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩,⟨(m.pairC 26 0 49 0 (by decide)),⟨(m.pairC 26 0 55 0 (by decide)),(m.pairC 26 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩,⟨(m.pairC 28 0 38 0 (by decide)),⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩,⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 41 0 (by decide)),⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 1 55 0 (by decide)),⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [2952957952,5100638209,36243148802,37316890627,39464374276,43759341573,39464439814,43759407111,39464570888,43759538185,43759800330,46181904453644,46182978195469,81369497767950,310099059052559,362875617185808,433244361363473,327692318838802,433245435105299,362878838411284,433247582588949,433251877556246,50583172648985,59379265671194,59379802542107,332092513292316,340888606314525,464033908625438,340889143185439,464034445496352,464035519238177,85771840229410,94567933251619,94568470122532,367281180872741,376077273894950,393669459939367,499222576205864,376077810765865,499223113076778,393671070552107,499224186818604,23356280877,27651706926,55572729904,57720213553,62015180850,53959954483,57720410164,62015377461,62015639606,57718050871,62013018168,178140481753146,230917039886395,160547220000828,230919187501117,178140479787070,230921334984767,459649822396480,477242008440897,442056560644163,512428528144452,512430675628101,477242006474822,20669894727,24427991112,28722958409,398961164933269543421546571,55572861004,58794086477,63089053774,55033827407,63089119312,63089512529,63086891090,34536232497912903700564,178141555494997,204530908565590,239715280654423,204529834561624,239718501879897,204529832726618,459650896138331,486040249208924,459650894303325,486039175204958,521223547293791,450852653797472,521227842523233,486039173369954,521223545458787,21745864805,25503961191,29798928489,56109797483,59867893869,64162861167,55570829425,208931102888050,195736424386675,208930563919988,490440443531381,477245765030006,543218612277367,490439904563320,543216462696569,208932176760954,204533591281787,208931637792892,490441517404285,486042933760126,486042931925119,490440980271232,490440978436225,481642737930370,552013629591683,244119770468484,230925091967109,244119231500422,525629111111815,512434432610440,543222907768969,525628572143754,543220758188171,244120844341388,239722258862221,244120305373326,525630184984719,521231599505552,525629647851665,552019000922258,525629646016659,516831405510804,552017925083285,31947657366,33021399191,31408623768,33021464729,31947067546,31946543259,31945494684,33020809373,33020285086,33019236511,26576785568,22281818273,66311590050,67385331875,65774129316,65773605029,65772556454,67385397415,66311000232,66310475945,66309427370,67384742059,67384217772,67383169197,60941766830,60940718255,56645750960,302267762492004626020765873,274910391472306,266113224183987,266113223659700,266113222611125,274909317206198,274909316681911,274909315633336,257312835670201,257312834621626,257308539654331,556419732115644,547622564827325,547622564303038,556418657849535,556418657325248,538822176313537,279308438048962,266113761120451,266113760596164,266113759547589,279307900129478,279307899080903,261711418069192,261707123101897,560817778692298,547623101763787,547623101239500,560817241297101,560817240772814,279309511921871,274910928015568,274910927491281,274910926442706,279308974526675,279308974002388,279308972953813,270508584964310,270504289997015,560818852565208,556420268658905,556420268134618,556420267086043,560818315170012,560818314645725,560818313597150,552017925607647,552013630640352,30507002302834934255472677865918691,379611858025047785011482853,25962752060549764190518612958613735,2317670402008590994683928187114,3723878398533908715133967536364,290175845748689986590642413,33945864616760112255216,33946116849130403926259,35421892403824187412726,26861702229152078008568,374793864665728548109259004,295012731564574974149791998,2525699939344351588941450088704,2476109802223759500190707257601,3169281252668854065077653868804,27451673835331179581703,394127675786517427570020618,3367337155829698736959615799563,33588581533914097254983533853282575,25962752021863695240977312612389136,311907879299243541086212370,23909610725211147211027,2416152853,6174249238,10469216535,36780085529,38390698267,40538181917,44833149215,3490025761,4026896675,7248122149,11543089447,37853958441,38390829355,41612054829,45907022127,120960507810096,129756600832305,116561923903794,116561923379507,129757137703220,120959970414901,120959969890614,411265404080439,411265403556152,391706724319651455163306297,31289353326164871090490,33650536567599693697339,33650680682787769553212,33650680691583862575421,394124871286943072905269566,33945864629959086248255,200133935993152,472847183614273,481643276636482,468448598135107,481643813507396,472846644646213,481642737668422,508035851194695,516831944216904,503637265715529,516832481087818,516831405248843,2525699939344351588937154597197,25962752060549764262585005237047631,2357267556681259372349974155600,2337514919485463383937099796819,111413072212,101210296661,229719520423821942130184534,2476167837747515523381427867991,110874169688,86178107737,3050428136091370625695794991450,220047817025446136090661213,37635807919851809476959,379619974628471217820340577,305892768649057683332469094,2079965361398734984301899256168,302263925118842116449866090,111947714923,111411237232,86177911153,3060342529211794655077980967282,111947911541,102821106038,110876397943,696975387951878086046353748768247048573305,769333375979693089883496338495713599148930223205716393,11463938881174008762305743149589754526214328749,139587144321126226558567657786004550357399794487737,16771488997887850175413304761042713006115033532,3733767402735228284338795844037,127827432836141223996164468961173499028443336654546524099054062568261619658878889525121496,93912498095257814566190700648426155887631202456025,1904777181686832581521264253470325377963807041104913023842863714017893786496307698,232516413610834166552159646037937451815763487785682050528534297995106596295167]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 582050939565492473807222069903425261368423133889946476670128942616833047685206027021647281935382431533838913865095118748324675921911484478178649257327791507946557727214425068535284556788139156110112007709742338793261775829646898874804191801318091253698223592225141780898660058549721216243337507095139675008576997465772067759599831421706862603962207690857036308883743701828867728442025983995526746822511634152586438626891068846891257109313751258357366591015226140476728361343782967309114377303677362009740159818327528374290508627406668546842553084295936874243213707184803139033812312059321416141629228067998760978634399799679438952034102004743056541452540005551618774638883975216397524201972606401848883101728004360648609681224105042606394446007845395829038645982409008005830158812662188583944413140141766047234401079365689924881480064442134497872947025399850056233308599597798594398216925251421207612342893978296051196467795131728743988406030111152188498136228406172267276883122165243081871585806043675915995620123595588899065192646155603489467897860200793283031624356730555862806041805613332478274631348226761553724478553487066065183183221053559155822436984903635852387152294869986653666192269569787036160060751962784895608877427794823973305679568108783211657812798252881237203074474688889912425377926726299687799105913999465245894598437308290113300133401425982191701075099148721701671993200235051046492622171787278251861676570594173666196795418784166934972042724861127507477251905493270364085714057459242309187444282585049032882354555843907853823363340208608820017301857927302243007203417303466080397413563175356224260111025079532627370265273558978732923083943520313672472857617919912602473314366310743556017071180175993709991365348741613210444694858901415141509892448306909144896767915324988781131335280860994816948874439029319651420825709168113634170449457303599074318310993087009061019318362340890302121777520745028867547428923931394693227961532924996244735907279092797482320792719851917197910949373236954318847750122396895222221614358817395973947432167014569961294632716299211152013440181494258390589219543794875930838637863941017034069146690334107068341736986916843385146130678675149177034642080623029512954230842046075937372191646581434681247675123504017043037141884412090293377064110533126740482272157879322435216521070564813914281815925905077134815743487357375403057471837376474170856600680025881535557175352320326466586084299138814311010823376370849748782794190470400674172675460788821277638129677180228841373748293506484707310160818519552172056185093295091593858454141991369620501436320071270809069320446029191517614415781724429267191523027185978536140346078353128142240960308435245255331646247010803149565227965225795386055783337441890378203629962278433470281117630665344357969495672695460244045926918298958477375019117500702116433784199011723712142234003823209174088408371226239595063626259574529183647490463628227325446812711870277344184543916974730920619126109500493916586262951037533407561487299687721422358034816723583490808807768397429963344404857503323750643916423587896648931686459644862917996693980214478868667848399246419400239904808709465445788288699532918670191762247190130256779872371663849767927621922846856417170622148368561231414679297823751362983031577529201629663210702671930039496902687767078548054340042787320825339991733338101551255648520732364310700442488672136213332976322985950333894113915713979150404732626851394201623946738248545213455212570452045366943423489141890142230911143719218107368265154515249001816652455238558728790666797402166429085667413460509840042971923456593001455526057837043138031224573926297928004521540147387877081787698062911027120249660670671628655757145839624112580433331633881243212275445249839056450975764663208636973165042763464132453090069245965425943345248712156945522520954441368657309075421396849330824125292490570715951804849531370875461601711024089093229383763207153757068176611417587247179368163408587336727741645000070059571432727175801028924627048379536797104747013840700440578)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [114094936641,461828554846805744978694728,473913975381508598435877515,494455678061052546466845328,2416735834053376898483818205841,3723878398829110705291095970450,2367220645020199975997378335395,2060145022143449308805405741750,117296390357397353511685126152612004619517305623228,2476152119350389026202514690749,2476152119350389026210031047358,113021457096,82956423881,3050424500902124420003460846284,116243075832,3733781910583041524623104545530,301056917940763964056212220,769333375979660406160921981082093916977029791144514309,696978715322273208257674721511243397075719,291385511383846930658562825,36750364204313750999819,461828554846805749273662221,295010370147117758516138767,278084965896596592349352721,30586784912573650032239340662952722,2228553225847193157073919120148,3268312835528038054057002472214,291386101679666085457367832,3060342529211794655077981491993,85080896343200216257398988732896514845,2198811229291259196762999067423,110339330848,102823138081,116242748197,102286267174,113023685415,110874039080,101210362665,30550979072081988686636,102284432173,3773395991840173693419877045038,696981374102783336584288512231770890441519,30551231273664879989554,113021522739,2466273990020326973536880857909,110337495862,696979375635865440794415236090395668845368,478750269027835068952154937,484784271504135513069196093,3723878398533872666537954612030,3819501137640592192,3070237586602510439716137669441,101211738947,2198811231504886504404969624391,3080149578105511013968670102345,3783299521305122794240196154186,470287788290532664729211726,105505985359,36750364151517326021456,470277161668759962972722001,67797605706495997883648211980384342869,3070244840157428127491185906518,102283776855,85080896402656397139494066357909394267,302266581756288517379789660,1350384004144521827870069290032077545411421,3723877189608053071708579173215,461828407236833154376340322,3763492480381354750471275680613,10304702164991478401066422056653670,111948764007,301056475002715806500066153,10304702166201142054406405964436335,3050424501049752422387882791792,111950074737,102284039026,3773381483992414502928971338611,3783299521305122734857978090357,3525797111177821447951515521912,83493557113,9817300338970708342938067867997052,116242289533,18012661610908095708789594634654590,295012731672674566863459199,3723878399419406515654096589696,10385831768338971542009828030419842,3179178735880328632802003260293,1881880445346907620353327534985,32616672055589132178316,281711300074929634634568592,2466266734841771506305476989842,1733320387077744279796490441620,297430878405763610013012885,3050428136091370625695795516310,302259054439693164347757464,3773381483992360453135567819673,10304078169458791172989369094706074,114094805915,23762234693481031799712,696981374102783336584288512231770889917346,26043228021892487421968038046602153,696981371668389068341547113952125842887595,3763492480381408740881655829420,302266581756288516842918829,304684728327017044555895727,37488324078818037896116,3050406367162458202950262494134,37193104116044647142331,3733781915305984538622387295164,555392668548685884668290331002590109766590,2476152119350389026202514789311,25151356598886822673028004585444288,3070237586602492414317411734466,3723878398533908730519077163972,250271259267002911275324358,57159562523592106204728568221783954378,3179170265135377921183987667915,308312391481982579375969228,36749643318274314441684,86177977301,93912810180447405915557659064852428691214460818408,5076152085156306947050983006728498586241855144035414741995,1725642299075088604153828024712198412189086129119004360775716156150783]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 424050977295869920703609641930228810911341404892553059142283702144901452725900255869678152758814440597568433626711449116803016476603500927330420977458741547157074277776913946462429450478068278042761604139031676150553544179758383917812435201289664842768946686513299442463882703077544526284141590277720005298863974655282183692109322685104451644797357220241517579543503878900505815536399666876194508234177310788465976656673841472145352082174992953438707773278671971938944371369850241807321141805731365635748083291732196662650576593440835313697425514841666346232985003545668513590126544655066275142284426811063097621790137092512677413161945268902423327530377319966489553208011689761535689792861601482659412009576450768424218792293209981043397223821708594985486851138042035729463066059356689636341415862739252680519314526720450004598074479585263773722879877489159889170031360570976071969488799611781859350011443527710685189639649974411159743497814630142052812373479153610603103002701070593863549727346927245524961922452793677286671520668560432743817577791678769923555298726612333135150365178792119355897001757305397506474837444575033130613697262392563414475768302763786805598981326883514599940459016735761179266438792120937573253449375015215132903371151566296794521897887460279524107458252460519622912440324777681026739524636435380476972157941847634733062505982597235353493528499121046341591668037157967662833180214223994313117870872408847626583013812104148103604815562225406462486254255642110027467773011749807784435289056925445273092870066140432337829562633375270010370819148439312435708428640295561352062754037166163012093920393824742119513225075328060973632575743988237169499698569737877745741044990788532676624250985625340688097983835220958100176771426785699910800458768429331966843351915220520460630274090768971638852816655324822378581239067085887437381914993436546341980411130077441158312243726073155623203793124181601216953158848227987924405868681208252130791637181837586805850312305199834230233595159829347447167752056431171226205586440715155058456507572583309647196189951866689781437896317815611634669908705843787906023043979160379084285913947536135996948819912364824614825209792178373742838527144701020126616732073436596398511235276021479571359767037703029387045380714966979274798617320673777163837022530463884532396526521348103927335354352315655736292439575383910155299614610731579395206299991972418226801300122058415199890577181104617178836837501480637290963378165026770130089556620158279720636555524623485809885462886449687356918583440960430503423960336366552401173757455633710785516301503447866162605738515578071990999384761875862176087873960555605025057139349155353812507637368396836166931395893795570153973422824868759986683829985177921799324912970104527801158483861239225051512398720258258737691196050681759429905821945130541486344454592077054846402931982987397094038449274750399742548240982291246549310447729787849662180439322027043853483182330483959611679843830158112178455404437379395668291311176739417427120485303010330413664114585338406289290268725531988448215828808252199252562851226054423460908882410666403622379371119373247743113165364597403250078021992966060040321530763905401764985517457171283036653044810933899028414874642862985385045742586330669978074969066324692)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [24989077542822864908519858592584731,70456386216624323759461067773664433183,111946929184,372358007887384040822150178,43204940494870398008804077117526119460,33060294503524350268453,115170382886,11463786408084605601213646211310297072880882727,461828554846790351815906345,3050356800613450062417428124714,3050356800613450082208637424683,3783298311641415349487571768387,116242420804,3119763659362643182765442077766,30506011840789780536677421177148488,479948568225676996370371658,4288379048182891887777912722507,30506011848043778176238361639556172,155536471362534848331535625870132581453,250275687080264684822008912,101210690641,24989077512599129068293976579413074,114741616916614465504853168477511819004349599356003,479958604479581744309408869,400169500385016218778801254,70457359891139638563532955323616924777,696975387951878086046353748768250269406318,3060294170850303987673679402238,5076008401641293174260513195187647548078576028559711311138,571733533401487125740041675792066562626894,769316567060456177357554353807960662564043323992217014,1399409259674658869950084710455682775782862,11463960632656550320587775732208013184131700177,6302367047788202357346617274984162665172404107773077657085,1251252217775321363319795606952062758947891375649658367]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 52230822442329558980322902518135922212729738181750447667728359766515840216060546700696018043343156801983962753795678425350051542235342621101649041557219846634092436217978454674949924586353644332657079669366957145848428223161161246504658636695067151347681336561084746680656953913265099280901081040485898682245818546651027781212470517329465603201921197748870241588018468622341591658450470092728839586884144740716879299825944051959843406783421182633819603044506223095207817336342353429314916279690093770356924326799074463633787324109048190792846760885832764562662878089525355367343711971524932595893352178171905647569312608886865938753500288552545663088360602504904845182371414861554264491113998209191074228394251406438612553821457847120696669910487406916708582526529160086907764678940260324976911491687033094383717352603878940909116002639485946473281628099366869489659471227990646301946200592157663620461768278083873288993888170362917897966745250010857169685650619699971816885921213183839811657625992172080557570925196423996178337887638791716851819274291458955851891690677975785303411071124021745406707565787873739575834418998872142117728593539978606929582331335319942926610683922881174001493999940204838615066269609689129280858082191610032643911168610133688828700841844865620202920019783075972661868740076254588528988460476909054156055403627428168133711049301002231513418766078090286084070841014601313205617015930397958399296231966804408686299073889366518746068333339743143857691989342817605168951945903762798704467929965914221078389249102227599183523960341411639623712845932283609942476715017164510027114803331423232457970285356346065622447748952465917495544781351583504987569712744812431137391131304761027250319673791459722282026826378223291155080116125595464347177221122501244991357840234923250965726454313760369456261671907378151656361865098947452579021027950040005051843225966503969148214086541048206213643543174563369405865332960637927255185330542292610856352943415294851135634265701649878272466085050912681908066796392498558827878426452593944797288772905172316620282922640790668844506704659815896044799829757713492098076727823048058777920440399898958348081783872053953732598570645526487522810464555897151129014515689445482717701231677723020744344043520209199816837173628779360205966309864760707256222197685406600259821023786228814652941933668590960618027900347761824992931156536408943521378943667084577110989157599150069006415311703772691162991637496335444771716431574402840317000072083810263948084926384957288999694067478119160482070189017639094547744233935632144240779136509200540017557558737348440357136902279924066124326994689762009423410440285417298291914470695622072512214761692268766657854352336095276198321180170591335766599308442182094504260857818563030588308050168266761892294924988786731204737490069662560089197191665581282651938440)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3733781910583005487027845076623,3050424501049680358194627778194,30830520495764186410572067213317780,116242683541,3773381483992360453135567296150,30506011840789780536677421982455450,25475914766627096899847914417198747,1257898213499594034883698890419,3723877189608053071699988223669,3723878398533908723922275440311,3723878398533908688737902827194,268405146651490075718424253,116242880190,3070244839271966393151471261377,3763492480676610742045980366530,3783299521305122741453168023237,115169990342,3773381488715303467134850045640,696981374102783336583550534367036677166793,5709671416650001142840271284790201343992960715,3733773447659456241663342319308,30506011840789780536677421714020046,3060318349957280364977865234128,3367345621852282965716307154641,25962752021863695313052498836362963,25962752060549764298616000473765653,253892933046530587658666959617190631190,102821304087,696982703330828645146361929322973008729883,696979375635865440794415236090395400509213,3763492480381408725488492255007,30507002302834934255441881071327010,111947454245,3179160593728676871368181159719,162184964378319173067663356096038967080,113021065001,374776154674522877107836716,3050424501787622185336264857391,114094020400,4080405121582948001594859853617,20528274693986792055417306857510706,110873253683,86177191732,3179143669062061910572315121461,302259202175810550217938745,571742174032912832430850755511723606808378,461828554846790343225612091,3070233959825105641224507955004,696967412583903376551116235834102146799422,3723878399419406482655862363983,372366714822651027402135376,11463710174864637415328973864183651337403406164,4080405121582948001594859329365,3733781910583041515824864040790,116241766231,5397335743342004957008384139956039195459458904,3080149569840360739476367480665,25962752021863695313052503131985754,388084079850297972158830427,3070273863969513885511768938332,2505862675569808703868814104413,305895129976429694563030879,3464757989264803248125348032678975602896033882206304332552309593904994,34831632655246777522020,25475944477188039748974511996180325,3050424501049698372594478258023,111949289320,3070233959382329738058779629417,454574557099129818909022060,3624823851101936661010415196013,18824344290380910050531342291867504,696981374102783355927101626065837685217138,83086648750900355681845256572353124212,374784271350003903954098038,2347400303698572666690706478968,252695751842387430690396026,287123632921345234632269049637967239037,301057360662648111433389950,696981372074324490308988527741520248084356,489630011036498777707059079,3466348180898822679940456748937,9612955464063916838501131592525276676139279777032563300238,3723878399124258614864468776849,3783299521305122770042350180242,32470161148251430590356,25962752021863695096846731642181525,454574999821002989960435608,379620269776376397172643737,3783299521304906568672933287834,30992789678531565930450872033056667,299849025120578736619820956,114096773024,23909826915584906827691,4576057476125530029,295011108088938300936132526,33649779844097590302640,35420667275173707650994,36601258895891119216564,26861378024972473800630,23909718829193849739198,2505820363166608626787749042112,37487062721259958671298,2545476756826886822871376992196,34684040540910610683846,33059484033738884519880,4540129834176255946,23909772878986988361675,32321614270791040505805,37191986873674107361232,85080734133492973311210014730942715857,256314707179050564649097170,37191554706249824999380,270826244341085788651362261,3763492480676610709047746140118,37486702611429177890776,470287197922664710911760346,459410703171527897864083420,2505892906980809658449489991645,25962752089563983969364899496499167,85080896402675740690495679971961870305,680637185043761743939122031412482794526690,30506011840789780536690616122513382,1125473186451626877995780006771354576774523099680020465,304684728561435151883966450,33060384698677232179188,85080734133502650030519274997690800117,85080896402675740690495677771059337206,25962752094399687247816819125557240,374785156793719442012575738,51628990822559898579648122077944190500646784123758562472400891,6302322142054135332880434634082001218721176934520756410364,51629113404246428964977887284885379456341192941631010359252989,51629113452142761515822943986871682780895570960134778316429310,6302367049980142602905539763271645013792115660023234074623]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 25894198448163092404374046371321183231319649093928998035970424487721136735644189523927069326673958184960088763480750894598635313824907949566947305858134740794521591749594833587949495849168513271017824583705865403935766900716017607455799071367300311314619455058733514655312811438905617691363021917199638160598099564534205582424986588699740500003043697252526802366820736391727414819901747452961491690011117137600333570269690811579551580294036536910238465802964308258593467122384070044428129680666301723492659235345592320296891057623450342042245154516145803044250660681326095841672436746458500611897273363315194544354840217795212037901903584739926579085896187043103570694034841383381462514678315698058005314202652855685651536202685561767518767690685386765623570028557190629881237731278114279508042998027140560055476805235786698215630890655044046919536098652289439416060264652882387410791902003165133842522776662478362282104629332866570855753521099914745780579471081659950198455698356847474104484750772526389853248069346288468218381766255416465452324823339094109691931289792800999880906347221498765515243704595328835475159552259314660601932537487959118559477250200116104088534104375139185263599983009823413894972683752918103166757183326799562116751998557483815242716926539711885439278394488672618743534044200798257216806632134973936032761022234030996843441488271641550946784797221835562161232507610353231128677491863277198474118563581645401610987990247586122097268564038656581836710117291170864632676142105329835092748447845208796544762291867380137590081773521128481233224554078928672193199377406139303993441743499009799238406692820816489042910270350847255237015865027367408843498012826111215540606078830867461290311044878052382508577540685784406775616744973244930877500118502383234989564256969494484495167471639725413411534142897340356939003065283309271007366496576138582704860619508373091188559973144984869503848591132765861539161678436945280535894872788798325979697955014597076151564329984571288585356806261113222093357265560420240296390667720851929859663324380470742804334239909585291489643411561529794340432277254307247202898707709023950114552555772897479366365738180841495455933560463739332166942381399003356730197260167360863585491175686714819687189753132245043171862707264716160523550346017231534413659496880788449334133108828879480739418220678804811110800710084539094196860665545005006871300959427172280620563107918495020872558155582730600032797559206794214832253405842289665751182378643849575407780815787973250425035868214111829451072097880340042963249685497667629205828263727940154127958794183848862860048795502667494560723912751029104354691534056515233657635656902793202371424693731983979592960423616353551543697879323377418461949140166772678327183374625696660614037279552696350921169388008893859482856158159598234217535111089580623044410087095185685607492156309946304031587101338449952671273753578589429493843033689042316746721118972359914446174804931984152650885356079438284535708660186404627755139835786390264667106613700141126971578108757690515164744428881114195177333917930422093710855056181895323712928082628713311483182452601054183205667191013532580701733093342656854881313402703480089954433215271338973377433730889855919438805002265450435854199066217819145123683609493553371135599689534319393463491280566812298010760239305446657228)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [6302385008912262125040598650150869431477861192122322163712,6302310167971042274831237546307034487877919896214678312961,51628770125240159304171615673593289922340390081369453026908162,51628377803391831108025522473183446164489212968822442466514947,51628794672114519291834547691411356554694283266197036968744964,51628990831543750125608417559830831794269786464804676469823493,51629113404246429143503634912588822667327935215720456164513798,51628377761482540282322350283376233779722483323526331694880775,51628524905002994255499890943274828135583928628726214700603400,51629088923226966844720213973251504802251174870312431601326093,51628990852497299100021572698117061240919889274482026343602190,51628794672109037679407321561779620956735061260617137580709905,391706724409732243803740178,51628990822559899516333866924571534844491358197682936116189204,30830530399284500837729461193283605,3763492480381408751883483224086,32174472690159508330520,34535655962384952006681,31584104809011551475738,29517817253581004347419,30108185121534821668892,31584104822205691009053,33945288085635041663006,406215605132538870822869023,340930363831955191593768992,340930363327552033328273441,360275538129070279925766178,442483380261475680100227107,336094069753274360757032996,336094070185619924984600613,336094070185633119124133926,324003335781555780356020263,355439244482743809409620008,423138205676134613663029289,308303831273901293110204458,272040779628476411782600747,308303831273901288814712876,253902021312832249476519981,282918750245189330402220078,372364058473490014717515823,454574999821002981101967408,374785746963422407639734321,1257898213499540007081870235698,1198400920284492276967687264307,1257898213499503969488221247540,1267801729533547841065361479733,1257819624170995367112986007606,3763491271455336935668464654391,3723878398533908715125376587832,3723878398533872686328894494777,3783298311641415378067088447546,3109856503562975099229216086075,35049271596843900279592537636476988,67796956609947007405797159546214553661,696981374102595161235098419262847787505726,493256788495342665231177791,493257378863210619048630336,4248692427096181505826641582146,113023031363,105504413764,105504938053,105506576454,475112864947218479671547976,475123491568991181428037706,106578024523,106579531852,106580187213,107654649934,484794307758040261008234576,108727867473,489619974782594029768022099,109799381076,109799250005,109798922326,109799905367,6302322142054135332880434634082001221229934128545255430232,6302322142054135332880434634082001220049342507827844126809,6302322142054135332880434634082001217983307171572374345818,6302322142054135332880434634082008475079999721499656493147,6302322142054135332880434634082001214883407446477684185180,6302322142054135332880434634082001219163898792289785649245,6302322142054135332880434634082001219459046697469138475102,6302322142054135332880434634082018146486556638533054142559,6302322142054135332880434634082001218278455076751727171680,6302322142054135332880434634082001214883407466269968210017,51629113434176155174453211450436627392401907765297799660607587,51628622987707476646978299923516516308749691402221803105720421,6302322142054135332880434634082001214883407461871921698918,51628623005671524557481645014576473919431607202658570806270055,6302340106832885890545524802331853725969569126669612259432,51628966314604232049122809049122020962719394922626531976321129,51628622987707476646956520522399754000688842922198844910082154,30255578934535570724971,34682797512225863112812,769311085983241383497877232354746391478135693509957743,299849023030893115283380336,37339633152164432025714,422944893955448308706315562046292394352316659614057818793977354358,1267804147680352996499180034168,1198451700629332496592531134588,2505892906980683546669371758717,2505892906980683557664488036478,276876482852898319552911487,37487134778853997385857,37487135036140255418500,1733320387077744306186111588486,6302310167971042274831237546307046580530316952068982872202,302264662988611679085828238,3723878398533530386369204689039,3070237586602510439716138195088,26861197825993812514962,51628083471447013875221131475343761829426745270960632408348820,2060145022143449308805405612182,2476148492572930182314990344345,3819512132756707483,25962752096817538851023880478267548,2416735833167861145145346496669,2525695107773648276458404780190,2416739461273719756116578146463,2476144861072528324441068771489,51628794684087140883255265985580927843848769063002666014382243,37488252071820866033829,51628622945798916973485427357602879820283848797920976010778790,3169321156518168458377012189351,142242811982918922467914589701793061032,459424427603199320989243561,1742414542274605278140960888175974121740461,30831778316589461103425851427264688,28383135627484355588541787425651979438134242390784692483490622003906877617,3773396000105323926129932507314,2228560484715800079741590739123,85080734133505068915752721102109677750,422940876316026670693208430121545518307343069337365279658579630263,3464754698255639559863067569134540361307424141967663268116776686491835,51628794684087140883255265985580927836593738405788994202015933,286545674791597047582169279,249913038346299138246847887147439757506,3070293205454462146271476521155,3464738239393147059135948685716815619535630728739996830482621776828613,3070244848421623515705372252359,2416739461273719753907621894346,696978715322273227600782983254887592302796,30507259808878185001849201125791951,63810651965122397204138449283530168531,2476164203885642158507327035604,6302385010373942168333089813339686549792751446080626137302,308312391481982578569746647,383169562539996314090547665756871221550233069853808881,10385831803404903968651367227889917,963764743854241134697293525028045867194622,3723878398533314149815147075839,3070273862641348312204681222400,2476167837747515523384649095425,264782796933714012697237763,270826835087190140470204677,290175256011325970941253895,696981374102783355927101626065837685741832,308312391481967185406957833,2476107384224384182159026231562,1399409259918295420372155219907279434946831,2228558066273847025726294825232,85080734133484513781951772922246633762,277154422952952319775224271699651991846,10170294133399294109311005329875657360950991177,2387033735443474937917381450060,277153449070441320806481346283101100367,91546622290,85080409565402373451361176314947869019,696978715322273223973710376501422668945757,443691420259010822885677406,212794558696989165732796767,1743228743095269751715900168544,2387020430027524740010880538977,2228558059927122110506181630307,3842681951956134581177951197540,2476148492572930182322506864997,3763492480381300674281539541352,24989077562165678022353925388540265,10385831797359241744817104956594539,2387020430027524740010880670060,51627593042941652284352665546436185571190460748568905305594223,6302196418201679690495580765790297245314724865188780349810,37192005138780329482612,4090308651047897095818109196661,307100218566825491315857783,3109858921414632362678089488760,3169340504202357646005953632634,26043881727984345999176293940337024,27599608148458812938626,19148892559436573398894741836929411,317309547632615659758158690172641915485339541842368904,3050424501049698372588841572746,317311739751245410837715791247498266083292263993186703,2832520458062155433599218325905,26043881727981984815934859117730199,22392978635996709780170508754622874,1125473186273193690495435806302118689965776031868656030,422941679564303586308460168653220766282895228960506961601087445407,1372176034793146549215846477913576597756320,287759176754973586400647585,2069121502376488532258625379062502541662628,31878856388623303711143,51628598500707185432618694987435559567547767564988098687572393,422940876217955933716751195692018456850914747943935790513005042090,696982703249649489134464017534816590240171,37045314008291889781165,499305107644886658792233390,295012731672674566862412207,2179005401573027461312218012082,924931777783635155664132792036547576456193129270417849,210649694735849424958978089378917738646354440598087527414064355777,295010370201160965587343810,28383270470005028731064196712074292212098800774869944271764860191651436995,85080409585200949090504828480282991052,297428516934256610371115469,2297893588806168727225953851854,276876482852898336196401615,29694556988227655855195027222862288,3464711907703981736257742930850986729378728214592073095744787173382609,422933242330383646920851545473447602477747904290066312110938560980,36455018197933184129494,34831632655242214119896,277154422952952319775224271699652516314,3179184781248089192591434488283,6302274246452692298088096633394048850509065828922121558492,2377070970384720549893314714077,32764840562511371803103,25962752021863400093072131648690656,2179001774795568621825156585953,24989077512599129068293971209984482,35130401162713955124696289229969891,555397985947615214664174516283795818289636,34978918342278345529830,696979375635865440794415236090394057906664,19797899952564673418709661704133098,2476109802076023400422259464683,25962752060549764262578405214034413,5709671412658179197272943989601627464210356719,5621828537964609994258078010614387685376497809339189151731677126662655]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1043183585847180995999187834235409891385980215980919799716050450897218903846487179476873023260259237261019304988077147114794267006027100494758517706527971488405149348094145881130758032714206875694835422614434212364902998955514056965576983346401613764608987612243813010274688837434876530604798728998081235717032922563765914823942683743631749731163428935587090495838196369160062954633796498681879315822970042880016034180929673734234937234695223035463375624764994845729640328120486226269277607397596851446879256912986085369295560827114119584799104091021063219054137835906206274784916476573701655131217619299424715029599403054778338668961048187118902487181304929518576619829882848039716361222315083711391557027272493553730703545972845146154881241398063846356149780594547095445006660447185908733313414066438765287822968759494623612914348243897390140648618404377180287531936152108714695385498022256627612393102314228945419412856953201021413187380687341679665747668685794986282826481759525256208180680497249988078265640863036568640826897487156603065165736970577882720045041207010044431614918394185468389342591952490271217007938685784135007680464600653947117505709434956615796032270238288844107571563125493331912462629461785941729718012124512115261783842345579544245834914906513612583226986183145182833378958520516196151040800072834319070487648253089517453960552486365123353510912332406443261230702098841352278869402486641702710839691014838514816594121014288291107161392950949248355569639438133349446671131130450646989620407425716900877665627319047346276103578471434363466008584861932090815037611462963000226057300404859193429165621295687698906578729440233705078331781658814320262403718604808446583777344827283290440300237214776013154207179349551075658965473102173045925396901808319793325965673061119418946326399745923988763558996799207931963944414881603245622378820627438044854223047297772284559281769745231083857736727419202451518663833254392814503898137650335223551696480969654131434017985755081559861569841810593996954282008811875961130572725744895792742861726114361673432597301269106586563669206811385472233806082748477212090392062876002128232636186394340959548537934284870994143476659437773355587527421550765452001398321614075836528043049137003772531822047023749974682487936445429426902283575455480159866481644386244642301376530852082643738623084680069544315357391043612718675417147168256357316283632836760821301655327069666702094226161836618879712479850918388925265478734142886032769188302922411818983375907711766895516903904986446462994594836385575483019646794309384502673979597973739895956950556478240205827977250052849916334288295686735340414809516029815472659856113036826091993192392773279042267448901778382272002272240892472951611811506778573196798352751364473028838231491051247013561900808457916685313889383390370488712035505677785835224183564476704600118687651716644460370038926166576321421527472398729606777296813633845040691676735744558387689113151198670867856802409502034785959760524539467441687917418190307062083549253777527666139629911779519345235896446352933775506667072645550717866326789103268805505574217112504914647125331625568814276347735858780638108587840326349878046006709936117789612926229950879613593551688473969529700151053934711527161421193458600640686655772999124496806189567432927202688136631115094015624452168451811451352653215822061369203173012770416801244210049059694777965361494948936632971482053349273089840780146063872984570223228710209904700850297080343785030035359699277692427176779758020190405959929623033303442369731571300324516801070771162603570461667155647192607405500028969183070066355840955850300023844721217663326480490715014251040138231869398466994090677994763281747199739933993050366852744574)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [14317775396168736609713656906336584863557294597,3109856503562993133419739552262,1747811206639388179090441706963499981150755,193451598171349688572156452,3783299521305176813237878626853,28042438110221288938023,680641837260320210849177688211651086850605,4120019202840044132796371835438,3060342529211758617482721499695,1747775316915128980677936634074284507208256,227305653569578170133060161,1862070986719092325309359888964,31879811277092125317702,2476152119645536931389383809607,295009779833293012843764298,33208084954392925542988,2476146074573644942872926820941,67797605706495997293460516603259198031,2357323175976059072650696006227,85080734113695610434880810926968805974,51628794684087140883255265985580927836588572470747436326099544,2416720116099134423836301367897,276876482852898333780482650,362693684952231313743911516,461828554846816746537982558,502932032605588156948683360,2179022322549951296406802307681,290175845820747581702445666,2270449032992933821782380903406934020233835,461842574372319363671726700,555392668548685893131951804069488195934829,62276107467147748232643990811998510291053158996045869745511027,691536856231969060364920366684918390987381,307090477604956506113710711,51629113404246429277308106103772561516542244851610625200396920,25962752021863400093087530717977209,28383405259865537566214787812665518077296958531158653210438730361878125180,305895130084535885419649666,268414002169590742817282693,6302196416374713413617268743461446013179245554225785379462,422943086101087701734577362130972104127064062058237601720973957768,454574999820996384031808138,167500902667128020416826783050263829133,25962752060549764298589608973474446,3050424501049698372593137064592,2080011867345974132072969990744461946952338,4050661917871631396599383661204,3050424501049698372587767831189,18243686561005654557808087485114705637470837402,24989077562165678022358324240226972,24989127097901136785827552086334109,3763488853161210035830299433631,4169524714710469279939035863712,3464762926983458011689515840222643639004603306604010128316121260268198,28383310909928243431243004949570206316663882784547260349822792199904205482,51628524928949698583166735258042204119640225905788669417265835,51628990855490454453275261874598207778326083741867131186485933,74445774203715787254945616538280204974,3783433726238289540885537299120,27599482034482358164145,2416716488878863553430177356467,34241282748907394603701,5709671416650001251754816520731342320740637367,32617663014660034665144,374785156793719442013100730,10385792168764824173152388099906237,83086648750881012868731422505289915072,3070240004454149668973682399937,3763492480676610709049088318146,6302373020579349669830920511229766220458008409223837555396,3464669121371492696739397213334907944365415301744547817432355599325894,3464669121371492696739397213334907943959767109671514408953410573605575,3723877189608053051911195859657,277154422972770233947747054236986677962,2227012519653604516969650643044061765901003,299849025120578736619821773,85080895838114635599865756829499792079,25962752096817538851015077942565585,374183153098463745821511475211967241250153042697919189,28383270488110199274443154895532451501870588395212004150726894889353910998,577178715886279451109385750502753301633752,85080896432393560500852723380489984729,3109856504005751019983640271578,2228539924121150308230227040987,24339485793635942417332290862619364,3050435381382074904257051630320,3050435381382074908655903447793,2466267935355065087440246283089,6302196416374713413623250269531613446132626998660349336522,1881893745892394892673279040463,51629088947162709642498134133764875431084103849460579089816542,232514757326530419421854517324278528814102450576094346718125104147695148506105,2505892906980809517703680072699,28558900518836120726619945607928828,127827129182916647681140885868502562442814870226991209202525505565036517554580381649640447]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 4442653882459281837044437205772245947012953888608328399432731498498587091448106079347868765327722766573625232441952473642419038570597346170803576786846395996225496602276473108699436661270853559229217321130586790664259699818276800230798753434011829268333128557373262839942979032870118670163938357677208542810642058746801464270117012069658059210132387896666029571328817906117082229528925971400658322557978961791769250414516098840819888231116106294647748496425701272944080003904185026968988488043778426960921330916521819717666812239559446119437537023672162322864371001061422940148528551341207418244240855582737685468490459677318979899158365002787679149955977936816052002888519235656367708397153125385175708474602760266082264491336199088462694529500140409824300504394569144862407024178764521699606041339006534883322010189571392154633210063723309160304439289722897835674024143153584508111380272521036531971362595793348547790248942492196421522921653440855001617839769059839038821651065743852445211180256288320899113328652588037062781027895128931809604207769338404178564861402696527269604763522888850564530291264532364999311809519473372750199390795744019488735650113153133993380693755699719927500001173813834144573979116870353313515154225687584801296465989087614874944203959629053402675300885709291557165876319143683041951257869712906883320598767536476266620889551223700999238417924498588156874234249051147599282238328236827423774872919261947350493164848295989108665437046117036549304060351519704218790617766762563233758097013124763242403115272323172069381595683949727485139171925442104022762274624213151182171650776874716328229557166075263160488855134602575427346795083818265579622206268873322825777467859736822700638498128835339776507126653824836240689310547961239386223163135126336288201526987007132131120276306851226906928836523169976032087276146186156891127734586215498830385723952335455250155278383066508897915037127663432859978815046935239952352313441719038234543241268420157458472089113240340655314174294677071655473420439822794776394898313774310961467754944324499279990152564040084667685474090381229761212887240522873730748601136574181042489474838928391907105034884512159992255204666154754557895105848068780205022341558840027233311225069935112785901213429615071411227651654019484877068757036107898747077357131392928623902957491938211047951818623825505050595756351130492497161669085780527931569252721414540139014901460449287813314370152229620032521028134531817652295059387995275311826172222904601359344157554606862725911245503258080911075679456448957381729745998905608537636916054715500370573013790007824154742246725511313115505441587544616932128575588063416818780342397737764642307930960996112080772464536584252201583350874637507819704785089139987041207749097471228462884253973893319290396868404679977893856613027673282924428460756721399219158587551158072770558833142648846784541783488944804574876274851646265049462856541636041190157394068480966587066460762132778486501173905291721372739307785661976361781549268953581732501109711772454727503754100672077645144551616592837182452762960191405943201774206707846366325514189)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [5709649609331364317484795047654022818803424393,305895129976429699126926513,769311085983241383498931917667433281764321154087296267,51627593042941652284352665547166471161586496245323765793463565,44214974365898902536844484252674918008472383724815,696978712887878942432932536411244400221456,5709649621959030277442704766348045897815596305,2387032521352242679496432885011,276876482852898334854225172,1904771753270243715751584038959600726657258368370299479742872142192573526624738585,2416735833167915194939288624411,44214974365894249751705042562472903095274088570142,64481527938966921497869624522338571712732813491945415402265904,1747775317402065271117677949745274446716216,5709682287072412713669700215611147825574092090,5709682301693920647491898338134494794155171132,696982700328477381936731238784849287093566,4120019202840080170391631830335,3050406367162404153156858977600,24015403015424706445376282373135681,3050387024349290319090063023426,220051063652389912952741187,262368634679266714182950212,19554233678300153756698561294376261,2436557382677474330519436205382,25962128096456822802563099775245639,28558890586300848794977315641630024,3464738238589432837719914648905682367153273510355827651245620277321034,1361275700532760972760074446187065226435918,9087618902005669670419954672147792,696982702843496172789538371354309520530770,2466271568626570575564973415763,302264220284781517201022292,261155133526676650779712853,2228552017806835285576793922903,422945697718706586699607667752242661985283125535858052403528244569,2476144861367676229619079421274,272040631477986096472169822,307102579966246302905310560,204715878727918572041963733986806373732,35049241881443712377145271124761957,3351078359224917351,85080490189924980418096507144166088040,16950254236503935526301952709224730419492756841,374785747035484401603124586,28383081742146616991007524976742353766038856884015902816983173192750505324,204721720121241474753841733295697861997,36601619197035313536370,422938465001627131908518165517585352867774075192930184434302623092,74445774203715786664649797383481400694,7871280268180496024175118670146138375515862691435361017234,383170293290662524400346080925110632539191517112376746,28382946888110827499792254163117353705255457573495231359172380365056941484,10385831803406085208803622436249005,3723878398533872664338930376111,422945697424467438833067811090625074294992431286288562605545266609,422933242330383646920985420732676756487040248486524205740055633331,459410703171492704633396661,264782501767774641478081975,51629088935206531550205489299971134215234216266761164710780345,422945697718697604310544632022907382138301251260419247042119114170,15603942083072243642092730183420543603254402618125751844783512400497183633914004282817,4716002116359124681293037213262069832978770844373472843532066052926632788538215522500890413230871011803667921,15603942074931385511507270746849984515727399869782241074895722352450089585479259561431,247858868476711354845765085,83083646567993365206821416705677237726,422945697326363778974824894642279015385073419953695215987010608608,310731423983107889223966177,127827493544534153179677837899433327462663946887512878837993214203170194363576520432459248,769333739570830443943878025147229919868235689399459327]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 8852683891483241488270818022098583830304183378985723785041122699682952979328734223760957722998549323948911949566922862393450280424696273130546597054907853816557015118675159817283271024825029500161135321863385802738552115071544754269079717424895023669097966902606328465722897097591283325323749972859489612389973569920145039959630147024176746242855894444989778815219262494379475365966837221909360014256730778460520819389584905299363241874223603936179845385884931684774100626736466706481651432486770823108006515204179212903228038799812570511773486643467421287083402957134484333443672362676738002356631675846359922222582501689673983011502233172566349653652635168439474245465445302217299433073275564335707180965263123973051448891717392253937542217053042528091495095281096790354650861320392059265090214497768138370123408233155871091512984116290887824074622523322309904697138285930783010571287073688387651785141424984150094699922613207246979549802107565614944788097610356710757618464801279870771553086852954429786126707957533884570554894983522187751355582124945765417168939828754578965587693393048333885859810902314582135228790006575136519760745819092440792199506748789015209992992834876699735621837104420962077219337767896023217351049043177388310947390246002147758880746649117678116550478426620202186617744613583533072474544820477987019196197503289115004336875856409138688897763171012892998788766547556436584507531256659683228603149006291912045704433859600274598695138744440796189576153013054500833266286468710933172986090191067757440563805333007401393221791108417348026507850345448361408981090390683913086290748472223177811119710885648521342872915690745762978059917613082357743165108984554208975664514528891046986180030207821155080904193935390986751953523177429974389280451080639117211747505705860740037556205052995382107645182902971950552118119088522920177363778829907827161031601881101719345359681279950581822607070870787385780459593662688941545795223427799246172205408166836892198259909744017090975045817557209153563499184153030648963924657253765471337437002694543103818171343423296646217966157565008122975036994115018474102586926534247283646606976485066917286950256259473575120769012347435689748893600534467265320064182389501141426190428151278832741478345877127866273774451583931988869388147778211093825836803135608834810370079683095521737420735268261529054529015820709661371574787560790641830326696882410089593325790588919259677456345065536856303933083719226572467227384080994555682249361537284637689498402174231724206721799611795360670810854425364473753836120971579223537528252034739673564055082789956518959160396263171297477403670589987615381856817039768423154973114372485309402128644288861442957823463594321577544490984963284876881341845510380532591265595134555083400340304898416383853875476926006309545240323082014878840820058148936301156744270431972272481664541448865063983321695106975018588534018376602846406173192954901715616296098852421917446516048222666465272612343194373573310289888039808003365211319379611588690369785075763732760208999580684)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [422945696688734874072494751083184576305430575332190901546110983766,310731423911032702999993943,3070196483124643542324197760602,310731423983090297037921883,25962128094038823589387852846210661,17931749874120247487606912100474473,20609404264692992936751776686382699,168829075640829777483482938736777141871,24989077542822274594695097619357297,28383405307584567126739219940006429619114046895215458216170093557518212725,10385792160306032874741118528527994,28383270479881270343452687665528968503774888336091143808346389938768748155,13738642117996707072558762736104116383038709374,307094018911444295491427967,2971342630513169611492443692694,3464771153301237258920491508454400607975540915169931545262494345109149,3464771147274116115342102369479087906738819974762625476230205240811448,10225193418218858315138164104288279809490052388036397965253,3464771147274116115343563871116418809657023659595341759249861173354468,307094019884355957569658854,20609067540163947631836815053037543,1125519226385022884354370695372363911741072854319112172,28383405238469559216873522413739046498536427120769003024352669125049622524,696978712887878944851374525505052100009981,6228606679126937354822523450935759965095311773012318167039]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 40421444226129681266356074383932386053013229320555702953058902140385009939221371593474764760595069426432517201992234217055857922017874461618391820370394810095719308490086986605923418451314149978380208306206952606734083281118387298689584943125370339250076247286899225232514042249245477275183213265929070152515115318126901237806402605054039451521902721415720165398440314578307743169606483877118118504284847001626402444780455867709518129447705033686419519819470730643154328863436479785814471132641217578429176264295993241315938951166131414040518699691839899853029759511931583054148004332006118128843279157312940696423853867291570914090290657773865611237279279780427102129472548964606488403189008559618936176352069594815627167475032740083308393648663092761877856581687244839726605569156108624962156783430053278316722768031296604686375536831720992007389704121485567161128029364778391822822415529464821985742771766840284743579442368193448680712973198315098701867634762178388777433989750269951792804149275089718978573622102149747999472862070608750653519248062704477207904983531404691009209356350719736966167334855084724469553702518168147746062739726880226802655456887571562428084787472919612882183846843960104346518202619393073737088943947550722281726319440295629529624454688744998803731600442191174336263255168020633095160173937602890623524676516724192769909347117347507241578770967593214253032227023228709090831514322423349274632566301321995628913422931041885799425291213088445044285087906042241514235179095012977433798424081813319282923670161258461314542313408857285459564673812743165805790254574355926601534941418362221238254869980194952225462967857182824513356700237093437566213875352722447083615611633382241623246770232690523513336102323800969811764202896905500801624869792282076356333665239864667391213704759745540196323281646368947943209689166122647712691651579193521468231735794058941923749160275382632270899176752085458864546629211449900044554052689222656695807975130754631376646523852548541955520572440898586069457251226490062603003786007439165854105164479195017439838351452928191223556912916959277178915067029328652124181828900678151524083347675602524295632489952242298352681734294278793795628618073525680837674823442702112221483587083279085087938989561177629273759968112360870531804578707889257756264874500942379634724473998887714687182170000862876891601868236046149651823781835268555724354624137646086801841034656134165292862996601264927136024108970789594158485396460523280145970226086288092103917541302834599260378450408901607705373969384806147406913574237019783720595236448959102980152385608097944457570353087605471717906809366864145169592024141710298997141518576042336935563403729553258502526840450620090988778907160982543252009584401221405646575322030296566195466669267245045941799139509265089865664297815526128784930753)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1238086335248711590374569451637,51629113365324081307677581919090586569285313966974760555684163,5709622378101785280891730205111454588527223151,37487062855397693563346,51629113365324081575297416661080820144980510302668455962517974,4549776740750834767195380836799654388824154583,10884026937243897532069148304843139424945578460,1248238596091295458359040050037803157449192474440966627,6228627641810386209707825257115427242770645382313944883689,28383405273028971422999880096432421164917918885260184708705015062615859706,417995121597710266154601700775097534252835045228854606777539797503]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 42461987222779642889300486108757598842236785945132714605547855829352523246655607143697851709721078708445064904341567357686632010912913160795768188796725630883533450976306291907319882254081573594537563120565529956009651843223867057891336272500127233352507323182923163673310734650751342536113803385354697711886008723329157929632192082951950387764741141603744260148170424459768354626149302697314946581678831573214659208274575911864354616494894831767991813618635651033195283543617827949344879026370892331255482851741677153385160136272611139591462624081246819123888269087247658230646248128202413262191870771004235190743575952666190388564568228972103181868187377252803199526589057082127999935266819753201664685731501364433735764812744399187264844609658547843531335418239299558736491795916057746115247490925911661369636337519722618715560240607885329013711713110104986116654746395354444679380600667386292538746402808202712205825581116946434809847988559941142250456375450588002787639042412589992773530879637683855701635850853877707342195735913011484086933226091131104902248354178519936592924588420532632108338334815832209418840097944629614756337504716909261339127700357071521313850672126247153623007204300227923427965411768005381358721395817033948226645864858572992832831462997936908575208390863903282647926304485862015634588338915731394656356226296766180634908890825962641263256424499933787275724405637674776858127977859487086857877027156588607783376627356090026978321153085869680499729712768213309667019305646502796684748116124708537292965373751374116450697387683665982664173709604055767308014511912872926640423764873738953388885647096534562406618896191678366217168161223390286965926286339715589713487790843795938292365788972601129518614840675588862625005427329790055588123527623161570714813405233139093305381049287692194243748332577055689635789144667378445393988234727446864528045402014731732575841638118066292374579707904595594024570143506275693118579979314531731282099493334219663348157916095744123453749885657364102146021869697852255079707071692902511876965423033830845891128827487160622934660301147758930481272254678861200140778447599255339908997270421040962797343252554898399790339877213347995657110004689304841394452752446229608225389308592726558082249209595751954759943112125039121135373876870271511889431411245927523707732233975193139587522063437785569986348957358891505410823623493841766958103028474684135407766258376020926506921701806490694402245069671513776715579465037828307451173855515757753736101073564205416613648917721181966957532365820691241343051618130566659634198131425723280578161545202511252861083636256729237989118717949903587214642078854023127693561267054399445247612541598228473994683145246653564989551140070057371822196065612387578900790445227645702234022098409610907268947965)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [206050948117094091949500404585345524362,205376111180557190199366586613709808441,6302382002603037269003611074028497363449195384402133427050,24988770503469386293974805406065516,28383337892913380823006259689356616190522737914819115849514711067034690413,148888951961861634981785832558672520051,228514579479236195154273140,1388518230496991906639430156033233550910326,3464738239995846956331326461244702338552795460323684164795936256861048,6302322144612521423546264782125278818161321967222139429754,36601078573765005845372,308312391481989175639516029,3109856503120181183866148922238,3723878398533872664346716021632,4549776740750834836536948293493531763521233794,2179001770811017847711100740483,2198811233275773935481892053892,299849023337181873363264418,924931777783629687219590047155542843048823326352024501,1350399953906351003008143738521060515816396,25962752021863400093087526690989005,25962752021863400093087526422356942,247857539806734889492554704,27585225980556892053241351174398929,10323243193606833109676427832760061685030465207014581937107,3882326258719940343936451814357,1862054061462415769924861600727,30698553024673011180505,2297888753102746234897924629466,304682365846738904432780252,304682366351142062699193310,37488324131594596033506,2505892904176652344478271349731,307093723817705459116811236,37635645810052944602085,37340443892473248228326,6302343100354105104624257167928778848248078256336377521129,33208084958790971991020,37045295993893917238255,51627593042941652284352665546436254898253464694850668782199792,47815762257045511873521,422944090486426177749676153734343305567325730092999449224928338930,442483380261466868974724083,459410703171512495842436084,305895129976440694243206133,276876482798848542256014326,302264220284781502705279991,264782501767774642820326392,372357417537512892522472441,272040041236183747312165882,459410555597559907776635899,459410703171527889005487102,2525685430463412591936640951295]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 128360664555139634020482373217877705675803139980646062366833932984148221820869766812137441412993945191887928418224491686282452525113665268859205899893211246613818618926611515250523400361054437072995813954884566045008700487537624972144346507712670990397757098205565734811041599758414702437720453640783194521723689319874077157082826145158600932485955367620836995686729422292256545000904706023101744822823501720215236535770209940416138264754855337014200536615021027863044596448354886987532671691470555921753591190673525351995746698491765653301017627436206956858747626597662688463731078072551617193957240590129275981543816163480002584907884361756391065573083833691792985359310294481591802504285458805529490446695379310779336290638094857199217166649272175252561963095288213268686684357495006757765203360454209114710115376283756821480924818324756656193190259725982770689243960890945398931649947371819644758921839669334483160117250698819123709249562606300119580353140029694826620621517664016897416869674408225110976459936245091430719508286854489179683483545196706218330894381348723056428309406444909529387694769262221252302647954902042682706158446951134136085342237021922823877050291744120218740563993512514365127136749655657653608933627739184542157152862291563006777353385023765276757505709039059307629753095669079953051562396985615329970590943430161627120387575173831655392338017243771586950532007042569266316685479173999811020315212067339695689404590769532588254651061853846578727521275879448413862949897888464490829225553265158963319052396677700656856735792547070573995534001335182497008276501121268495544375675288096144025842482631740205165235784725377143100616983154192173302355137990650322959966137168834483311998852597850283589007938753872829525798592073739097887426838432300621861027170472130663984933480455934355340295787983069387808164106823496154945059089089649524439067375200000139972767028020686015561191429650833748883542314492112705375786981748809017788698985817306794094017182149868053071992430577296636824020762097104355101158060821463252992664054769460430928899340127585668330388149898216925728662235657818894573426991414715151129305996723208471553262948865270445383255250666127419819101481649508401202841267805804617916058814946797210952801115558244648704046554096014272688698885653932244140137923563463512384668481701069813264848878601201563590683845565174849181533294731159184981364330513757872319349538811852270330713804474976415668588643631067124420903519310102025808781998210847856108022128107906652801038215599821963123894264077393898273191137041559214361713499727642220809946383363096121374720832396931890791596164671082735523542729694217512236885945957561859221752889187216588718821483118897786964534227110759681168976202281372341897773452722858744305784912317075589299581169026111703367247425092565092509936646179401758914843258995575832592137481639762018701743285441116978425960074178800211822045899610320476463444745902554207890851407137694550279526251415222746569079175465404840)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [308311652477198167364379649,302264662988605082016064514,264782796915679820830974979,454574999820965605759788036,411053227052551430178743303,1267801733813949090692437681161,2268178192159897108293098447882,1267801730861713414372449494027,2268179400643084937144448984076,1109328479248702872074074792974,422941679686993036661538874663659953436619330368515206047025374223,3464762924773918239752462508681521353224894745855825144235189956027408,3050424504739029172934121661457,3050387024349236258299932615698,10385792154261403704605976006796307,10142403270453049909069244167627796,7789386226204146541703005213369365,33831970449157917228006705197622294,33832327020622881016240913838646295,10385792185693475230774514389132312,9087618921352024811390322480587801,84415876746671973370733302711711671322,170826325554774173964777024070156428315,85080409565416877166995646704291882012,83086161774936595842370646887915398173,277154422972770233947747054236986680350,253907698650631607918955630976775791647,84416120145504035689041153405901120555,146232849007118906576016459992380613676,70456386216586847059251190246918005805,85080896343200216404954926920842093614,213351479175056795790732156204454552623,85080896036191086662180618744785314864,85080733846238899944036504130804294713,169496854308714830139764693340192056378,696981373615500390292107402586868711466043,696981374102783355927101626057038639703100,232516083122423398403005816774103418771919025048716255117937701970151262692413,696982702843496172789390761326740383605822,555392668548685893131951695983097139045439,46773628239745643809881306854939173011306607486016,307103759765233473282516033,3179183572322485750752964518982,26861702229166036558920,3464769497953031887189932973181309676524743247191026118694908865061972,696981374102595161235098419262841076458586,9317956058758073430759218042018397655946250032988809208929,5709453598047630196519314090189965456724239458,220051063652398709582767210,2416744297419774144188359550077,232516304018746416304742602766598910235637311036842898579391140830735592891521,3464730012874574107179094379123631524123155530580073962705645781427371,305886274782577213576651967,769322778442365827052025987989734996458383947530020195,2228535088418015971499210843493,2545424764309239666689412113770,2387032521352242677289356567915,19067267683344393873837715196192116,28383230039958256167259388651970490813163330201565881814933186744759395704,18256317967141796438891469797762426,544820047575533628430472551081784048518958081587324300,24849239275289515160802187058453630992160175680901821352804034267581818258,2505892899010933409718121440663,1047156360943334475592634902692999220849067770799768222943402717979850404667502331700101817807,127826704231537022312668548752873454159281875978861647516302549558965303257955862660294117,1531968436573343320283597976128230506125794070856674035079086092880533485087076660138755794425,62082549480012184170903490985843322991321924826735254958063261836570173059575016425289749079622579915950190536191]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 65182653925633268089640805711623062874898840972498588106337300163666147194763014277709479400406386787257915968440503178549157722588242924718023684984396218729648787875619071257485576973250435052575990905616482973785409369326711158733952164082415396299900589800107248779618284129559847299735031052350548851687304181023595850380553189669034921444724295988993610549671886627709844354559430462250302524894500322100115376276700879981311759295205356376378226775975551060491030452134768282028824804617211145277333941188539194068575327027482872175049682140199521384073853716901227024671197403156330102388564165741607021741424924625259378938388598431993274749914019620981472037656185606939870441375454483170576674674272918005761890424738173106378490808174735636569774611312705642636422489401788517596575899844647266059405682030779470179395116573137704319758876481140836477076902029472652258427271321668730250144009387908984120531043501740478097213529590574364378459950292979267867437389582498971914616590298664023609168775373393021702567907173520854157469475689270436248136553984573653954037881000481342723827649181712084671407665222423823859504081748902455006590233331396182752177098500240415068376656925565794168798897617866093693994788560746587966835070228951155300834091402994040406413225525037752004847447996716164776795060302549615142044367595663868851566602229761664802239600642245649265788089608262182871008776565385350626276732979233828393314508183688914703942653461634439163225954633620260511478605543471073612941750162942670614216712258254041585851124596091458605999284981445842924572300712181165518970811472435827142203078851958450274598933950668204633959102123664315545438337817942422262597346818871686886411946462980993842102652138524377864696060612157967199375395278234612327737403709494932144152260931885783571272304064715613035687244064525338213932088141275469733718266877308833788557530755720472410270939848538657744784534161425649768579211598687719762704552474050449974483957167330729163152146051329943881156878050728934718620813166852638263151552825697076613020834058747041277199269319037425829061646505490942215516801131185947320047246170263361822362880504479763598191166857859739095939416948152581341049362987246780889807000756575970436866078485315438620288524231327386741115408497614459301727207257719028859165958695612494825425274318203771963411522492838538596233078791322654207710365053574469761096676359870434360879205032437351316627401999957265014854607777326779550848168807913638485814945271096787239556145764141199970152099912577433011813281439781662733928055971304854200555345962133045132753570948186042874036671190050635643613866889311702020993318007820244120283843809920112095948017311340460906634769728185258625289606876637545542697001470680112189915204242984885843653074889604312348319360007178113511046251017157462274212017558332362831024058821110376053114330552036105203894690593968745207466726620683155489680091140448393826167865738386365918084553497849662493588772999986845038522245798782890267254392389970085280568956590098733858964)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [305886274782577209818130024,372373504827760416759916176,2505892904176598281485359753096,2505862675570295097027421448079,93910044675688645446508277047366359671198033684464,305886274782577214113622001,51627593057908160024518016903577690318955593531743747622348787,10385851610443466499399507460270071,5709682305020803908233921114056720738251122683,85080896283814154106021377108231071740,19960248356237616805106287641372671]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 853139724477346711490264857320753629252310947618431002171252171017302491731999121624852424862466375599791494070758342873128836848818536939105260132145453207599649973117430809575730434239163178652161742993154954506125402163839485091024879524737631222322124562681923915098212947963359260537875593133383132343901511292639477994629126227152669506355806140739392921960465269540607148071555179828395834771982915266813278694586271482347261994241148427594709304800694572130511991392534223446560759438335675669146866541268835601030577314424534433887147147267776159912365521581822260851544365774470267168252536329728198283821094846289347400253527424872811781263530501974284400892498352739153978187505124307433373764709536384822756648352633015472630126774454255201123148756041530960607029618068910906137847411568858972767576144376211321875725661674745633540143485499001364746311216130362596528606739819874164632364656066905939975467371737272363714596200786549405545913785313306330317709366593441682064729195229933187654225625960667050124913205108022744781705420615629600770145028830247706670649658792288906774915488541861572018157402330030376167477023910549115670967841832146855737281021137954464877102514457609836647319833627738632922013525666363604288627789232155949811737051821346814973609175876282593129391254796334068757674698533848711380942109683607701358118846144098172636313147104645217303466760231569059527516636169741209699705473280907746308593399756196196587063532545133468438690431231739109551750658690198212385094650868617560714893992817166273338780981583112823520961713181355716374979234558297232725558362279683786896603851210305465882733049284109032472531458662575348350071414856947469408475304988194156083671589293019961555905403234634336092207350797241297541375455877891503607779390799531939452952745224252890598676324064142358577244906782226029786398665440279980863583761748666239888195352177003303838776235771798447482789819323631184073999791081825458439833392964800981035529955716234047984010491276764234108923656414716979623617084760868429166405485912358404467736752307116051310690433694660153176320758097640827223255196066761113932072265839312664574285069626255602120520278655129231992891914783892376579161456325002168247238520559800097327947865837228993680156589525725141627400383148988182892570916780528242334068938935122811753679337392228973010293790283402641923074669861516979008441712352775012670391831152676274245355407079930581957677595891602824903006160715286624293826527097772366866700869797493895370569823296533887716107227916754663965982289651280365841920801576614530576886233715637549023878483907509009056235639626960849348764507284518226862307626492923866632354761008394501858210853753079004141413698931136811595262159248058624748124468221219032469911088344990615514094518881253739488)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [696982703574187846202461666431055875582060,422939871072439804498809191145327205976568174859536039773999999111,281713808976379604833347721,36601619005720289912971,15416364608281867225941056737028237,1904721992893062705394713246477600337922413048995109526241284648788849889964763280,3464711905293329464594581213333472784568609652344843651636627869313171,92816594558892359602172531449300980481788315216033,27452034198047490156707,3464723427039352030775506953338111739184229747413400810368694700255491,37191987010030463199492,1383067061618103445992980057405934338910472,232513653208877904747136031073287656623911238989803410451524830353776153241876,127825550534710209229435437022253963165763084711147785490716265646129126530107892485630239,1904721992892995302236031820851386703556373270973471140331765909001771190337186081,1306807921946873692484291911874049073293602,307102578254860852318480675,307104351141907755173980453,11240817053766932631825768815945416159362722089,11062476426388754941498152574719777525635819820,11330128960807949714444200576165497719099304237,26861702106004627695918,308313128414886849001105711,422937661728794366851813107072160829697258098639440251824217827633,10036348127343187082320538655409276188305566007,85080733578840224385697539298881218890,1904759991037793495826256728116533675644789615102282441301914952881943767403505997,3109858921414632362678088968532,76738991798911685016038167299531282260972196413661281750100317,232513653154958011412834751484319001842863174229601386489642986191501739207127,1904765420338008105105472321115064328865292731937169918449243270770375675499293155,26861702106004627696100,3464738239995111265680240683581969049706665695281716578731261124979178,26861702106004627696107,1225164082748972653629975452234453134780909,28051932738634404386522640845637455571546231408174857924194973867209075194,51628990843514910304725471455039942158861632463928870971255293,26044990996007415834059861306059263]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 205717444409042088270926139971370230337230479309720841376591608239859477316371344783377987894708168117191597589362687660030982297571402981581899476403602742207106728652024951749634167619122144668701070223223517000024802746815628796817349045329795878017150734544100344423883494286827697308050955988436237433971005125675866138843386580407215813444430010833219176809443523126902803544822827982762755931441080776492102509587467134740903111537396120920803247900817811583227747975628467676998741289850302147911304690079888124967292371129796454236524905787998836446357638987180473842768727195503854456932804028552431004170130418213516885508880511213828484311867759324327511555732024485922145149526801632318464687131165129163907369520363695524110733530217007552681793838443157716980945564453444470525882191539984872807990660749804752654755235323788873864306175593299143618438114865657885901888431851492646312707497791562648119712472185390117286539353104604524377132010626174524321512905650085526399043550138725083181042359583478922896347128844321878488644318723224914714056424028162982113309128844460210152709993002612143561202015431295218439878116569019852253660766111481255978340551405694606653989036995874893876707357896633757575982270765762656268323582225477265371707743630388270341210557952151787805686352977302874405487240435700371956896801747472459025138655378610475873628031819454365448629750249672661746344757618868739640864857078336603689926721853061770089193032387834769485505228497272193305300007830807812336281996685717896562799134532674365217136450016369432211761877481110264854102677228201423301431052961537793292467017479344714129427396933977874320441648879836874777503355832286908134918898634991114861520255766958676584241674741436875632014128471253574229507258288646393421013406258149173421899824406806828228070017320818732827364155775645359593419798713535284191312330447208197748775893633199116479238905952665779830235847810584519665924749281906782376269698348118672057913391001616693141581418954762936677497125867545656421641882640454084523181398709567118696618800221362462724630366630526590583980884091908565996792467039228814993232482593342688481417047729336751001796898100286081911059013216673528002581897592137758542755441371391786221889374446626904959075527827186849418868580463909001796806568096690864845045448611721991508551722737866869064920323176318337851952114048717867144743531826249986006307134850799201861544774259374380982692855251381989434806209533121211322466399576195051012406406540087765510735077940676679221799289184259719106783441470093408264818626117836744123482775745302251891099534737936743923810900124301852796374855663816065165156018658172567680567808623578771632502630017073990069576853807101378066204625394534160231119552745442043928797494692900825860998260598068220773564933436500988064088574585037568966350634057699833916696233215778345888274844251757394709336691175698798886175524082697738472054047051176216457905630)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [284121477454383237738670677,307103760846097396468329046,461847149182795861154802265,51628402230522437072608543840982324939844193258199632950602555,193451598099274489729493834,51628500415006259666090751385094552689790545027275646714555211,696982698705854903083654755735878830336844,3351078393316223832,3070244840157428127491186437063,4316031303732320324158857435616023886352878099536690031599,51628990807584986982120561721577688235284332595958924404599794,3109858921414632362679431146483,3923664548206860621511219514746612298316375035753045797878,418006370262099796990058456493503529947930223836245786899013479423]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 26714504041594159184519124504536244657244259836899395745084653882037521671890856573977440683228442443201977786912127897378302584548359169682993886749152888646864934694109689726795924923815453112265549277214978702566325381878303951090284060786602472043412535746966502008840657067256919831668567602242274055949797366635443333974806826685548251236890478267723196813150559049297933700973839971814738290455940480014592554880263943737418241408146927052526449497182964473605544187826517687881004194120089319690966440598012115751577280684354191932314610310797638191390469792002996037264389415601827708749396211463110494488277940334057981657166050770894735374137536540097970532161977346520064913511206453913772815125229472275848284816852867120191184644972972491223227155938983170347079506630608542513522097837263558329230148210612374296661063632494696281187774943547102036530698892370416904975594652998641576052280146691830434685890144154488114282876910371010640243548929580672011198120612700172625149056249535237792558228124933715542100912536361656940856100675684600687140756686107353276067659263481455157638856569090440842870550302870442192927583395795685346036610035629823199390047463248899533337744323254862279476957390350957768559464001626129940593796150336627090138119951177243794759963630058250733725370047971417711582020028029270549226419711089158048454945215715160151121281511311574633016349186459162319486104454025154320638275446729232516998251601916874225705263039105194259535866962085973698179811620068844933477835818591197209253600104666286900455342823506085528289314657879129679778840000525489236441972946887182052928212108943779927972882365101194560944082496062264174453949451756142885925762125623872839994163019945524487620465134090451881716472224981732670202715060545105590154709027417126139619386865458402462719364881327217283459904978483855440319296697468776129609300117331569862382403737144272176706020775045170440948966786618128597201880756771923647479649749706445467210023943951710085704621310922146171656602164327945608491280366707046012251851115361387659477663919854208568383976630641381699706578351238781116587962256205660402063475002598495105224733538668562956128307822955557213845690745339509586053116107735716581717836143452617161141684874761870821824250271309252157482834594377205869880051601373786279890387273900540850911829838334218398618296886195028102065519565813734080571404550485794026094728256493558866624791967196202973158996502781573584531769645999806586091473116622928291383534078223743833592587741364583130048606592993618299887021986589301456754930374499789197914457079588537883098908869644650953248401563516769008875186888372868893965381884557451142055418774079440842528294191938561014092401889974781216150335954358212558207305722852154485511830779417466004766881939704412015831554307557450273589324470742984842107481234736253)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [253902993706008952314042989545632246807,2047298245255517245697725011624088254590123,3464769506792147506614045254975457703302689248505691631205178343206063,212796772756690750714391728,6302295194155214108899373537314868834064619294344071621829,139587679539010991618061380283449617961382667726024,10385851542738602978499239236578528,374784418923954293264592098,19797890041790804217986280237182188,1267796893830737750308275662061,379621450422038109479054576,2545474339565615470362938060017,3070233967941727076852239117556,284125610029513888968289526,1851340786573205404646491160354512563907832,374785747035486605189786874,461828554846755158048353532,232515751838598752456091211324800984299364245769786598269057625557816092962047,28383270470005229671921419222366951807031736774916816518529578405318667522,10385851542738602906435041685712135,2198807604727427660518250982665,2525695107773648283055474552074,2525695110135119790055116451083,36601583168240442191118,6302379017852611927635149489867780347777819613095099936016,308308849382854663074557201,10385792183276066169276841876663572,379621450331966117467991317,2505885649293406934004113485078,3464762924773967288589236276886056349773203167958543816653149375343895,2179022328010241592019038907672,25962752096817538851017276697390363,3050424501787622185336264338717,1197934844983480790348695737090046016695585,310731276337042726170144034,422941679171984728212391048590553936932565051065431014970488040742,32322569069099636370727,36601582976923270950185,23319278795876943834441,33059411971728812846412,3819448340680715598,37488252021223999974739,22433835080338885356905,6302379020408946322520125466906945074153171927242527518058,290175255597014609049988463,51629088923217466861070111118977107897857340457631453512248688,51629088788523648864589090204397650452541363110575180340309382,3464769508398178214730677472652985232226105058818317456728390121074071,16816144908201389901719208269069458509660827039,7871250328221410936303072589319566991240482611520818458016,3464769506791534424583137180311697648563360008825560917702690752212391,28383391773305766559364764844209382251616773063091928658101994473768922578,2592649582678601620751735648688945972870160277221517770864952175904559634353983350085531149935528763184060698742639341045,345602356683219278813432420359841127812846316411526670465405336525339120315903]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 366551559118711039156539721167512382269983096339316023273961917386989693131466348893251529024019184998940845072306981647550110243562804785924112147781665729502943001568259071483389991454864224123312856616771368078015672505514486322323772656061320836322852472972077515329617494531771831212394691049847866126435621952469793359887704275424475135796720038377057786802783820698287018791284621640363935717475370503929882719861841983762626430493675630207662490791794857916717986820691697625666717764091815163812095847724662614120835140522378028508338670144732117475585742435733602008026129936592815269115995534040024088413439917977183084091792637051655586984929217274096337307190175121538396958466273643253655205115683043810254256922595091559164913892211017960107589754219966812938740580946845967194575267423726548649733191883653259705647061238792970148557538986403134014911480379771987063993383982037829881798992969627804570732337197263760254926621241440492584477875514583534150860888941797873469263414933007811945558891670509404538681676867870683242279335946602177571954896828374163039965414426775497207039159847415838586494454694098156352183716940324294718381514017683460001193053656485015357706854553367357286987081018838150003239825927806389707287873248339381046859800172686568337283301424990945899163185994320012809796383230872648069870897469742358588855284957334222900496735743618061775466625668150091974840138654869086776766928718659322919879714926673280426994374602446817324959124001768292588202076879081206624411743466624665146548773612836972718738760330180623132623520453698913505777052613191129110962874791387128112727486994617894954187770825883649639766252306630341233201821731414995374190489213816532810820918465735484511423985938041065865734410454832183109490666667382929920591009227224919460554141472388324760805667649535868879695624492846159625369855677350067648369939392096697458332086562581599121154854273083144310939514530600521006680198042547185730913550520740234759907316840536439929945779915815265547417773102823266410877610433911168055569364730488911024091398509055604020762806727515174909251152540292228850664295552393944719646240390132231105313314869066727809412617165110772781256862087272924627080791625044606543779335662484242436477148668553938811419801952245016836762809134863159001846292155105512296911233326275130915550090480932456848491399034828658623976616921111838339865741667039812426193349872841898502946533568613196907565188097434614949664911110818864324547858767211847992128494632699479127335868408050472893562759441835138560909600713837625274270235293836751175410256545387248686357125709920961390184595379839317259940008359416947976758506033290539641869672222658719806909504459679830371681490351747575839775298578594671488080700931311218556836649125907298014112118124785756327323102784762831915795718946510290277634741167754044662754727072097248963224966858023817263316880856927656149148887306186889128047509942940384051845964024648926718041136029227205542595808089103625015006291893564423736863663094234906277214808146006180732997053)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [769333739704645808823912525565768457452512441458273911,270825949751560991858011930,23319422911065019690780,116070898748993955215159091,19554580372846190014905901355577141,291385954105731089848119096,10385831735698269488255826411171641,2832519253416520878227651768123,3464738239995111259693929977074598672355855101965612456079640862437180,227305653569578170133163837,25962752060549764262578407898853182,225993748123297664182642430146966761279,10304424798714567805537474441621312,28382569432400834585264817681202665032776627211103508067991573663212121922,3050356800613450073411470667588,3050424501049698372592063328070,25151445730569651220407800007077703,156867727846904409282862984399556030280,6302196416374713413617268743461446013179245538831547871054,85080734143383198392956350007671041876,10304702097283367658654854294581077,1693330138695022187753662765638481763610477,5709671415983845364875061880914507190883430327,3842681952546502449131768655839,10385792160302638583755159471173603,51629113404246429277188320064314103436631437495377904209801188,94229999589,769311086206259727843374285588308886584817563845636070,19125014620701881788931779865270668868412874837248521918205099924553607811909105692671]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 253159112105370820079041005905760167017103490040795994644265992369871513137294725294022380724905923398063481663279596596943959774550634207499659169885378115822027062893584402910060332335908740199269481340244219151406125345937902436921723479488938737346612882727367352507248798761568315600980444270508051742072506859432680032367028952506498474844510153228567807222573600246267813240983807011918413652780164343957840773662757690393948205141900554926742987549160802256964437186103987581297625637917792160716854974920910497226071035288026233402575250485587104943827349684820776737053828593572513436316829934687345515409456822341655156171822579270676842058636948336624480765453852990270888591960993265300900763383943818970589753633553608739038003708452085442634833361396634158995820554432909154010758321185535919741798089465864050075058169947768338828016806443064486297870594496597578077395919307652736750222407740619171472955713017202667235934969529955089318346546429575451907737502402487216392385159630799838816132496339267375888023239740198031147693062520533408553145439574910430781924705038165209434583862354885657214359325970885210923031171613467455850806659371484976054985089501670386493457603958380346056676732293948055853038368529079577202614315314506392838701925397235692813660073745400510236456005263780123741144799564647511328840127696463324379567442399860607698680922501804731158991026345244703991165528937836702285146123141636676278087250223682433668961051748712101186964347730057571650163574284156771536225068722875544333105593020927867510974705762794920130917439786026637291706497914846949836092396927225661217747726734252401801119877526127805342682691397206849601293630028661918321252538601302768233662492007225120204780216517693961382879510432164656863869449241756883323415080113949472969984539201955412508199316003591194887933496942214545877336758578002285970911652164155107840331094088798341185776696200583574610060774222791395689419366573710784529187954518122690085390410531261911242449128081070065598666543688240745835486321813645555183733623933118513259559473704040044689529945636521664675211400908915874949138499862457929541250527041078454203243456605030079445450784912015530551149455871814884395753726072124651822340195051227391871555176621227063531868440031046075843502870065501960742655899515737314943377977214020027050555297717951874338892487509861723203136985197258727001613988334991934720083881590560603000154054988513557570616507368874074627651792921683518924872554019033255351427500148111110420568086857707479752459067739025597199995870368419934428631842750191169852746214975845946999345410847619467780071983601008449800974675600916706026465757088152742783366930556127408243516631111753434293446208971918048114046425188628689172142559920086352105509233287097832443609299060858261602804535119612602666347627786736483480158698519296560165892694430791432281091058440499964951923913)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [85080896392756504340539633194451152927,3723878398533368230394339831965,3763492480380958365525756194974,305895130102515090966098086,1852169884404058500352818327720,4278471909355921905637562003673,302264220266753909519626607,691534196964384000777236258740192720138705,11463628500450274102356965198552579265586901461,224883374315408254658490838,212796772756637965832401367,51629088965126026534562983684890605737038783099341491905278425,2387020430027470696815352230362,96247609995705983247218486007613880066112521786205086437348493291024824899167727214453211419358933471,3070244840157428127488770421216,36601078573765005455842,217627899927345770741674467,528258591670136588853538537273598901028037647288976080933280330216,15603482558542191015272718776194345546440861250010166235423759387745433053373548147188,3723878398533872686337485451766,3464769509202677175644071485034493256040576617499864608935721108287991,3109815400085126236027799646713,37931064005960353722874,45749042318667342393852,3783299521305122741461758980606,2466271568626570575566047326719]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 53546259098783125013651082594229571005831159301606083728214965603507075725846601392148743296107854401214878991740020946432883027611852384960824735953214648387312653065433805469711784011861526773509612151942090837075120764537517209075519616091482593641036658306866223371600697351678392874389523396673183072171154833932360539578469844145270858717809988525474393130690540838105727048253347091940211211659260426101799175190353533083999897060747298432157372019999299020158462606052269585249845542230877494415535889891204558818289606879901764021705458387711881369012903997466472459690890994501384125363885923473170612863754260071646394123795090127201070030824467598924550596711176413748240594315267475791146973434529141012014787967313130355850519421753248101958139397897018565892239355891214992197341156034263553599474415280598138772631940201778744384377641153499056237075801957392136385036731481902269443388912748280996397601817289850064475989941635225699004842872808962712975072973807184891722921005462060174732346216167669277219529659912842620344710012924815169218106905784785408595942070378880897229814170907742040139656592143480006080002748364570465505916551446888758582722224091989438537889249326976155655614760588629771150046251258255738859645013929787610087250483317472801585405860388507547293498186796855398975283267203584376040260883072351117033677958035334129478676652340108228135368912510977442198934507334418881400273660502228245471364861963249388557208307708773669948888254814606303981412273501004763591032637941725158527127740297513621250110708009877584916593993045996544621806971217644658063870470208442342489034096562312716045685948577939971895272572763630129659051855876029304189399695515328371685734156229594336479664446785737608369113959490610363737286456477115452475974116489419232311418455710312746465626166536759321756236288703506000718461884397680520270692685480440921226902555018048274060710462454723095651780123209175684841138758988050223337371211753053339798990212251267247065077776562417978187848491495020975474810301912231357068170994114316154134710797452187743088023959712353271785583082363829280222485947677890678742362125854465738948373263891548435594182149570078152156504065141378792158540578150902168618406326966586223300352229538182758435014991373042903040338490652636977623432280296043100366189362476025540119653032795523856916022884815706032759857471886899525641933933585621264483755397617796758568625837401486620468533995857472125843511027435750220722381038917885693067612015462448610708788390157452025649660831814974607102412979262145781369247027611345026448438465309712388759848064383384464788176758037957970180206754349593784083796098523843707802743857752627371668829694033132491545911595501208309101680685237452829784042847524347397019396565593595881172078830550827487421089307508038695270260374227040660019378481839746403074720520)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [295010370147117773816508930,422945697718697604310321624570922075906885894077692763427059315205,422945496728842428667266073156992771089535843227375695265208250886,25962128094038823589385652212347401,3723878398533530359980925170186,28382569432400834585264811834080866087782887200816974484695966519497208333,28382569432400834585264811834080822527651669326834798164432530149224886798,78947133620639271999412501728281448813636936837259896975143439,81357540687027757412725444866793192717420241327934086228095505,81960142453624878766053680651421534792106075930945033304584723,79549735387236393352740737512909790888322771440270844051632660,78143664598509776861641520682111273611115843820710900320743957,78947133620639271999412501728281854912376945317602296738394646,82161009709157252550496425912963774018681342824825482645746199,79750602642768767137183482774452030114898038334151293392794136,127823729119577628797114085883497760392375525932791425221009864941855720659322052056134169,290413231359889422170259375659781078898565036214169901141374298660867854774810,370025925411778009753841144596546036044173709146141525731413476802325572170267,28382569432400834585264811834259293827442939644564580313578812200731161116,15603482558542191015272717369902847524904671017322430105085022660079133035721419534880,232510008790227636922489386442219399466211695397773726671831689732202615222819,422933242207778015513193783677851981038839362703953412177681232420,51627593042941652284325413046612632166394405896607416821461541,28382569432400834585264811834259359169633567864626451947181877462672028198,28382569432400834585264816584407327557051207221902228822382696410160247337,388084079742191779422974506,232510008790227636922489383445775622992385763092740030287531672242050383950380,56377825827973983318573,1904721992009544801669032661370897490514129033494839641934243529787394237401281078,232510008790227636922489365486843102051391948169802388657567300112481104638521,28383405259866943637003514429156617294127757048440695841336748822307844671,85080896194647411690709293932947190336,31732093114755835900481,411052931922660649335403074,2379065191300214146418764805383971221995072018011641463791329035122559991998001741,162184315222353895374032518914072785486,51628402230519513980103668017683474813299561240562028983628388,26861305789239030297189,25475914804108372118465889325888106,31436620943808122172013,28382569432400834585264811833277924903825722076126316232268004401302614654,8578105253458574828388014549021861884461097382415640717833644489522487735555403594845240388956804,374784271350003903954629253,696981374102545643634264981916586035655302,1747731447442142249252695153014073373897359,33059303885337755955858,3464738239995111259693929977074598672274725463551005774383851857293976,3464741532411204006026189741857564217994439298984919848986457847149215,232514647302991362592677179829769004999258472636578953233400914369325017903777,696981372966463282975253967034955984941732,30992789678531565876379096182633145,270825949499359412725265082,252571494337902819915676777259990659772,27451998048306876822206,33059159596418252714687,257527470606111626542822080,3464749760737459634185895654474458050917545513925349513777171007845061,422933242207778015513193783677852224427754606523998499544696664776,28382569432400834585264815122905668437442008348201606459371790208153563861,696982703574217560394166525173456816288475,3763492480381156550302202999523,127823729119577628797114112215789601062595845056632148018056192961334341888295043609866986,1904721992009544801669033053752625004389820174224128683355953299593903192193053430,422945697007493949495692138491561962884582034637196516022822417176,374793864665728548914574106,37635303532075701678877,2248670961509706490331322045985120718828323,28382569432400834585264817681202665036099696933164704045016901249009660711,18700092809664651852401489886156517412298750826087618318510457356528164623505017746216,6302379024063235660954736851046611740797603238874617000745,36750166096499361035050,151133585719689195734479659,308307963849053923833492268,308310325320560923475391277,305891440447448977056445230,305891439870876066513072943,372358007833314454061364016,305890112173789270858412849,301054999191141112865403698,454574852247034997724984115,425564321925098646422991668,422940875948224742979492441408766651148187051126508383130914960181,1257893373811242338514801832758,1267796893239991584389442712375,2387033736919700929538910532408,3179184781248035068031240811321,10385802025136883935279261779669818,10304672454427731124352693495116603,10142403258357445366362873000670012,10142205125085246017967721440162621,45169180348117432831279436596258039255166311562874905258314619712310555454,10385831768339709429784969992778559,3464669120166117503084083475709271739057844924960595756833969711231808,422939871808130455584453049407425111835623786354828141165232304963,28383337879748540895375564260629425800660376402752459748202445707184223044,9573941134288273868821874663764805,8276074915343749669611879468184390,10142413177598518121249085675254599,3464669120166117503084084055762787754910352317589588016327515797926728,3464669120166117503084083475839949473606240123934671535132445774230345,10385831735697826784416854743266122,9817716331555491848114816317961035,84416120105873029470470410794578522956,85080895838114635157125884663571362637,3464669120166117503084084144987549281730451623625268640772831440810830,206705258046713362281417404018794935119,84415795567515961472821514555293184848,279557722993891028849299595815216765992305822732045943518482608172162682663763,1257893376467573485131124585332,1257898211580556124493024375672,1372183347169617092078546954600095654130556,1257893374253964196285978588030,422943085855843516038903894282757776076630580186658654794384978816,3464738238589334722086704242155811197879723227119733328748158356075394,25557103904743619926763001089078148,3464669120166117503084083475839944155639472649678150227436956998218630,3464669120166117503084084144987552604800173687239687619163231311901576,28382569432400834585264815122905624875981075710517219380170179779343102858,290413231359889422170259375657223049538165249373752954624281032456154961359758,7850815194895731525790035860021832720237736848,232510008790227636922489386442219667260276325757912260852305446375858486064018,26861702297321798939541,3464738235776898899500391210284319222087489884863409062722551472763801,307093723817714255209837466,298637885547795384210633628,36601619197037461156765,2047303561842684755108614097231221586867104,2525669720921750189604904678305,36601619258610112312227,1267801731894731082500184093606,307094018911444295491433383,149555918778703749344625641970375340973,307103758792315214134686638,290169057184637907912799151,28383405305946494657872711727875754871695016947533636154833754249701405626,1904721992009544801669033053734661320427206210028196042595286080765402972384605115,217632033277260507711714236,1285060426521840917223159052494453521691585,1904761801283174137124207833553780475541730522270698194175128490115191150581429189,6302331121520195093947964077521630355329429404582598194118,20852545594347693079003287133991881,220045751566575029627958218,336095397918854265183122380,224887064150427031392007119,379621155166037741365801938,1904778083440904456112044431329787484032392295752962304649170647659591234865116116,2074467659890801874198526896598601539761114,1306842482686674560739834924410255950459869,3464748112822004806106442726584225642309051431133506837413369249838047,15254075620891415865506705872925665,299849023030805142542398434,422944692965572178783400974340582160464812606054324406736808883174,30507259837898603319098197885760487,28383391727230835485348866168732463271258437157040929062105369036975289325,51627593057908160024518008928047416681070232879530395965895668,307103759801374436862243830,212794558696989131641500663,51627593042941652284352665546436284606393603578975502998189048,307103759801255671083873274,28041933645486076703740,2525627403647438611418224440317,270830672514492581113639935]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 52855138776030700314946114837630641801153435706104113369565120849340742513991348574399124798527578079563406045886666113396745779986774946214500506748907015480789794596621223379105265175652840388483808017269345366096125114416652099415096197538915220358301759796367944281376536301021189772532967588839533994755361848248328637072604815667822107186029340003499644377041606202194500458130841308043264149445044610738106250371592741194567868542857989178550250880511913917501926110098506236300508257197125502214932816310849002818266663927249597204120100857636643888396418081810435151932285456849337815523733783443957792967381915684799229813458883089011892888735142267291182994654358740622316634363196892757685115824617614798261681030336447645709230478438737009515227720417407554286153635546268418419552924498355879361974061574099317322209768696339788865123807140852105554087626113027152988826862166834514061764173624390149512021653904297825936692281273454432991623853059118596124548900262315869674852606788598778447675790535952110693645902747002615758407644147715038579732520041572783592550469044481359445268670650933357968314565359987992977080650331920304968373074032661835420450906525488230834828269215971315219101329809571986681990427795749151550414017980738702628711080976629363027426811632538098124515936776013086583944674066602478131697484338261743219362021864061186254143637532433586308523155579802435567292806944735866362412474093268496747986465460740061512182770795858996656824334514483970299605375099049945145511361573301354092736292409730279568776298820192851770484094379930396579611873384832904376986265732835155340628460469578038354108469447418091089565247047821083911013898524000652487988520408996637069280638861686014810571152303083475589094932421149093731951878185108057110810120129462679519364842720294959290365917701618964151990862785285280735561308381406618754620678146857608671440469186403020739978348670025747076736705373441041794038686364783936332644389296173246467428140963609934814960853062768495766586334801622052663271263846401660162006812544465729802090781798072681973982364004431214473318917848874203161555151900414536582427979675177028699151240799923885313749700706723113889491951774774075045790241927969915824789413513435069593555936932129734869163257038328701906214568192584353208863573902447209507878323368668214505372115928556716113124094479025308184156859744874012351840712565676780513018924039708149944721477243289578842394321910591605616409658377625183157543548236056115222274466249393588445094523691835137559775695785714171780351278529055540875595399263995515294362776620014088630505559701976871179605680348297553144068872899483404501002337707046925835034782490468540035182231497350684769436311984401135104839139152066113035119805840466241848017700927323370156919291198181812461529734704268035983209411920970597807703153695248952057426620287588959864061847640288799639660509671824718114775733305279182877356268321118714792683717100265271031639074005936764715338507454663172950057151463865037500229001948868926008295417953459187600334264822109738692157174668107489079956960441460023352861438475761134319354672611763215035773082153328797079834144160760853835183954008790696917912896986176276206514552852169265224816685634154836298769828078193006948673296690065388487085790221863210751317187265638420526913937557153394386912833941740636155251886891962066562085136298280562843591475872379573154707682672526412505847191191046904422445819786469634156279476622862027862898871406767390661140323821723835056181302252335023516098634987184788012584100918699387115782419530961628318839430729898)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [2297888753102746234881818407963,232513321763290287185453986427432558238476242590222513405716327415240235201567,287133369458513520538153937789320377380,308303683483742931675690023,4129919095638926508367939777576,3819448341754459178,15603482558542191015272718776292452202377460732929760094693105110631208756648104637493,19554233678300153738670968645366858,10385831803403281015463050269537357,15603630781462892674980777588185635674418578479683768826159936729438705933194097079376,28162198897455138520238459411564519284312803496946865998754923282726958189,15603482558542191015272718776292452202377639204225562788498422381345314570439649080432,1904721992009544801669435499344614599969012768841873736232302015312221634917872754,46773717306586240691852218624334817233959721383039,51629088788523648864589090203261835524405323797998454936220805,51628622972744258043825734993177005566802125874350011234694278,51629088932196932920831178648420408860781488219901535001556109,3464771155711325488412976353669900063806631009091319873888101218956441,1904778079907075510365487810864381979301265131996283991494025615976585374891029664,5149866564128759205556052216801332949319764334780395577876819047330986,628645820816498926459479030371256463540010294772997507065041401003,76738991254134389039796247067680256345210323833075318873896112,5567528504756044624751948131690926236850266519215637594627854564078776,2139403409131369572242070615472,304684726615631593969071548,37191878787283050477004,6302376026888217632274304268731956728618257716819344537044,28383418777688489508262686334265030498661535917831460227883574291271562715,6302340091485735932581366170297874543468643933134918039004,51629088788523648864589090203261835524405323797994056889710045,2208746185218627072675532781023,696941492232277951451603720975364631344610,49820964837413009632594540168698221675995611875585105660786152,26505914521304199945610137534146877478440789088549330608721157801934730739,575684125801382380711618763401659761847799496752220979444659357895148405564461640612752061251419206989311]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 9298237218748535763190438481075926434687759456518453263724742839386154470770685086608731483036083828963296287789561349357984915390095788013037280155367323304480291157503937743899162390652000418560040121037298518080392399130742208829141867078763320878757019124409096579728696332860439401928323376763665016965981126509271708944598914612272032559636499371680210359923998268281920268331397885490003772986634110183930577553548042563196524674676549908971196650207117926662706939331941550633662612174248242727079178576696670058623153552821274570571682749272162776677439933998714482249490111819282439475085502298569758917196171290901048390239550409844065965756161425122904242810713403135352386890360634094806877739802941414118452772309232520065117875079410876546786810272999935201526833916337172260104089054848936662974052661581184152427525872086084076740173100868038007578957992276210591616581314819311542908780346446317320006413791626471983161737996681315717343780257543359060365195732065752617816471101201995174276419068457568068193660846199620339232391880114632871318763557775785854706685373910189900139028156299256452752487583985933002723079348221092647852091445233370141505105447518026067662265097122961591112645357935917876085052274783110397594517424520358534898440785609090675900831909038308780558077423189061378703811275102433350223259642363903200372141262322968217093819604205232814087490139491920104154590516823553350630523266306142479620312561421064064931924480430759774621140547047505585011361987895218947619747668496763133447629798207381009159911077571492129852282647664406814543425489235782859794179034331366952344497509777548471414403737147762236398777412131187278746402253487448574043384456996502874917136828522800736561600636520866408668866171666458176100424435274761202132719463097504307126816253442519219749943442342101122276178724210844739734293434048115251691094933492317556141928169677916356962149189704658269556844976200202667052587612811353447885020318839307017179143461691584784946048029858242051230531598424858677572442345509711901307044600716598148680959572880231777543091968249337944370784728411151615511775959711015730765792216795252846526805241012586253562755205975106353750489584331867584088967235106643164668738103409043582996123550724929408561123895424602748955506549311320908162665926117338636414042895506636865779533393437828404156754733498335912487559297593474905116077340990432238721285183532220328556787134290714628441997096913995744509920665108001675720829541691024786748198324082377098382007876736388159637329423866039777085516988857823675477170375902535297728911114126380486042309085653730756297406426217254328176688289896845899683703042542738938824672006463689081413853035636442002157967265984255692426357314984148352284262117474804176594346821610877908824525626103351055522026022881068529023788806238168777754958732641264427225354752858116002896784852864168670943536380066463911414)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [422945697718667662159742523833279173908849505967939172270712600096,301058836564314606005335585,276876482852898320895096354,10714357139868113640258813709861011719196622778952947066811096971246891510265860593027914648401477,769328624448915150663698822572380316123723149612463738,28383337879748540895375562798681762673426573903621322869768252956861576828,127823729119577628797114112215789601062594018179416693701185978976430049027093775581853323,28382569432400834585264817681202665030114357809604658385548594306948052623,51627593042941652284336331993391670035393847354483318761764597,188998433318277466210060527013965511817124483911071486409169281912696543888575917388412663,1548275165743329003192815837303342790167557857171848035530210782669270041275601589158581319417,81852388351840070930636059544868132313688232474369,82961315465911915472460022421488973678486700834862395781003012,3464767863897957156219996499710396894940294653751527615060001431009125,4044479120648623078515447506189521120046075908036133549027193198360431,7602063935608667790780011359487680024253411235122759481202,28383418785908579544283152860183406889167533795506253116041046332443768825,2178967920445292723932290529274,2297888753102746234886381811707,51628917295703762808813751178400496978024186657771508716582908,232516855457406678511412086287156003332673966308120323803943594289969067505661,308311652477173974347134974,232510008790227636922489386442219399466211695560082528357647341749820503308287]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 724898729458590016304032548835625983070099189881039330693967109476887602509570940720960062797548820184503020644919498734239012008282497376958351376916143134432174825957193672421590459310092609549780027450686743280161133093241890458013871121232321290792611496392863129668371548063118717801091392234740614044214112328267483933992985210563882922069066462354869892478208416285174861369979130550000512951648569051804720648009285721114191451985760166699927892245629670677077171554066677549415252776609995422300229626476432230664279007351591596084845857512411480182420950280525369769980776411096743671999785411564760801842451870919895805459456875815691154404737693038754628687137870804012326345827468531467241872108280903576867866003980227308558044153974251415645379388559202476178826540472988137622852932568719266640025546207409193965351102544263598448603195058053104391427744819821994368237764325100159296433749328410957439507292434473835177089746634062928642962346424761610849696044920674037161653198086706562149419319600443355829151641917517891681216915716459840415433408820642085031247560129645783854259662597866568165944212594822155697338134371299461806737738123324971160656018253488645888245404967127570929549640890571987649247916748611546298577064881543162308323907536028456672197443990851048422407031002103732085323312547250517663717574729027086214606142956033396689793907933352043318834771231032297764490743391166612750544141762066593605831204422237009140074042364334046269231116279223981993640299071919258337292214354403643653755248952504659886722458880822602722032262184493929639776572213259219787777170646370877086573062967038438457111293492664674553150882978288536432233560275095674179933906709374684235229649297887128270052886487362037697527302947855722262276962646979299746037100152371457974225930872301503643007628800140336781666024027770432359137740955663721604561761149534482442255573380685396979593297845439484211612608657570899309274767778500912113855486032846356288086965195117640242335914752955595419528615989570172626227675979642929037826568606598766988673430339323852470800607841597094579053308347490856626174931197731109056439393346753256790163902674047025068601633736439706270163470857969664853923559222935833879948104223759779702362138197891515799447338302436957216030266123483298851367739318909904282744045957488288215985022519312786534892302161561602242065027942929207437161754572826601936539301987321907670742759378785876593747267970573667412867088534778653330871217484130464421387854062040278618939271030412296155986520154452288087579536442707779539739679200435186703944005260810506795246049284474853435387127360124699960872054640571982228044000481225267928793888909069710089021112064932753632952005723222451582307136863070191668613603268477338437150463698978407115171756)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [2386991415808124235677608491140,305893801810869588326660229,93910044675688645446528120361820892931776385956201,1531978877932653114502668271796067764879158086298222942279893904661216783584861233928495905131,10127113704334950619196780080748165732237146098005663562094,82962639700711438428639586716725210185875841670066930944063858,10385831787681637027841510403783027,3723878398533872699523302996348,279557722993891028849299595814120461309343403593354892471386961870989197261186,3763492480676610742041685408131,232510008790227636922489386444412231981173237337968107036976186663752049146244,30506011848043778176238358417947013,25475944480814817207829395441793415,425574947808184233476798856,214866466393233473737253236545864833017187702937247373241579769532453822411745333006776721,1350402616338675437877422097699664854399381,3723878398533656460770491021718,19489302047131354287462521285877158693578141355122323882865027234230701232309535979933,232510008790227636922489386443681302702083073212574867560006206882549659285918,299844891680778949317245343,299846662568260596524956077,20447125229186971148844974011103662,696978713942564241822819398456502809278895,19797890041791246993900453969017264,4995971333752116876911113419877538653989452209,295009337021345648611604914,211586961295182409473636787,696978713942564244240671073714558177655221,2505885652245102110209297267126,227305653569562776970377655,10304662507381364878620179015973306,15603482558542191015272718776341504035595629859384155125995075873507657587299077798347,422943085757691957290571622881240795565242581264169846753587411407,22828642209825371350375503758922224851307283630022686776796599746074430455320529811924,17039457217298220089941770164178667458045917653,383170293290847659277059396910801041054619024484415973,104452971084218373341820089070209160003989955340016676044588844093339245856059957012422938392657017326,6302331121519659821616691001532471346464846353778194299375,25317308723808541500220907006347727386126730350879265758780515988769290439498085382640,1904721992009544801669033053752623542442059039025028063155179278194299273558047231]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 12626387488647799130060306505121084743981321947694030578345384809442536857830451755253465912828348544911665076462513246207886528512758621210979135069458537088493255593013263244068796315245945669433120631061137599049479208591523314516010520367055906734421297280039849946124654217181597740825989516981387374668877310924115180084117864290526965016039344015635003856334659473315930966071792223599169132051824345850460131877940780895777625546608452677687401878827352934498443650355413083240845323439675022667580259388175866867366739053917964209123284963868226930092723179451360318027391859895657865226175815307053243003977736797267338251687662520005935645703784658223049763206826358051562065590445042527395984997783199454659047907160858380819123509525043048042860962567593038289214586878216631829808812323678181601109713099870951556247805982887926267762735666811498139861858341008863265088535595984053102258481092116476958583511999719373526731295973820458972331667026645251909588127670766438659520914916153450453799538953344421903669096035303455733510115009428457857350734949071975389505346563509233816954245245159409351693110370405362195604763947211119607131596767685535209813305690489841788129967701173519708888448266391422971752981604905856485500377920671384535473696217344047707829616202769685604272288597684548628283870067573199798229071158641982340664685415764627318040164219082131741984828054674861986577308111774458405491470389373578832578948758304685642820301999830809586797198599551091619112214290702732342266453780719086475597883468769573183007344939343128067088700609632033104826224034128944455780028737540220382983031770224606183224083397014413744499998650664138967989118280183524519962324019081466361635581376123592234282805797923940714446224726051674670394005553010820950652567678306070953538051418310436247233852839403530833146806061703999400540164616752899938150238535068626330790273887572604468239381340347667621840433054784732134018620785891674947249121361597121422047571205079884831410646238630552481858317873379063418568264618816666427572782896570664481748821874547186255883548036504838823826057663574112729275793267936466095700960388565771483428521405820377309736596715134518540997831675841371309683198733057996203706368476568602005966017597320620675317665069437601854265527420420954969320231596651618959125092521628774336039259831584790680346219676140571872250304706083988993133377051439393419254552546269564301521299648171145015377788681224310218757738866883243021180332936067563880377037488548991948119857726563190044220837783726465612997878461819805114711695308445576488499708487966802355589928538667039369860824833492722662720760182745639954120835584657367446923985044534540323986294652750401404513222679082703380701856781211980114974847635409420503660002750705780588007382048187604840730034119493227949528701113473909697198332262436516428060592855393429574677615135592878063471133402289416607299337494244302393189958204318031807848)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [33751197348352005741411744967604736,28382569432400834585270814587796043063499141187018391915108614734131542539,10385792160303081305612928500414988,10304702164988673973479291074099725,84415795567515961472821507958223419918,33832327020622881016240913838127659,2416735833167969238120587770413,14318407026049481629844376046253218470037207599,3050435389646198234879079266871,30830530401702795198710924717505088,232510008790227636922489386444412231975728717276505067414733685130674343721538,28383351361364565979127022038047483892950850068404802545937551725935508035,212686865177167964631703080961911339591,11463628500450274102356965198552579265586772586,3050406367900273920504092867195,3109852876785516261938224773793,9637101272050692382740783902378106544633415141267077216936,9931340415896943043545586531590965907888213052726328834729,10029420130512359930480520741328585695639812356546079373994,9735180986666109269675718112115726332385014445086827756203,45169180348117432831279436596258061040548548479753604215260434179971398316,1047131988947579935105958807253645249568005051564409267313677305849913053656665477886381898418,232514868320699967910669901556857968205777651644332720446927621131320448826036,217631442927400352914782902,3464669120166117503084083475741934192361538339370888211946777880967863,11463628500450274102356965198804824826259487433,36602159508052907965131,275668146175924032565721805,343791780193948559228188343305515717209861965159629639709237606395387482913496,696969406425897053925368457537443566369498,28382569432400834585264817681113440271248752396783894780287184597947529948,422933242207778015513193783671868832167903111993045830681434929885,10004900201858505708746787188894225485008328842578102631135,9612581343396838161007050349943746334001931627299100474080,9539021557435275495805849692640531493188232149434287569633,9931340415896943043545586531591010644194629364713289726690,10004900201858505708746787188894230321301975169047545035491,9710661058012255047941984559681370958047177257588293417700,9637101272050692382740783902378156117233477779723480513254,1904721992009544801669032661370899683123462287240155737911049064498939802082163432,4327494373319885465059569115337447507657951056790181560200861433772778,422933242207778015513193783674527612717640683422712396754788170475,232510008790227636922489365486843102051383307132946402399487519407543087676141,3464669120166117503084083877307818860581397222205970247863412837759727,4327494373319885465059569115299329899820167546256613834881050614741746,422933242207778015513193783674528586411976335120418289034953276147,422933242207778015513193783651928708340338642709637244292754979572,4165734693316981626291567024815332382802751999078947056026852571003638,41966082457606793945106399726789302297524799798863966868638825209976208123,6302196416374713413613943239335219091986982941841525914365,9612581343396838161007050350032890108892832454166569073406,3464669120166117503084083475839949473119462293447031372897920024656639,51627593042941652284325421687406119016641491535918103245667072,422933242207778015513193783671868832098554290686250311764108688129,422933242207778015513193783671867128277112380803104278204412902146,422933242207778015513193832679176701118653469405366908482000698116,422933242207778015513193832679177350363745592010423146937258752774,3464669120166117503084084189567262936536486228856774158953145755548424,28382569432400834585264817680934985277762569486845062846311889849287719689,422933242207778015513193783677851981038834526410379143302276758282,232510008790227636922489386443681302702091049148457045957933303623582150343436,232510008790227636922538513103590649410279879009017774350941266700408276171535,232510008790227636922489386443681302702093708578004276764959291587170772761361,4165734693316981626291567024798996170004358941215666172303647396117267,3464669120166117503084084189589043001861618044344187410248615274003221,232510008790227636922489386444412231975728717276485255537221285004637375544087,290413231359889422170259375659781078898580988572741798985073201340558578170649,3464669120166117503084084189567258945039356344976440894545741713750810,340173277405282428121201750023994220067669207304925417738202035585819073100572,1556470559302246173349322215768831372320502330959091652844286760927683382663911556257184627488,377257298287876568737937614416297188194494401676515122817756298979323394439970,28382569432400834585264817681202643252045795902967055564071598030865808164,15603482558542191015272718776341465115804931369383477878403460420853866757573541903142,1279412778944826854577843076090733775942218399299501290148931907667695524307384230032725293864,51629088932213376687709758602105094933190124267688480856128298,28383405307592000392291175841453538348055836328359464857192948685604010813,109623908305496766072283314718817259007114854153026,2416734624242149630103517412164,232510008790227636922538513103590649410279879009017774350645902620247786306373,30830530399284500837718460707814214,85080895838114635157125880259350739784,2080011867345974132076659447647800379882314,3464669120166117503084084055713785101205408108427869062997303227464523,25962445012733952538744327611398988,3464669120166117503084083475839956120638853092153991812698767501310797,3464669120166117503084083475861734192446351321555921942336712165178190,77467705229904368014004488578339148558578593610584,310731571052575953015946073,422933242207778015513193865346283844399111174355200223214777973627,208713946784002256839533280177427561341,696970071039894946382862043457019874261886,34805288373654612761776108930775937,3109834742898240070094595472259,28382569432400834585264817315559575966304731257401378198062210237028154296,2899434475798593656230554629411527792432004025,3169280048465509030704834198459,769318393937453834343271376931610070492759061934947263,10304424798714567733427097402391493,2786653345415567154309734672635509495883812790085763376336933842198871704994102214,3050356800613450082207563693000,1267729188524026611312438328267,310731423983107889224498125,10385554461308428641178211251436497,307093723763539117212089298,14273876336984860814954952079504292297831332836,3464771155711448165879746355613308620058122395324701633506624794835962,102811465047143988591255776393910810747730200898317052531673815290444409860748120906194187281558027263]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 51475659490966308494780504347355376904486246192463959268266359502023867792908609360892206719157081236735532779443799019428384886105345220899271574061980059124185318357716092329013679367530027612909039120497911820829387582877772779196753186605346539109038312252657102969754740229408195744195301826944062905503345127641938276897950186029483643943739035312234692118257227484444109325557592288537098454200179011562570011330241630256191936341332499547853361865942806781623030247786852116164355178902638473562195302829540137845498236697745535092683112829067876036752466572526297357286594832803568715440984338569968381709121541568019593838571281000498044151301270740896837068236583243052550168110323911502045603353969802197074563560665306564596481551402449224620881743547055300220073964376157723859199472345738684143212215287510622185123515528289968457005374913672689598210710417299187415283116691107560436074116622680285675775711067034014292261197775924754839010624566182013529650347160454840524882761788714054968325002394994788715800985088638762282180013411558435385940608239805808016234894285150736294102894469675062805787676417054237054565275831370929683837733397111934547426111324109578935484674779929407279534295838579146633082890027421058410977070257063170185969249109139232971538200002659703970088467460458301421097883706440004154819875247239868870924290212574269058464838310183390527339651890200802964405410637104984645400563408728464677544086426768718972845211899080553233780949750014229995401421663385342074278825879965233264939411820444489555500477177738697400406656583499003020190228156711719412321339397963864941808348967946219644927473938177946695393880093919635915846550469249809793550492812711055371791944850017376991780470205877820939660757661262081196023596343697662963528816504713482970487331030423082622877215067599741685013753039435291030970121838046658009126269603907138898028347181945758666608378037339633097266522806368488178964365135192521067460691500814269211811802670811366478651627824876991032973479320065356766492710365125799838161321586047128746574576072960490918216633097435955304648981585468385345689080685269107625309253393284218545857713170912300469722130420226659647780842997937526666067200829159576202772146767798292578230479322758108897592767258376915208769375771359772650429987813796517524018309154385369284459146671754167301564505866092008338782299880191581680047800860268068602104872114266736071592926924051309044606211918672917882726884484320509502009260230616384070960520629331709010712914924355917288165669751431039591116167477992480679951874881118495123482609382320179812685822732395922262807509687218086906692793895970432500412262697657096288276529793438747492416441148386875561436722888513702308321705573661534441736955446156658444009646857374483890193653317077149611176698322040428022236673299339781177053479230430101632847120432718455564551711465854332407796213492021601369521492309359984742701734378915750572738747428407407293932244302416483337229221941608740206314776888247820843220145092241404530384087627308286016360745372295829628309467428312932203348665630714220041911608065479941496184101800885568805522186062092721509286512805758657694698343630705649111868645200871540145568596175441802263655657768057622908955788446731584920212803252125029044493553381863656032133602390)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [232516855457413260931498535707465797542115906906598000436746641256747124276249,2179012655275465051884344228968,305894244658825940918254706,6302382017950454770569291322452068348083883450506308533394,25962752021863400093065534578932883,1904721992009544801669033053752620253394156662631246601198061060871572808432106669,153688483533182614617028387396143981095074719349258499430192728415386922539493558712581301,25962128096456822802563102191664315,30992789678531565426005931521195204,1047162825538079197583496461820473352203590430038015382666040422335888634823936346415143468235,6302367047787533280539500554823453845571232403473741167840,270826244899602522196098273,291380788044465580995558626,10127275354090751761308543300381495384018047070068156415203,7871441917936163361805056476416240265731263082213894012132,6302367049981971264011819274369250945494377924870576323831,769331915013126621159607001321222393258207078354566419,3783299521305050683868794797332,3070215825937757376390993591574,24339961177118580614623372737953047,10385851586260670282324644115528985,3464669120166117503084084144987546621651797960859189217954134570089755,6302310167971042274831237546307034489796381279880471690524,6302310167971042274831237546307034487730345943625001909533,6302310167971042274831237546307041744827038493552284056862,6302310167971042274831237546307034488320641753983707561247,6302310167971042274831237546307034489206085469521766038816,6302310167971042274831237546307034490386677090239177342241,51628966302630148956064759852034245995989141961398584603884834,34683500108955326233891,34683752310534458981668,34093276356190658510117,30256281531265033846054,34093528557769791257895,32322316867520503627048,36750202129710532738345,51628990840523947605210506496652067494966388084578809483148586,276876482852898336198147371,372364058581574206751161644,276876482906941517497285933,280504588657459513487670574,372367600356436358984777007,51627593042941652284325419028219812148272685777585967975021872,3109856504005696967994166820145,1257893372483076767402978753842,3723878399419406489252126833971,1198443233426048551935841975604,1257864355311836881521593859381,3464669120166117503084084189567258945039376158061993850732451910925622,3464669120166117503084816233861821663024757875961089161353097647537463,10385831735698269488255823994961208,28382569432400834585264817315738030938523022845867522451924716803754769721,28382569432400834585270814587796043063498816509969722390903632687426485562,164842852383184686497463024529152032059,85080409416816924345767013384495054140,41525058277012015151513885500975856941854151282339528532441304883308313917,85080734004695224972493117330371525950,3464669120166117503084084144987552604800173684821245666100417238351167,85079273245348761317871070309357370688,232516855457406678511412086287156003332673966308140135680275438832884152319297,390839825546633571752414784979673337178951811324163596947119066857933399440708,156867727846904408840717657774124088646,28382744688511225481899227500504718314472832362782028209017411114248748363,28383149087711232741496147505731023608932936919948366317604627668402486609,422941076913497130052432120074315629459512639422775586718888541523,422938465565615423231671699184714917767068700029211211815718272341,377257298287876568737937614415931812806947058183881080308534174038874118733152,422937862399875501294905002627176340386175829735200745531995635144,1904778987514758477607530833762567641620184125951279393654848950647775140821384652,232516965885356455085076455873986477031951057240083458256202087145895101775336,8578361945854708475312887031024146621250199814356363769700658371449890692751491812672591917006335]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 352577931087646823850229084201601176048064334320100950426954449989745161793240830586268786971087576826653595509197337912004342829390849934576109616323671676288150592104599231342447382996894910848122381767291777677186244681080437528084475211370950818019431023032833951966420204423898227578882949662676608868340388007608289422608754838687256907524711864427245210222448370525464464807653430196461604296288517150518872019350690500748907430624847575329847896122626613591374043357514278431127270736911914516771553562831017031202064405825886860733907437214139036752567453616931281575821293120502102095686942623142957575500577144379927069195814171227243812049989088310320019727543532142535254048966586851317295743697140494166134124742198738935628872741866080078825275178611079895255836919531003859945514994794686101195641935615078226626481337853413643271591889931008509895478944195906239690819359343640221937885842450235398055550417639453571578619010821277783109358714017780169188652013500763495709824104064800437219831571197656717068202318657572759597316351033131836544062209149187314076585446067055861018008810211234602542969567287773735655793109721928300048834869908653563358125981333750551104767884314664497038098334180304407601988287465071588480619624828739435941503350999055971528504900733091539178828565900335307085050012615856963505409205419007351602224209266817721263943174195624398154462899561559930860526829142007380349629051688650829000155387299504264955587804862928711496649095365134909706247228425058063822341852210939844073841407223337429547439015076850670121943448661834734122258216352321608620964971446543358300377765262846396382437827293570909628696671489425293793602452910760171879459217639432911748251228872791995347400912974657548462633263468093735064221223651205439965533232416313124728333950180941733400423544914890403439893879260868523856053970460980090552555899760984812793800673575496417091980368051009926527490766843140144888518966186707342481845986671397124931962163329757502624204142850997887827307609098492120968183673031192155916133534215977825766553170432574192309188502654487887003272038272618652375549908429886397095124227625748055155783812694021888823736378086705613999667985243829199803095286265477356045297369471127723944682377406513456120146996561906916547373151653195654069438271177591934024549155363824398236366699353717849323433822586671694363133405996095920928116197540433079815498260909342863453372218005251042516238122015153504698887106849636596578730951964537490507186589062333855610261885078713652648114834285524633748186535503598049881818716233238514475429941400224061337058774977657519605649746814545379239818777644853571151404668422466038666527445707600393427720960429105548103216225197793169962090783191184900566361127897938172813674387818314705874634627084924807303671375726654598492444866143655405374047176562584272386169261100672495355057012153178665568168166263673028400680275147757221602041214153164370856322077926538026258543737962211158009274379772336503767649443723388425305503218395714682441953074295683105370489661967184321670475338519739418240555155590379053832539171611152)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [6302196416374713413613942752468238787630943081486080720477,5621571813343116175203585839508947920578107459765295333336918415687309,5709682288401640689646366534165284651285626629,1257898205234696014747891711836,2080014540567569833150925644613477519572847,232510008790227636922489383450525547779072695673291899848166151417463961436034,41524370691412197862710575351648174164947733432344567742445307691638505373,769311085983241383498201750910821046530669621439414198,28383391812806915991511449478263286750555086808234520302472881767173111738,10142165521885649517986879575703483,46051916294906807707267775197168027595877608096292182380400608697389989831,3783299521305122719464814526409,305895129976396709213683658,305895129976414305964146635,3464764570478729716498480893721950746181453142365690749846529659682766,6302259276290975064629256006945340083234812884790092808143,36602375933722696138705,769324971676152621439360052039432920487115016910454740,11062389331387168651864741685485250375123779543,212691246702566406749923912839481802713,304684728399037254392528858,6081681703593789261385944919417518303888525224880272785383,422945898463335520231602258529806672108606097396585787330841591806,270826244647264592614965247]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 2339140694812752011221384158595461037211702165598599142020515796341712758750438236671557454105631538805031831873013724033191749158961105462365090046794917718421948695775195619827951697700545819014765592973045966970688053913914650095335618017064841052649930070342659373144162098164567601976290597388431529898668737890252908254204522709591691159415538487824938998602161482615461760251188808591697643068814194799858399743309574055737414131955778766964665815349961589668448645411257850044910621831520649634982042292852662252204490541460819532758989375831072826174257722183202723849685028929073034839874763769210806585923350867717133371324891337552453500223730218068581803815690344881590554122349556265113865105649903062728572510627641442730200689304881371409782463296534215873831018018831928851366044787441086467537001643547410062507868820468436731389161855078691977574147871671206825413264019851565229956159698682758977036971020231060492904606346757327372066386877913483305067345536378804593897279536356467375595622006813730035200995870904561582643969696478136444871087297490787683311222211292151153728751164331195066002015678424475147366800857223799810081443514396439808000094125702698068929322174966334680568135438143794636104636640268854921461020517704987140294044776971905483396259094897799708844829621477696802864926277952429864823316275553747081279601003302147724651915380523407712684119462712745929745357968353618491142154270111770885875117041418435660106320436111100005339660448736475820354724269963699163885853996334519246101113938945385062318509882159740575796399727468620137795171235081919120413676111388603349274495076875535092177640173861420804950318145807249561863156680641572558520343899693319804994978048466541133526636221785684885072919490392480108761257044129893684231345055218058464220797847670229049235262919698553607874747132619864790323897098063916549183762959855163838531443933754164800325200014257568764850575055627736283101749531679143109358312451958167626643992199252994057301224280386055296242893286791019080677258086499644938489900491183677127760993639530313927201533190563690105753739851258791102070741469903228732168172535248723061105977034890589395179055708676012714897094941535730274352361667183395393275126190046291631791017198685448936468602776199190542990192861565864933922950965497879667491720981566290399862344049858354790287962863722810839759716646117934949956782888239392683348669540828980471357878621595002604899428144017938074579020348518670196497858237730481755953927967237672678066502427739978494147259312632700211643666708493298541077400756108436998595468303248339591848687171866866276716652500471869015425873320987573458790481986295725243755213476146065412183315187635893051281181161781114039974701232044160791597537052802453178449089868383975846394701438528623907226385296630709908618085568078022451941621094258108941015163303339307522634128534359343551826083591881183549505768400060331168453624233)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [232516966626832333373092343480628415323357845768145926327666247985244929310746,270825949643474600801124384,28383378280168396402869587765804350719636262847400532540600236066088992803,769331915280779126331242646883745728826250241984741413,6302382017948804460978091715167162717461703674539172741166,28383351287311236518435134077373072650983514181292289428069714330584924207,51628402230519513980103668017683474813299561312628423678246960,208699100000771814407887902640000385103,8999583127050482617663711539083577924248019666438698713170,4233134559984858225778234562516545246688451763585505914101739193417814,310731569737304955201273944,6302322142054135332880434634082001219901768555238167724179,232510008790227636922538513103590649372162268574461901889827392835343111471325,232510008790227636922538513103224872516738892859315953677188673543520169804028,6302381995660458465885491490564430549955150021535344640278,769331182076780479743805679020831518240261446676300185,6302364056824432482846678451002255569211315544358512804328,3723869935314923277035865162217,620406847223585714498567714351451789795279903083749105152551830003,6302379022602670654922172219014873832742085238318832075258,168164380533103526978937993467774452221,51628941764734524098840259026346211549575210908786596577853951]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 59001049906164856884709057199920224276051268950739687517546839254804002485347894717029020135617068762957197292904584250126023684531443728424801940151173062588180397237805104943873787168478844912243230380388727713931163081130376086151007561332615732828343858103680791723422631156586807123696570359728951404123303604240171244104776913117088841199914873926306947026636766875997841670972170262438443707462681984279203848437895211056084472275686177888054518877478793019295227009911180155445206298403252337855030187595097323399537726743946462338497011463874810414375826344081235673605910427836581409781993056392195627214295126191038853498287404648179326577593054060696298953411749882503993942849877278676941645833628936497483420994169358144512418906376932052447515651668545329626753852118031040082399783002034970669637179817965739429423072094287737344303784685864141927294687474468525980250497042781128073302907816662661642537568375230021821951529016152438357856776614761383508743132076440193396089507777356266085915328933872319329770476184014347949192459674519408669931410498119934529164424258071457081934780368149630945100266588883059652449600304574095856249134702248810311981873653490660327653783967709495649300963967342110907256920821415217704823740698108977007483583855592854165793005868947060050485621182405961930510173799598178917337213053543851380788663882822994715796362805284392285017725979494792478017866005123770219961365761903572181863255596403379263640860999137468415950437275143225326795901225895649589269476697828503113876811646229283385386548415609515857298375258579296026732999214046112571353553231021155422373777358321823708551567726332686932051723064093983097816586972544675109584509715183950076505556145885641546707297016369006220101258357254550322849878351476762674252987083239498945546711971382575342451072687925918792516794629399163693700512089940108764008507848599746672625960244990341178979770928523379912223734085146367657830274215538825135850856670732996791545614484148322746252115336035858047978841500910923040502269662320759922275043982451262341550745374435033258609962829023824567133678214232192621762205721523768196810942328586858338685184204998307784420781155043329801497704625701134543514725202804281691039075352797430048909693523335666134040611113131915419637761680448905252189999291230136511948318779340829430504459836145436827181299081432929618970956833604161643352059564705447534756406027361967700765390308238832622858541694660717932611988919382772840207913465987382560531340985242453418473559073286323318304885343906137929994895603497519539195504181514925419319961654544259086234277210534220165114526614596478407348363000654882458971775872587241766483877200229054566324599445327772767386319607970664643427938682524041058422936392443560219010503094629340610271106363849269242469782319961324085480701609270153745977197181839029477165882457373929381353)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [20527878483044863646729603318104590,51628647429807879488597883000291571887876193369931042627306011,28382569432400834585270814587840655445590805543092990033037827710137975349,28382569432400834585264817681113440275240249704935977211794573054423384658,3464723423825230713036875762899853291998438312633196239070104344347237,93912497812106992156226279177347597441434406667230,422933242207778015513193783677851980919980192347426546720701662175,23192937139232302581421870221266735675837180451965115285583284612720313144525206635496,252573928583581989430317104130395325420,769326433356217692002006180918213038926197198056375277,686227027995985861230906474548101836381518960843599932866482193391,28382569432400834585270814587795972268811947575617899746288901220410901489,249920014593915945603416079047754302451,3464767852448278385600013857837578955930982186763198429827807822234615,28383378247256296534835313523405441362468735338948706123335835557064098815]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 45666285925840369673655145776872410815011047671083157538159971573615075796869255564564166341216920254812886784850966920210572351462685902541128722827795043766616417447246257324118425954571703529146629978300864421804855771740348503771768215733976858054767512698947324445563810923407959580895911956860382990053861269876192168785812501443866131808277971938352415203144471118564316258914921145452068257797039310653491577468353416852978132410540418443538165326429018948542164312036584638464804549297475215281972703730859369777864754870216529294120037503140180012309326999687217678376928648836914453530667753494039164641948514931821020684004102877298684762813079413039505230950001513726848805395301894216263254092676525246686803749399919540514216299305414093983971732508209510702722307886235032770643495381684906524613987153569206441579208118801367258299725794542780805382895502358204737137778008928049578363387581944070888565138691188496760140380825300459844248841956918880053767541239408235047478313013771352943676540957586925341338754024184630424994026596384183712972665364139491907514644884977480244773164374234548331442832452298750609669125766520537480051347818636259186735722151451149490359791865041325286598566094353308515876724042702207230345666100343804429000919304420811319835093280875263275633025629021250960788668925230370325205871481104675134447524915999618747801885169526136134045126481262441976944203077671050249887606329772406846707615321280992823101237843880943433111136585171025562279126773936901333492891137174665529260462758574975018644818043218708951512674145343972514723047515030013852075450423739483589542292749653552377819187660941444769630300387440457843635149108896506847537580170819126348751250754822198910700012253100518393389995180718431688628456790449449230845278917711891594747568645990336126665308221575502980479780582441600090514877827377995566203507894981458951815338059080759168926279864709366554001083825229861337276136240661214468412416877637163315102297668446701199487342058189676972389234992482709612982336661268579799697192594195413593791179793930571902152985013963471785370596824573529290436123159834462791242408789296116132607685243916841922374288231077292303513554700835219618504889990995973197484712923313292708219896697929366438530939489299978782699198915087572835336227475413940914898895476745589340280194680263661339755759878106190545078260980038097732429283921700051632144515797149247219211807392844511605109455804177704545327361339316795537688963104796427930851338816259870051150637385354552975798464322204563007558171379570852476282057661138721256161941544796272891538617005928082889533200892328766782730817541150377930669978318503228782053887427349057651676723043827403229277877005936744008338942047267943207210209163552222616585730768893783037293841611583129206396130322481690943141048183337885515516726)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [1904721992009544801669033053752625004345169651929129512261498791384419378459034626,6302310167606157525455668758633091163021048767283237012483,769333376202711416947650084212373463888509572880843782,6302379018949095109120614109888933190423807039628796806162,696981369477839309918227466236388059825178,28382569432400834585264817680934985277762569486845062846311896447431525490,6302322143150886096085692267905792340681847250863365866612,3464669120166117503084816233867267510448096379767518627261452597380280,28383162636804195301595446967389888696994342241739832857529222366582064314,769311085983241383497958362002827829077497524458898619,422933242207778015513194001469866952225078134923900340604913861835,6302379002505328230540660425183047690478716318250464724205,2786653345415567154309734672635508033980696704746757679193119813808634693079975150,2971186667128732985179490141437,769333374329236476098182964734995335000602598915720447,6302367043769518983927473989815861187071302578613922350338,93910044675688645446508307270511849997343908447512,276875449727126210991506715,2505862675569754654075947468060,340167644704048724891325033280701842759255820205232100623330905703813540529440,2466271571725911845522662114594,307104350061043831988176164,28383230039961872292816391073200244936942612615334505815942687280778757429,6302343101084856064850496336130484355052315975430620628279,372367600176287973696128312,422942081593164552978370502303750112783084161205256698282491823419,23071475821353587484240436497275164716099576798541770859077339760334744319114537944386,15603482558542191015272718776292452203839631452497675122045504409674639331136906249551,422945495870519201929778903733892726820080465083383035247539307860,3050424504739119251528302052704,769328625876217289877999856218128308972591673085314404,6302196416374713413617268743530791210070486055426882585957,769328624448915150663698802710930350982742656966509941,232510008790227636922489386443680901206988437859952607918170930388469822571923,696978713618045688164392671673345446299065,769328624448915150663698822572374264744963854654817763,206902069829029785327654287947853810976842599655583705246202843533052801855535908163732969,3464757987054871073507597806485511171340524050330712294622906518128106,6302379023334090495943579596810959896155092400079965046257,2118574195249607882973163987507742320776932942984887737887948333034498115315973034656585590376921801003380636422282527196655537767935]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1659727350397662791344962609371584905965530293885067033352321350514750070658044214245632554836590874697595722737454906771334649562680833213766818708544691071041173276412339616067554195348190919977475076480794911001766268698533867105136713289225600492557525903685446887882498241264313045591984750345835983312195807608398147792811120052863359784626530682315833420261807186406442593236283407218060439279192566464980521118793393335073579504499002140732154737366943474751380027174044528065014121532375010342360916383761850685350833195557914875245966535542915080003790950406873402842863941739220803975757721585311057823529650559554929890809771968490288860479985414423884224046143107024749393316958223551527014249242685443236729584396827234008384352271680500100073850782590002246527619871810758196923960952042885085921125754421512795304461474317643440426495709392986971758223033751962248808849564893778818630599921355108219819835524175874460771466616335544530559141584380788578982061099744836676298231956097897677128843325016258604587410098287996714890273222970186460075713865930150869695331125650015597263478631224020582198953213828540270292176977365705028251351448170896560980764934735358243376108313612197631209878261705297040599649996641866695302731099070525649531424815463306415292408176152701259073013495434363343495521753723871082117853922598318313417779502122509112651972845460972863047367702033580260143078987489996329325798901041757484616992287481056970531462067953228378564042938568151143028224243845000478257400841280373461060168233390786547546426370167731815051332095676082773510561455045312085870780950554020627328836224444926609874529828926641279682278963046271228157623808421913466429252668156099449749063464129925072000503973377357014215144433475694300680675813331586995647812753656209719276366385964109961303007980416492200361413917864629746507807417261438795873924401416436401050017826522066228080620638088719420794233290696006852804790390052143855308475968241698408032097299367816198324927494805974071548278018279095545371142164011946244590288107549861198693715572173055302455105614271432837335507991606978530935715234703075546431477790967338138563216641885121598724257203037624026669226919491604463270238789114099265771421239612317501963926615540533795238912546698356867570843101946031224965513548660948991873151258546557309133668949405953213196138246346819728477544135520620291181954458095025091971352860664109604677932646581249390906010095520762305736517949927827001695135704737993196624672643084925030731883157465259129755399901694898364823046281872285519624419423213302892244334129764570244788976937186524738449778496260590793003743723625955853444813006396703199588350887149300439661241683283705683942002288363382766729281651266537426049647964053028377320016759132829319059679234433694914013621796378658403330577867079694661833240577067175325504922582017118075132901934301481829857363882463336760831741973722595920289910739493865724257578822844354524)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [380875801076542699844924207697818506930732881715692475881919932757675277469432,2786699488504073651168884736196560650794367928967352589710948137850797241123096314,2379065191300214146418764805404926598515635851862167506913219016592908867070740232,1904721992009544801669435499344614599389062694011563407260163666410746204734146341,11463889843954371670837682525976375311019067174,93912765600725110560247224667591073417688266360615,43292821979977082602850201680231734125124538812440341107313855366349768489,93912587015087786278718842901778752995263375525674,307093723763539117212092203,422945697595972234265100955224012260297939506108602891870290265958,422933242207778015513193870799442995497863080409668935365264459630,5621571813343116175203585839514392438448842475180119031245468001421176,51629113308450475752533944959123059782016094294491266636793724,217629966953473944232970110,25475914766627096899858909533489023,84416120086082913803378940003683944321,3763492480381408793662777608067,769326433490071163854026534906166074505557541714708356,769311085983241383497796053174547121349685333591869317,769311085983241383497796053160033075178241299468535686,93912854934374333580380160780400013264933283481479,168830130345964014029154641981404399499,6302385010738782305334542466782623429558600764948468254678,159159039593184038692719325429832093922252819144032009743186522232129716484129820595144683,1303830852408131336116708911730880891468200902175115948902204657669541895220230249811763578879]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 725952421466768509097193785232031052874182774962567243324610573211979481472288161447281961067728228408953920197710222368255745185487177635168610348587871368207360803663653759452588516894393076348003631725555975485319311755438432625587829837110505773038478949137444308969142660952326493375458413711877514165135015185203007823961548114832437622863716524572353219546643290910123943597455871595970208294871862336909074234252726155201239703374924632466211957408956797154612216754909561953945459557048855070214320296429352518336927431801307087547142861965780538871935691048510997196366399574874194013217975505680341557780049962654052761358402720577972004465219888780469572094857620249372883758755823707249263362759516248603615018795326035492192985064153910104873377980313902071418838678239299497401798833150855845886369264712963258120601399299098017463636851209758677727785128614975429423527107280803110801493950838209413308468432018083465380185956321686079058089261851841839347160979618778252508516474287731590500578868499897718887856525574103566288840737944618586317239780099792964894785190976693647516690912011303010241463656615178243580440274189658235414130734320149572314193635424894765173059240797346236932786208535726169057926393341910375626570129369907933020557865688515695098100844646770508275512308680758662498609166543493236825730979814101697799454020274684846565196664321082791666595673745785262674688501012733469620427023897185938419667961465175064298118392873710491694492964415371109138967282896382732475520446203160470305177537169437459398576259748379767278230769487850593214879323431919683460390027892729771726754970820859606880148608782976975958743300645803236313212565259570380389996765343270319707954712786482802059027000577114782173215484620911301682130350582118205287628312797309861568969447934503765534973533124359064464904441469367095701850885323496477930720309003681387838914651240021615479334785653284108669772902055322401437861056205623242741047506648423391847125968270232427344495170399606613189892314065511660324429823565322972612819648796545929236956099737626666162234306793463553667845811564041941519876088507962160062400446202248561282345036719519029127553630897886461146595163068397037859573067405349789623959127041947521227107806568195963381417142823902438999740610637315238911159930049950366666295214312817839227595810355046319637493794440645526459487146393574553664626683260081187166527241147167407985584510905108848576958125211227104908147921905093130558334178637436939133508572805597924333181612709040817170358559269182891532434470354226734320845269282760520012211648119250921101497782004833375465734598401936335512562216003262144421051814666416723455012765042781585816451094524766117057557918643698910117051104568354610445295184335079605873145296289113385491624929539913003274188482034307457601843867011915883158328619312260632388262731929683318916490630450329880756570583354087021897121902371589324)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [528258590493150081184029433022596999437309032685543661757680371773,380881433777776403074800924441111062672337095313036793718821530736521857255487,769311085983241383497877232331772225266206747736885313,5284768308102671216168237509793912857070906180420387439733326759118915,769318759312863167069000977410319833766656710941132868,769331914656516151790636514367792623009944460267407430,93912854956152405063320222442055988140566449014856,93912854803705904682739790810464164011134290282569,769333376336559444281799703184911085474151008247793738,93912765731393539457887594637526922671487259560011,93912587194763522315262092381844892230796218517580,51628917286724296749052683648957057365815343785005459172542542,93912765600725110560247224667591073417688266360911,769326799222178081557890631305932369811071514973620305,93912854934374333580380160780400013264933283481684,51628402230522437295626888186398109884508202327387458665498709,769327529973138307797058833011439174048790609216718935,3464741532411204003032303637812433509041618925256625694236501398046808,422944693161725620606465403320299928050071686969411446737334487129,4327494373319885465059569115337450166114259542898171552152494709459035,28382569432400834585264817681113391260618705813263122858417572577597507676,93912854624030168646196543748839959815218502355039,51629088851381738516813265993600668712925658745492609046988897,93910044697468046563270615331360330020302104086836,232510008790227636922489383450525994098902899694010681238030218028715338615105,35450833906236501729767990192844369985396204369587498196544640533629553026,93912810022539771584950258254976982758957172181386,3723878399419406489255348455819,6302196416374713413614610287133075484305968839390051387841,3464669120166117503084816233780135281228016875692832308106479633484229,6302196416374713413613942022152901564354594992366784825840,7552521195680391174328944801439961088647365852753195485684,2297594608191347208232497642174180215257449809780659847606845711469082840214587903]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1338465073548584364349347759189670139647922364145269330438542845698887869630937096116488904590074255460204780026176444423275220415185727253417173270481518972881971143949928576813784697266839248090723799023698599753818311533220472710391141567012157125145177583544272882682884519840719621337025871057208803229043100510083934554064443061201857348700739979894345134799496344370667920665371362729830107623503288084358521772784751412449818343045627183185777381298479641315915727301432668469170639476641297512927723382803774432862244074463977982064947077933483688150314755742256347299631656502796012257085608177957112052593424410106143835160601488293747112832635136511844208926343135974577339122830363984839167940522115784977674549711469936525732585459383992259534254789635447084076045412442946014655101176080452079086864130751261782620861503135817001888339422721565956101427150070870030894617698082539076396780336125355804332571922949253380673753017645787070429157595951753504129255040854292693349807470280239950806787401904911593352655027050581715596395833368990566616482433317488800005120970145078518613069783850167648589570199784565034463934963529300934638774062009516096000582991710335139745418404012621444430941952578307852105911063974424044983446352391427100280037924305024439644256413756039899334329009884579206552960285542584366587660251942567379569412890559207100437416069918828993949444375088635835869204503946993949023156995383297328349272372943264507306718505596305952350036184625270685534755208277649494265391073985536760668166549400829658310863318806600211507193199183070288679826423863925595870052418302860459440611714930178209328015261731465544342299815759085866637002185547507719483265923649766915131985279552941119489445169646093222372012796718696368680667134633039404088952582260168326694109418823524281172317043514818368009662812603948009747049330296424988089823460948886162492564144955957702073064993050281944904198049542281463582479481016414442032478315485797494283262544273070331058423525558568979663124483836790960531260281157568232537234066317305698587321179832957833255261524927273192888528728024145193038702885279970650027929488749555493688695757640512413171971498964116236239994853662158148010815163282325286291146880691299927336171084927521029633215878763490825728736518146759451128961435925869628880604781489982692812630440862424036611118592130679402537190075971773575359114706530881679802160933581745730849580639359030304874671713380793934796412314905503001479318888096232033380358960998925814523123239846130114391746657597757839874332337826131671016275549829409391120567066220683632248949426896414901105006189870487523691906086294971049006132468177107583802602489291948322445737697073713365969787895279043840017348027165048697742949306437167449001781603393830039313361570613896171488183458850377704634130164680610822288985697143095302916180708858806227593763854126325825317864124582574260350568096468696162085871141459646233774720956509854363804586342937106086122490052)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [422933242207778015513193865354925855078146201760405969499269155559,769311085983241383497796053160037797905020938349497196,422941278050534744477453483244671839850504413340435591817801812846,11463628500450274102356965198552596858847677310,769311085983241383497795736247387593273733368734075776,232516745420400811983506141009564560801429897979887814265213383998845299477380,93912720819558977462457692111808744260331795434378,33507808469375222360948313726897037,422945496434588316120844455834916194816243101401462130135732112273,769333375801140105709545264476908140319759244832590738,93912542413597389217472559825472267263081041939348,769333374329263700017170462060896090788132382299179974,51628402230521340946380545663793672136318167968852612153134033,769323143817802383696743036267067076806994790771379157,6302376021043103167205142161995468713000744762548216450017,6972930183753633375153657046630359565068480684205476875672850134712686115895829704608423019175488818911398900,422944692965572178781884469220573736968311271998316678142466771957,28383378339412988463815315921414165254168327153688453780158819294266739707,3464762923568714688598922307120805918340020641129807512292075614030847]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 21492836020376499652992653204323155767217525807235195880069176240133376524786428870133288793021426139940749671643400634394136903693549439236999881815415200211491443181103562800939018218142877540781048969973505583995324449525967190488433822319619493670024013603809752788876343950861958810383505431197901885011429008704922141727037599607648238914969610722908838024330800073550072375487841709373074981021244322824316133360458906277407357288343074639430416675663107580981837516432241049871056590020859864323211708537407817314714629900158786046784028143062546041306038785312478797641142166903428910067278417947443091057091946459038700769174528954432523968247136920523280144445871745806956814107046047843023581376172821696018261240396002207865208949827075882120090510402137808362988977383214697834838551847718003690349774301343908169101572694700541555022253815041678131037262539064862957564309045136485199553843017016001384781153973300181905914999063112964767770928823878342650325699298564779071490160848345487828696930852734810535929426057217092301388844193397579447956299644640590452928831573536524395822266469639923132720643642977890070177152641698289324510764122789666793444791852971890976467884442976517324603524913163316861825776963906180857043333358449285430229313955830731670561394402019749531360586172221083383488237247540703741927495591601968972509782975278709146112373139226165868444681430911862218369534461035646480109609760228765412541005036954919381083886169166189125308818561406473450279038990737504695807732055099632791784885676801200250268119057634755188996354170313609326719148808866667147225071325264281536417213689141017632747133357126795961275756505966883224052313753981602340263503379875927982070511140910101055896550316744994259184281013315374870833431488783850438109585804958806388365421351008007249213880237442080454993787793214604693882673109575419774761169174604868044157542198723218911421510660100225318469223676079004252132015639001484346041363655453648326661539227007047141727447218205377799310688848175472106392530038894079608572410359680408521813900810853072972444748442532080565681241211009236208999920250950280101540022040170819512931587134358585851865109471343333498471033377747996395983751507099684543151072350241542719068256582076975410456571775563986372451074706704712754153297218272050001087227268258379045842954195175041514148568822984031107045038980857844444638598783503332761241636378740955476292420514405910024404979553809060878205825211740091418650043806212469501452699450870969752010324247557549091816290234944793297412276464703419935534129936549590719166536358154143231251107990653293899910170982333983151284005010432261149908333453087143036400959858626291993841927238491464211164235203759831930984518786416450242644817121113033450911598705198635724808523734018319441009602555474951775555733577169522445988492302925809012608989240241506186205813487975934831668782183324080828592047148192)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [11463628500450274102356965198552610052987211123,93910044675688645446508307270511849997343908744565,33798380764743577292152,645113318860189357442411805394764753060413352102098051948992056697,769332643578445034565711360216057306214863016014695802,93912587015087786278718842897794256275342112378236,93910044675688645446508258906543053633656416685440,769311085983241383497795656962399514595139862431255937,422933242207778015513193854463230927410185726469325467866677169540,42187652886250576425747416730769538408907815288938892696496690338013695365,422933242207778015513193870799442995448345479428585563525024107910,526613085935828875141874463842032679074954678851892130457840307591,470665930986907869708605511624447396733627610744375343241210056072,5068980131464682898212119161131702373520139947829988105465181424635274,526613085935828875141874463842032679074952261000379001989057269131,11463628500450274102356971249931356153805327850,769311085983241383497795775872351544614222196544687602,769311085983241383497795805586540593285924372339805689,3464669120166117503084084189567258947635752374341412883029412227108347,232516414123140627553095896376504724479377121982896693845868184141753906155007]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 3229627227216560471174800229052228772852758722488751889336416396803678398557299147700171485064863718199819943275012339676524303377523913148354083813198211777052951482163789836778021109360962841913861247818462511651178614899504645057861775301303470875929982002616717958630394691210950921504826008115758589997005182036963127404083042422596163321179602257792482793476687377859623968883757772594470736084994308781944442094979900159205685675701599548996761219262517125695929817659213890735157713583565914484088580592386463591203908295490815372296936326480884209039258050666406783948731997153024982937230339189697433284486153562550033805159795671029968242127507789358870617506028373127025060452970725333303424314107531156362717075067584359997960386944003989453522153852583370764228190500408535913793204579136830992404035620855927769163744585542002937188119328797560551713902942816508018114347303844690088076820371067681649163074567029523722080032146647019947954527528253587688223036996085342585456323302454209098548398355998243708231527743951341054935277442957727276126016947203874765024700570397943669873768942897452659306873526222439266085134524924683991182118464305222108478389142435626328295258936490717525292856494057783465751285264701980287437637534680589396448800135501032747079552819540812632883985007345007910927650332007114175561519419058414485094186822885594093563083940030564214332651193853951373537312126841015241733918021239335288178158414695250565685074343237202007372741258379487433657161500318486690407179077260177177348318316553464650671170919713326244768754141832943175795701400572439931937212470289399148551988405106597159740133983170979804739928962914652084255473714963292685977021492386069692642718953137146447184118844892132865354517198122903637484848329547407849081915610542578715681605177300899728062405455796553800053143205006650596805513441351342783344804757934213989390846711960028042631346168282415674019604456581348761530820144905729577348576361151665361580141148612553220920644318546702746989419711726429173651824388085178627113656066850449017036023667671565642692655832988328895035935633704436682075982101887442626609066852521082111575292978269766711380997680137390309107731652943967863025350126838310669648994545305339188463037530701374254857865130387918121219753046102793956814265405173396242192625821521712030767204175903686306610891239955021570768059396419951276853284478988207090160263582045425246490367926463589481245580253522248536743085990762251135786103743107715958698085776078418176421775697403380566699175504746316932287254403065505621444688720558893440788765763587977061861287182012872316913031191384648760443342821830061211283664674000256386457176339337835170450963786079699671403730597231215954146771573437444643410039240903220770615986209893426239565722314718273651214608919122930751780078388197358490466225851605982896966426360191482909427958333144926796385227546181257439182390959364)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [1399368713433871350385371728338937898651216]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 81 s31 19968 (Replay.Compact.unpack 81 19968 73492966860530768824300566312403728131813013650888415665489173378028113095755500336737102504870585615052804341217548207285773702183806758148075263280754911448203734634598734649724356810002253677356140243419732580366568051131694293071149505543378927544604753842188591895070204770554983922857291339912600677772390645986833440092148467303498116854303561125847988724009455493332283560224825650054951511222498386211727208401823179995130050016)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178474632390853426782121135165678360742245041463627051662674982915276800 := by
  have h := step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))) 20048
  rw [show get s32 20048 = 231584178474632390853426782121135165678360742245041463627051662674982915276800 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have bit9 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (231584178474632390853426782121135165678360742245041463627051662674982915276800 : Nat).testBit i → i=41 ∨ i=45 ∨ i=65 ∨ i=112 ∨ i=157 ∨ i=175 ∨ i=180 ∨ i=182 ∨ i=192 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178474632390853426782121135165678360742245041463627051662674982915276800 : Nat) < 2^k := lt_of_lt_of_le (show (231584178474632390853426782121135165678360742245041463627051662674982915276800 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178474632390853426782121135165678360742245041463627051662674982915276800 : Nat).testBit i.val → i.val=41 ∨ i.val=45 ∨ i.val=65 ∨ i.val=112 ∨ i.val=157 ∨ i.val=175 ∨ i.val=180 ∨ i.val=182 ∨ i.val=192 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
