import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))))) (.fork (.fork (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))) (.fork (leaf 1089541) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7231862348606289805445) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 84122371432581)))) (.fork (.fork (leaf 92918464454789) (.fork (leaf 92919001325701) (leaf 110512261111941))) (.fork (.fork (leaf 92919001391241) (leaf 110512261177481)) (.fork (leaf 110512261243017) (leaf 7379382255801213173892))))) (.fork (.fork (.fork (leaf 111609893707907) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 86321394720901) (leaf 7527046280383705464964)))) (.fork (.fork (leaf 1171471) (.fork (leaf 25840603766799) (leaf 7600770206283894702214))) (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 82209907429036952849072140) (leaf 6493974569610265067656))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7674566190327676371080) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850312))) (.fork (leaf 7674638256168252833928) (.fork (leaf 1204243) (leaf 12645793161219)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 83023128322179) (leaf 85222151577731))) (.fork (.fork (leaf 116008477155459) (leaf 85222285795459)) (.fork (leaf 116008611373187) (leaf 7748434236364146507923))))) (.fork (.fork (.fork (leaf 1220629) (.fork (leaf 29138736029715) (leaf 46730922074131))) (.fork (.fork (leaf 46732801122323) (leaf 29138736029701)) (.fork (leaf 46732801155093) (leaf 46732801122309)))) (.fork (.fork (leaf 83418980732527781374738436) (.fork (leaf 86321931657363) (leaf 99516071190675))) (.fork (.fork (leaf 117108257235091) (leaf 99516339626131)) (.fork (leaf 117108525670547) (leaf 117110136283283))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 99516339626117)))) (.fork (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269))) (.fork (.fork (leaf 1237015) (leaf 87421443301523)) (.fork (leaf 100615582834835) (leaf 100615985504407))))) (.fork (.fork (.fork (leaf 118208171548823) (.fork (leaf 118209782161559) (leaf 100615985488019))) (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401)))) (.fork (.fork (leaf 119307280507017) (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 87421711769747) (leaf 120407194837147))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 120407194820755) (.fork (leaf 1286173) (leaf 103914654638235))) (.fork (leaf 103914386186389) (.fork (leaf 103914386186381) (leaf 103914386137229)))) (.fork (.fork (leaf 121508719730837) (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428))) (.fork (.fork (leaf 8117414157133615939724) (leaf 8117414157133615890572)) (.fork (leaf 1302559) (leaf 86440483642843358226989070))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054))) (.fork (leaf 8191210140627843104918) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)))) (.fork (.fork (leaf 8191210140077751713934) (.fork (leaf 1318945) (leaf 35736342749209))) (.fork (.fork (leaf 53328528793625) (leaf 35736342749201)) (.fork (leaf 53328528793617) (leaf 53330676293663))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (leaf 88521357631641) (.fork (leaf 106113677910173) (leaf 106113677910169)))) (.fork (.fork (leaf 106113677910161) (.fork (leaf 88521223381137) (leaf 106113677893785))) (.fork (.fork (leaf 106113677893777) (leaf 8265006124671624741008)) (.fork (leaf 1335331) (leaf 94019318472835))))) (.fork (.fork (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 29140078338083))) (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 99517145063587) (leaf 125905424130211)))) (.fork (.fork (leaf 125906229436579) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (.fork (leaf 125905424130181) (leaf 125906229436549)) (.fork (leaf 8412526040113556504708) (leaf 100616656707747))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 100617059377319) (.fork (leaf 127005338443943) (leaf 127005875314855))) (.fork (leaf 100617059360931) (.fork (leaf 127005875298467) (leaf 127005875364007)))) (.fork (.fork (leaf 97318121824421) (.fork (leaf 92919941079177) (leaf 128104447402149))) (.fork (.fork (leaf 97318121824393) (leaf 128105521160359)) (.fork (leaf 101716168319113) (leaf 128105521160329))))) (.fork (.fork (.fork (leaf 6789194545579406164104) (.fork (leaf 8560118009301034123428) (leaf 8560118005452542083208))) (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (leaf 25841543503907)))) (.fork (.fork (leaf 58827026571307) (.fork (leaf 58826892337187) (leaf 6862972516324592599178))) (.fork (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266)) (.fork (leaf 1417261) (leaf 59926403964941))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307602444) (leaf 1433647))) (.fork (leaf 61027123585067) (.fork (leaf 91277957943850287122169870) (leaf 131404458762415)))) (.fork (.fork (leaf 131404458746023) (.fork (leaf 131403384938639) (leaf 7010555477762724118670))) (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))))) (.fork (.fork (.fork (leaf 8781505959233624260750) (.fork (leaf 1450033) (leaf 35737416622125))) (.fork (.fork (leaf 62125695688749) (leaf 62126769446959)) (.fork (leaf 62125695688721) (leaf 35737416605713)))) (.fork (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 62126769446929))) (.fork (.fork (leaf 106114751783081) (leaf 97318524493969)) (.fork (leaf 132503030849705) (leaf 106114751733905))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132504104607913) (.fork (leaf 1466419) (leaf 63225475784739))) (.fork (leaf 63225475784723) (.fork (leaf 133602945179827) (leaf 133602810945699)))) (.fork (.fork (leaf 133602810945683) (.fork (leaf 133602945163427) (leaf 133602945163411))) (.fork (.fork (leaf 1482805) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))) (.fork (.fork (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 103916265447589))) (.fork (leaf 103916265447573) (.fork (leaf 101716973625493) (leaf 134702859460773)))) (.fork (.fork (leaf 6936804533563976614036) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))) (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (leaf 100617327796375))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105015642742935) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))) (.fork (leaf 9076653869361651925142) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)))) (.fork (.fork (leaf 9076653868811560468630) (.fork (leaf 1515577) (leaf 35737953542169))) (.fork (.fork (leaf 66524816023605) (leaf 66524279119897)) (.fork (leaf 66524816023577) (leaf 106115288719541))))) (.fork (.fork (.fork (leaf 101717107974313) (.fork (leaf 101717107974297) (leaf 136901614297269))) (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 136902151184567) (leaf 101717107875993)))) (.fork (.fork (leaf 136901614297257) (.fork (leaf 136901614297241) (leaf 106115288703145))) (.fork (.fork (leaf 136902151184565) (leaf 101716973658265)) (.fork (leaf 136901614280873) (leaf 106115288604825))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136902151184553) (.fork (leaf 136901614182553) (leaf 1548349))) (.fork (leaf 35738221977645) (.fork (leaf 68723839311925) (leaf 68723839311917)))) (.fork (.fork (leaf 68723570810925) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (.fork (leaf 139101174472861) (leaf 103915996946589)) (.fork (leaf 139100905971869) (leaf 9298023808194401697964))))) (.fork (.fork (.fork (leaf 1564735) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 69823216607263)) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 105015642808479) (leaf 140200551833775))) (.fork (.fork (leaf 140200551833759) (leaf 9371810785588751483038)) (.fork (leaf 1581121) (leaf 96718788228421268288241712))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96718788228421268288176160) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))) (.fork (leaf 141300197744829) (.fork (leaf 141300197728433) (leaf 141300197630113)))) (.fork (.fork (leaf 7121298999747529801888) (.fork (leaf 1613893) (leaf 55531042054213))) (.fork (.fork (leaf 55531042086981) (leaf 55531042021381)) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380))))) (.fork (.fork (.fork (leaf 125907840344261) (.fork (leaf 125908377215173) (leaf 125907571875973))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125907840311429) (leaf 125908377182341)))) (.fork (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236))) (.fork (.fork (leaf 8412670172895966150788) (leaf 70)) (.fork (leaf 198) (leaf 4899528711))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 5839052807) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134))) (.fork (leaf 14430052551) (.fork (leaf 15503794375) (leaf 13490512007)))) (.fork (.fork (leaf 15503909063) (.fork (leaf 14430036103) (leaf 15503777927))) (.fork (.fork (leaf 69521130762156212991049862) (leaf 57729259987013)) (.fork (leaf 57730333745223) (leaf 119310502125765))))) (.fork (.fork (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 119311039013063))) (.fork (leaf 128107132035271) (.fork (leaf 128107668906183) (leaf 119310502125705)))) (.fork (.fork (leaf 128106595147913) (.fork (leaf 8560262142083443753096) (leaf 74))) (.fork (.fork (leaf 202) (leaf 817072465783336024931681452042)) (.fork (leaf 14698520779) (leaf 15772262603))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 13758980235) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 42336231399437)))) (.fork (.fork (leaf 130306155323595) (.fork (leaf 114912724082829) (leaf 130305886871749))) (.fork (.fork (leaf 112713566560397) (leaf 130305886871693)) (.fork (leaf 8707854109071898083468) (leaf 1712209))))) (.fork (.fork (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721))) (.fork (.fork (leaf 8855446076609906966728) (leaf 8855446076609906966672)) (.fork (leaf 63228026200147) (leaf 63227623530515)))) (.fork (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 133604958691475))) (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (leaf 51133264076869))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 117112149942421)))) (.fork (.fork (leaf 119311307415701) (.fork (leaf 9003002018649834406084) (leaf 9003002018649834406036))) (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 103367511432038939215151126) (leaf 119311441748167))))) (.fork (.fork (.fork (leaf 122610110881991) (.fork (leaf 135804250415303) (leaf 119311441649815))) (.fork (.fork (leaf 118211661586583) (leaf 122609976533143)) (.fork (leaf 135804116066455) (leaf 9076798002144061571222)))) (.fork (.fork (leaf 1777753) (.fork (leaf 66526426882133) (leaf 66526963769431))) (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 66526963769369))) (.fork (leaf 66526426767385) (.fork (leaf 136903762043093) (leaf 119311441764505)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352))))) (.fork (.fork (.fork (leaf 9150593986187843240088) (.fork (leaf 9150593986187708924056) (leaf 122610379350219))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 53332555817045) (leaf 68725987057755)))) (.fork (.fork (leaf 68725718605909) (.fork (leaf 68725987057749) (leaf 68725987057741))) (.fork (.fork (leaf 139103053766869) (leaf 121510733455517)) (.fork (leaf 121510330736797) (leaf 139103053717661))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298167940976811344076) (.fork (leaf 1826911) (leaf 69825498701915))) (.fork (leaf 53332690034719) (.fork (leaf 69825498701911) (leaf 69825498701855)))) (.fork (.fork (leaf 122610245099679) (.fork (leaf 140202699612319) (leaf 140202699579551))) (.fork (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)) (.fork (leaf 9371954918371161129118) (leaf 106390194929471084095537184))))) (.fork (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (leaf 1859683) (.fork (leaf 63228831637603) (leaf 63229100073059)))) (.fork (.fork (leaf 63228697403427) (.fork (leaf 133606166798563) (leaf 133606435234019))) (.fork (.fork (leaf 133606032564387) (leaf 133606435250403)) (.fork (leaf 133606435217571) (leaf 8634112179769926238370))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1876069) (.fork (leaf 57731139264581) (leaf 107598678076773038304280644))) (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598382910851810972958756) (leaf 107598678076771388835266596)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 125909316706469) (leaf 134705812644005))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))))) (.fork (.fork (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 128108608643271))) (.fork (.fork (leaf 131407277777095) (leaf 128108608413863)) (.fork (leaf 131407143526599) (leaf 135805726941383)))) (.fork (.fork (leaf 131407143297191) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (.fork (leaf 62129454243941) (leaf 66527500755045)) (.fork (leaf 66528037642343) (leaf 66528037642341))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129454227529) (.fork (leaf 66528037642313) (leaf 132506789404901))) (.fork (leaf 136904835916005) (.fork (leaf 128108608659625) (leaf 132506789404841)))) (.fork (.fork (leaf 136904835915945) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136905372803241))))) (.fork (.fork (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 9150666052579048063176))) (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 138004616011979) (leaf 130307900137643)))) (.fork (.fork (leaf 131407411962059) (.fork (leaf 131407411765419) (leaf 129207851638955))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 68727060930667) (leaf 62129722712109))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68726792478821) (.fork (leaf 68726792478765) (leaf 68727060930661))) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 68726792233005))) (.fork (.fork (leaf 132507057873125) (leaf 139104127639781)) (.fork (leaf 139104396091621) (leaf 132507057823949))))) (.fork (.fork (.fork (leaf 139104127590605) (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476))) (.fork (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (leaf 69826572574827)))) (.fork (.fork (leaf 62129856929839) (.fork (leaf 69826572574823) (leaf 62129856897071))) (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 69826438291503) (leaf 140203907735783))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203907735727) (.fork (leaf 140203773452463) (leaf 9372026984762366017742))) (.fork (leaf 8855513644349823500462) (.fork (leaf 9372026984762365821102) (leaf 9372026984762097385646)))) (.fork (.fork (leaf 9372022478413690945710) (.fork (leaf 1974385) (leaf 62129856913489))) (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (leaf 111225898279994892218925104))))) (.fork (.fork (.fork (leaf 141303419363565) (.fork (leaf 141303419363561) (leaf 141303419363537))) (.fork (leaf 141303419363505) (.fork (leaf 141303419347121) (leaf 141303419314385)))) (.fork (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395))) (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679251) (leaf 7852679219))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332435)))) (.fork (.fork (leaf 8255332403) (.fork (leaf 7718330451) (leaf 7718330419))) (.fork (.fork (leaf 7718199347) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563))))) (.fork (.fork (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (.fork (leaf 16577880291) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731)))) (.fork (.fork (leaf 16846315699) (.fork (leaf 16309313747) (leaf 16309313715))) (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (leaf 68727597867123))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 68727329415221)))) (.fork (.fork (leaf 64329148571733) (.fork (leaf 64329148571701) (leaf 64329148440629))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320677)) (.fork (leaf 136905641320661) (leaf 136905641320629))))) (.fork (.fork (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 69827109511283)))) (.fork (.fork (leaf 66528440377447) (.fork (leaf 66528440377431) (leaf 69826975260775))) (.fork (.fork (leaf 69826975260759) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136905775538359) (.fork (leaf 140204310421735) (leaf 140204310421719))) (.fork (leaf 140204310421687) (.fork (leaf 135805995376823) (leaf 135805995245751)))) (.fork (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 141303956300009))))) (.fork (.fork (.fork (leaf 141303956185305) (.fork (leaf 9187586568371679461560) (leaf 2056315))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 69827243696235)))) (.fork (.fork (leaf 69827243696219) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 2072701) (leaf 70926889607261))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727732019293) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))) (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768237) (leaf 141304224768189))) (.fork (.fork (leaf 141304224653501) (leaf 9335178535360133824700)) (.fork (leaf 2089087) (leaf 115457138711704186634747998))))) (.fork (.fork (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985967) (leaf 141304358985919)))) (.fork (.fork (leaf 141304358953199) (.fork (leaf 141304358953151) (leaf 141304358887615))) (.fork (.fork (leaf 9408965512754617893054) (leaf 2105473)) (.fork (leaf 70927023841393) (leaf 70927023841377))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023841345) (.fork (leaf 70927023808625) (leaf 70927023808609))) (.fork (leaf 70927023743073) (.fork (leaf 70927023743041) (leaf 70927023611969)))) (.fork (.fork (leaf 70926889590897) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (leaf 70926621089889))))) (.fork (.fork (.fork (leaf 70926621089857) (.fork (leaf 70926084087873) (leaf 141304359002361))) (.fork (.fork (leaf 141304359002353) (leaf 141304359002305)) (.fork (leaf 141304358969585) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358904001) (.fork (leaf 141304224751809) (leaf 141304224686273))) (.fork (.fork (leaf 141303956250817) (leaf 9482770506747171700960)) (.fork (leaf 9482770506747171700928) (leaf 9482770506747171569856))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9482770506746634698944) (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400))) (.fork (leaf 3195139) (.fork (leaf 3227907) (leaf 3252619)))) (.fork (.fork (leaf 3260675) (.fork (leaf 3285391) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023))))) (.fork (.fork (.fork (leaf 3514795) (.fork (leaf 3547567) (leaf 3457297))) (.fork (.fork (leaf 3277077) (leaf 3359007)) (.fork (leaf 3522847) (leaf 3391789)))) (.fork (.fork (leaf 3457325) (.fork (leaf 3457327) (leaf 3391797))) (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (leaf 3375425))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408193) (.fork (leaf 3440961) (leaf 3473729))) (.fork (leaf 3506497) (.fork (leaf 3522881) (leaf 3547567)))) (.fork (.fork (leaf 3227973) (.fork (leaf 3342661) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3342663)) (.fork (leaf 3195211) (leaf 3244363))))) (.fork (.fork (.fork (leaf 3342667) (.fork (leaf 3391829) (leaf 3424597))) (.fork (.fork (leaf 3490133) (leaf 3359063)) (.fork (leaf 3408225) (leaf 3440993)))) (.fork (.fork (leaf 3473761) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (leaf 3457387))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375473) (.fork (leaf 3408241) (leaf 3441009))) (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3539313)))) (.fork (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249))) (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3506553))))) (.fork (.fork (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869))) (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (leaf 3506557)))) (.fork (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707))) (.fork (.fork (leaf 3408255) (leaf 3473791)) (.fork (leaf 67) (leaf 195))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 10201653272) (.fork (leaf 10603446279) (leaf 10604306462))) (.fork (leaf 11678048302) (.fork (leaf 12080701492) (leaf 12482723847)))) (.fork (.fork (leaf 12483354682) (.fork (leaf 12886007872) (leaf 14228185172))) (.fork (.fork (leaf 15033491552) (leaf 15301927012)) (.fork (leaf 16644104312) (leaf 16912539772))))) (.fork (.fork (.fork (leaf 17046757502) (.fork (leaf 10201686040) (leaf 10603446283))) (.fork (.fork (leaf 10604339230) (leaf 11678081070)) (.fork (leaf 12080734260) (leaf 12482723851)))) (.fork (.fork (leaf 12483387450) (.fork (leaf 12886040640) (leaf 14228217940))) (.fork (.fork (leaf 15033524320) (leaf 15301959780)) (.fork (leaf 16644137080) (leaf 16912572540))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 17046790270) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (leaf 102264245534736) (.fork (leaf 105562780467216) (leaf 125353990062096)))) (.fork (.fork (leaf 138548129792016) (.fork (leaf 86871619387416) (leaf 98966247473176))) (.fork (.fork (leaf 102264782405656) (leaf 116558433779736)) (.fork (leaf 102265185058846) (leaf 105563719991326))))) (.fork (.fork (.fork (leaf 10603847710) (.fork (leaf 116558836432926) (leaf 123155906297886))) (.fork (.fork (leaf 125354929586206) (leaf 138549069316126)) (.fork (leaf 139648580960286) (leaf 98967723868206)))) (.fork (.fork (leaf 102266258800686) (.fork (leaf 105564793733166) (leaf 138550143057966))) (.fork (.fork (leaf 102266661453876) (leaf 105565196386356)) (.fork (leaf 116560312827956) (leaf 123157382692916))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125356405981236) (.fork (leaf 138550545711156) (leaf 139650057355316))) (.fork (leaf 105565599039546) (.fork (leaf 12482895930) (leaf 13893058618)))) (.fork (.fork (leaf 116560715481146) (.fork (leaf 123157785346106) (leaf 125356808634426))) (.fork (.fork (leaf 136351925076026) (leaf 138550948364346)) (.fork (leaf 139650460008506) (leaf 123158187999296))))) (.fork (.fork (.fork (leaf 125357211287616) (.fork (leaf 136352327729216) (leaf 138551351017536))) (.fork (.fork (leaf 139650862661696) (leaf 123159530176596)) (.fork (leaf 125358553464916) (leaf 136353669906516)))) (.fork (.fork (leaf 138552693194836) (.fork (leaf 125359358771296) (leaf 136354475212896))) (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 138553766936676) (leaf 138555109113976))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨(m.upC 0 0 [2, 8] (by decide)),⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨(m.sepC 1 (by decide)),⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.sepC 6 (by decide)),⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [11, 13, 1] (by decide)),⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)),⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.sepC 10 (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [10, 3, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.sepC 13 (by decide)),(m.upC 13 1 [12, 15, 29] (by decide))⟩⟩,⟨(m.upC 13 1 [12, 9, 29] (by decide)),⟨(m.upC 13 1 [12, 5, 29] (by decide)),(m.upC 13 1 [9, 5, 29] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 1 [9, 29, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)),⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩,⟨(m.upC 15 1 [14, 13, 11] (by decide)),⟨(m.upC 15 1 [14, 13, 31] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)),⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [13, 7, 31] (by decide)),(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 23] (by decide)),⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 17, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 23, 3] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 27, 3] (by decide)),(m.upC 19 1 [27, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)),⟨(m.upC 20 0 [21, 16, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 5, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨(m.upC 22 0 [20, 30, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 30, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [18, 30, 54] (by decide)),⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [21, 31, 55] (by decide)),⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [19, 31, 7] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)),⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩,⟨⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩⟩,⟨(m.upC 25 1 [27, 29, 9] (by decide)),⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.upC 26 1 [24, 18, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 26 1 [30, 18, 10] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 31, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)),⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 31, 19] (by decide)),(m.upC 27 1 [26, 31, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 31, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 59] (by decide)),⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 31, 19] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 31, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [31, 19, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 27 1 [31, 19, 59] (by decide)),⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨(m.upC 29 0 [31, 25, 21] (by decide)),⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),⟨(m.upC 29 1 [31, 25, 13] (by decide)),(m.upC 29 1 [31, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [31, 13, 61] (by decide)),(m.upC 29 1 [25, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [25, 13, 61] (by decide)),(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 22] (by decide)),(m.upC 30 1 [31, 26, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)),⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩,⟨(m.sepC 31 (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩,⟨(m.upC 31 1 [30, 29, 63] (by decide)),⟨(m.upC 31 1 [29, 23, 63] (by decide)),(m.upC 31 1 [23, 15, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 34 0 [42, 2] (by decide)),⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨(m.upC 34 1 [35, 42] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [42, 50] (by decide)),⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 41 1 [43, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩,⟨⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 41] (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩,⟨(m.upC 46 0 [47, 44, 14] (by decide)),⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 14] (by decide)),⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨(m.sepC 48 (by decide)),⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.sepC 49 (by decide)),⟨(m.upC 49 0 [48, 51, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [51, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩,⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 22] (by decide)),⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 51, 39] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 53, 63] (by decide)),⟨(m.upC 55 1 [54, 51, 63] (by decide)),(m.upC 55 1 [54, 63, 39] (by decide))⟩⟩,⟨(m.upC 55 1 [54, 63, 23] (by decide)),⟨(m.upC 55 1 [53, 63, 23] (by decide)),(m.upC 55 1 [51, 63, 39] (by decide))⟩⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩⟩,⟨⟨(m.sepC 59 (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 63, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [63, 51, 43] (by decide)),⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.upC 61 0 [60, 63, 45] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 61 0 [60, 53, 45] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),⟨(m.upC 61 1 [60, 63, 53] (by decide)),(m.upC 61 1 [60, 63, 29] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.upC 62 1 [63, 60, 54] (by decide)),(m.upC 62 1 [63, 60, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 62 1 [63, 58, 54] (by decide)),⟨(m.upC 62 1 [63, 58, 30] (by decide)),(m.upC 62 1 [63, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [59, 55, 31] (by decide)),⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [62, 59, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [62, 55, 31] (by decide)),⟨(m.upC 63 1 [61, 59, 31] (by decide)),(m.upC 63 1 [61, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [59, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩⟩,⟨(m.bitC 0 1 (by decide)),⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 3 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 7 3 (by decide))⟩⟩,⟨⟨(m.bitC 9 3 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 21 3 (by decide)),⟨(m.bitC 22 3 (by decide)),(m.bitC 25 1 (by decide))⟩⟩,⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),(m.bitC 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 31 1 (by decide)),⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩,⟨(m.bitC 31 4 (by decide)),⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩,⟨⟨(m.bitC 33 2 (by decide)),⟨(m.bitC 33 5 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩,⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 42 0 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 47 3 (by decide)),⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),(m.bitC 52 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 55 0 (by decide)),⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩,⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 1 (by decide)),⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 2 1 11 0 (by decide)),⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩,⟨(m.pairC 2 1 22 0 (by decide)),⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 28 0 (by decide)),⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 62 0 (by decide)),⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 28 0 (by decide)),⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 4 1 62 0 (by decide)),⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩⟩,⟨(m.pairC 7 0 28 0 (by decide)),⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 61 0 (by decide)),⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 38 0 (by decide)),⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 28 0 (by decide)),⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 31 0 (by decide))⟩,⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 25 0 49 0 (by decide)),⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩⟩,⟨(m.pairC 28 0 31 0 (by decide)),⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 28 0 41 0 (by decide)),⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩,⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 31 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 49 0 (by decide)),⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 41 0 61 0 (by decide)),⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,151736094461965,81369497767950,327691245096975,362875617185808,433244361363473,362876690927634,362878838411283,433247582588948,433251877556245,50583172648982,59379265671191,332092513292312,464033908625434,340889143185435,464034445496348,376077273894941,19596021790,23354118175,27649085472,57720213538,62015180835,53959954468,62015639589,57718050854,62013018151,230917039886377,230921334984746,477242008440875,442056560644141,477244156055598,512428528144431,512430675628080,477242006474801,512426378563634,398961164933269543421546548,58794086453,63089053750,55033827383,63089512504,63086891065,34536232497912903700539,169343313154108,521224621297725,459650894303294,521223547293759,450852653797440,521223545458753,32174977212080062009410,477245766996035,490440443531332,543217001664581,477245765029958,472846644777031,490439904563272,543216462696521,490441517404234,34536448719079703908427,512434434576460,525629111111757,512434432610382,525628574109775,543222907768912,525628572143697,525630184984658,552018464051283,521231599505492,525629647851605,525629646016598,516831405510743,31947657304,33021399129,31410196570,31409672283,31408623708,33021464669,31947067486,31945494624,33020809313,33020285026,33019236451,26576785509,22281818214,66311589991,67385331816,65773604970,65772556395,67385397356,66311000173,66309427310,67384741999,67384217712,67383169137,60941766770,60940718195,56645750900,302267762492004626020765813,274910391472246,266113224183927,266113223659640,266113222611065,274909317206138,274909316681851,274909315633276,257312835670141,257312834621566,257308539654271,556419732115584,547622564827265,547622564302978,547622563254403,556418657849476,556418657325189,556418656276614,538822176313479,538822175264904,538817880297609,279308438048906,266113761120395,266113760596108,279307900653709,279307900129422,560817778692239,547623101763728,547623101239441,547623100190866,560817241297043,560817239724181,543220758712470,543216463745175,279309511921816,274910928015513,274910927491226,279308974526619,279308974002332,560818852565149,556420268658846,560818315169951,560818314645664,218839483159155665702949027,4107749085576597669,295012731564574974149791911,2505885644570463920013420826793,27451673835331179581612,25962752021863695240977312612389042,23909610725211147210933,36780085431,38390698169,40538181819,44833149117,37853958335,38390829249,41612054723,45907022021,116561923903686,116561923379399,402469848453320,398071264547017,398071264022730,402469311058123,402469310533836,391704363136410020340699341,391706724319651455163306190,31289353326164871090383,33650536567599693697232,33650680682787769553105,33650680691583862575314,394124871286943072905269459,33945864629959086248148,200133935993045,186939257491670,472847183614167,481643276636376,468448598135001,472846644646106,481642737668315,226526510551260,235322603573469,222127925072094,508035851194591,516831944216800,503637265715425,516831405248739,25962752060549764190503219527389413,25962752079892577304348280902127847,26714110299565811962091,37635807919851809476845,257527913381994995692802287,2079954478262363281442927644912,276870726549865660946780402,111947714803,110876397813,20203726429766389912307142815322363,295012141304800008190693628,114094936317,29856974723800339790458176694391038,3783414369405650210799482769663,461828554846805744978694401,2476177510334555939557612818690,494455678061052546466844932,22068380863841420033864592079065349,295012731600610359648588039,2139382855178826834701491671304,113021456649,102822875402,116243075341,301056917940763964056211727,2416744296976998214624686018833,291385511383846930658562325,461828554846805749273661719,295010370147117758516138265,85080409585223917500413821525277937946,2545511824531299817782947123484,278084965896596592349352222,102286266656,113023684897,297423793991242605182685475,28042366043830084112677,229723062631056051436032294,301057360662582140735721770,102284431659,478750269027835068952154414,484784271504135513069195568,102285480242,3819501137640591668,228514431490879855886405942,696981373615926277934134157719443315626297,304677200848459262921937211,37339615071770257264957,295004909280271238586569023,228514431490747912880263489,308304126367774272855937346,2525627403204806843238224007491,113022505284,27747218134252147839302,2466236504464184582819367489864,1938474340153056681989179226570437772317003,67797605706495997883648211980384342351,301055294375075096216506706,233350725533615477018628437,27009186215327559356758,302266581756288517379789143,3723877189608053071708579172697,102823268698,111948763483,94768894300,301056475002715806500065630,102286004576,3773395998924588214412358717793,111950074210,4129922732009881355041239863651,102284038500,3525797111177821447951515521381,114095001958,3723878399419406515654096589159,308304126367774272855413096,2079960525695456527984223687017,297430878405763610013012332,2466237713242430244858865783150,3773381483992360453135567819119,2436495720376259463441191571824,2466273982050450724810612576625,308303240906033336071000434,37634654943360616010100,295011697718145550341771637,302266581756288516842918262,3733781915305984538622387294583,101212262777,29856974740725743986936139547644282,2060145021258005580073207796091,2981114373781908800883807228285,4120019211105230444888229417342,301058836456188620449812864,3773395991840173693417729036673,70456386216624323759461067773664432517,372358007887384040822149511,115170382216,2436495720376259463445487063433,461828554846790351815905675,3367340786149004507199608328588,1938453072505124126963317885601132298506638,30506011840789780536677421177147792,479948568225676996370370962,301058541254246842370396565,297423793991242607867564439,70457359891139638563532955323616924058,3773381483992360453135567294875,1938453072505124126963317885607733932200349,30830530399284500837764636974944671,308312981777792938081489312,3783299521304960605267365433763,114097164709,2047375332365407694500056957029573159162278,253228318989209752806616308309103350188,696981374102783355927101626065835537732013,2545513032866859723422497837487,1911609144309409902262846525872,195868859424670205243167153,227305210955793596409876914,276871759909884336914338228,1911609144309427916661356007861,1911606725867618993227567108534,233350430349688099058618807,3763492480676610742045980365240,2466271564641623431916009689529,28558900509164714133691705498046907,2416716485631858351272060948925,2436495720376259463445486866878,115169989055,3773381488715303467134850044353,5709671416650001142840271284790201343992959428,2416744296976998106867177787845,30506011840789780536692826153062854,3367345621852282965716307153351,2060125676673734074760981287369,2466271570988042082564615311819,31289353326164871647692,32027223089113253712333,2292419178002394448254877134422637060821459,213351479155282403686396023352931914197,25962752096817538850997489246409175,111947452888,36749337333016075899355,27747218134218052375005,305885979580639835958940126,114094019039,110873252320,241814238730091270764696033,461828554846790343225610722,1822468994867658184605565194723,29856974723799011120428926998319589,372366714822651027402133990,2466199027616526871086307971560,30506011840787714231125196656087529,295005647150034184015811050,5397335743342004957008384139956039195459457515,388084079850297972158829036,305893801864919384413311470,34831632655246777520624,1328621887211119427156409812913184659280372,3050424501049698372594478256630,3773395996563080669823899800055,696981373615926283982748220930853237166584,111949287929,2466271563903663596975080739322,285340734711801393967174140,277818063068333778743005307407279198719]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2214814341826541847397696023268088685531158084605052341076596571244218553695232015429997627868928161585152826334298965344384938936078277819647017763087967420423624575226200259244021697247894781167250547873441019485568785623757228285437864985775045245918126662744801637579219307545931046558547012262186135904398036511475029037834012649514067364637216029569389605589188292538423159732062476721873163389072431461973749032994455458051082745894770863315221703006967900816821590299588402834596873430652535819126207615721544803009609587171929031463135469483318765763401040333067566769841720691514074290723896398697559665434763543545023361469276662844339755628428971507886522981047158662853675016207341341958067084242334841861736738084880444314497327035548079096244694935355220993480150831733397786653060486830272620777033132005619347453052871022172532650701890651978531198588618130748906808030391973065381572424494758134369050822054865848168683704439515357241268004844486760821609930907796344749470409253153095673693189147034969986677427091072533529819297544542523723780224241763648652527353858452382656005021503985623590094027939018387170049615694694280938691183164196909374322908676899676543214058013798126540820328940590564422906533166477511881362090914959314715413326577904712719181109112225381244156903876427297931870577612412123067718667000240405292998181373489672911142902168867818383296410155782169793566234824013083648243094492287298669925942511983289940867676346842653488707486444479254149849406025368282733130231584638008784545247291959731281550219708213843264487669646538553056366413398162495365231607185507261087556817318723527170516057133299841931519042152988403279475873224695194318799653592680060522400780336669045061059006899540750100806523036363867265807696571153202871466480310683292786388051815589126588144288263804143453865945433146368577141992335357063762073447230751283716462765910820015087770691539196017489233629336629586611759572989744962901576815635098983631000999895700731080478322787650926522861118560855303387266356782990331495085190843582803131374118690625275351737101078900355885789166559773937811650197270055389069179264956274192932571091375875386750115986375654469875562101178169640906350780802424570865504610958951253218871492609196947324914787162208281178017490595926864382359381413612340889353102236721752205332160967005029721392895368144311911063380610623582259766723803654433797667890340990619387276169174257679546169818765360560500307020191176896927215929912839714733712136964780253962121533766120390441467173266117863778955319641457243183974247737800859447370867549594661030928654587915680046764892708001043737280643669263264959082973399089397869278425675770131874006822396370628041706680643627450096071605614775949050059783387585413228643666795495665509375259000510531062968228284773240475118249600190588219845080068530668396402156377889485120196317569564143728183638086133698527981278533715570109482615352012297246884480489674465254941233865764372174422637763974350401986429432122908704440717547908991483328540307128472308045207161562653453842932029299063346748544696641165269818356573930912259316242366187163343549918822603802789907934707063518837543627579503902804194214773126301274763176506889591378529726865462842513279555893079629141039410478648934753651098460472057867602477603724186952240817647363906545001118839524435187564663904614377069185250032593741751985371858655032938699942760647982951703684513850329641438257000980629315915478265275195006330674292286739171411719272748506396172191805937939065875449489887685447177697080306846918614949465404822759226383134736782951071247852901476076144792810669825179331603158782815514594696716297692304536969400700623314681237211642631437057425537824156691871582837744844508936975631184208279522357573741148512433402119414125142887027565354595398742041205427621452205221721818479857314947675865054907716431883354202981880551186152434329960386257743313250483331181518010697774894925188169401442921319427155311087234770071921874018903893549275210082550026508558989724070495859970123761672949251546176015895349296131640634885999371341486309768903580166646633618364984036827004759836637862922527626762252130259884598497948619961720331876101393286736815774981785648181872763338554218307853148008981051292202933656187596757148783797726085122)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [680645824944624516937202231289189549871621,301057360662648111433388550,2436545287220325404174139560455,20203191563499564801882591787684362,30830530401702795198825277953577483,3723878399124258614864468775438,696973397761173752458366480077895551160849,454574999821002989960434195,37192743583977506771480,3783299521304906568672933286427,85080896283817780883480220993607143964,696981374102783361978372380764608531010078,116241961503,250569863037254002317940862994978312750,114096771631,696981374021574484519590694426090201551415,2436495720376259463439580762680,28337117550869238256191,307094608108371947339879018,29856974733472189105270564448539243,6253318210650485980280571535831164081089685816725521371763,85080409535713575534448343484636205686,36601258895891119215225,20284846164662158320711406885868161,23909718829193849737908,305885979580635431469421239,20284846158615905638880020959695548,33059484033738884518627,288967363785980987213877993,257528946796050265823351545,93912854885404910494151420922195864987379573789438,422945295861601864628366489478730070217237172312781446609290531623,285338963392004954627019588,418008781699194761477717740193168822132230128706345098146323829618,760353544499948421156325782381246832873734054595236734,16772098722737419833344466591986353492928369535,4540129834176254852,23909772878986988360581,32321614270791040504711,18580598798834651636898844389872524,422944492171855464570645895679668125646448701350396965056975115164,304676756469138290944414637,51629138010985723563827187864860433472460818972969274686477257,51629088956159350219989114840515059226634972044865979962692573,3464771154707357105463713381350851820361132476299906976511800156525564,256314707179050564649096189,3464771154707357105463348005941519094631581555091727815634316091102206,28383418785919829385766957016057783476688444893467577606222182086675862527]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1280220066469871481716532542007218096617344359157607147500390065828078112749831457041472189279270851282707634635840829286036830652636611434688848946568717003550400637180571716696712195120602161270747641205714162841352023487505340914959689689460785414790044268938172275539803490208002665246106047700578778752621404541502383195089415511167180437906869880089412388067913473388972920485321351171447745172966711360960043660187426679746364496549767256440692263787930374590760016641821664036145934560886101472114058300214964775656695892832972006820101507463523524623849365958348450753542893029554289045404894657351096220225877364460195733231470337736232265736768249431751526527464074661424155062942708610527644986998269618853157167267393022898895581463899430157096946632258688796153328703908622616839950487185676260118508010430080141936082822929481151904237791736456209183877219520315298374461510638177866366912129713323112571808314200273473364977420677717809729694598160200965102665326520514641037835335867832316481177823534742409261641185319842961369230150837303205570585723695961647175490629536901251575971723399473957627928321047649210013273280018242406399871170732213424786870895872439929729384771088760413889897735162233288317899887451144926148217018489204982718099430108452563337863663704212493368314582181853246393880132891024485186729323527835508921900450326211842961546933177246553598105433767211379070428067594188669370688672342533647944641058847207136875131780485239781269025518090411387249293980146201034911374164684017729513315664309966886591417680391450384139475507737889951431717051735456456588021874765272132372197512439504168811919758773805109483150402723006057096517899081800747062003145217753598317544091722955246072630470536426022273740453250562603951824530920446897501315129019086368988810810969659653052639940523381587723368130528108022691564615059012826141136875911634344429596506385113739698297971780909740087422518005204949523494947511583565748585508870730899353844101074185772684779625862874316751614107293822515893849054479050641711485191872437914553859886563273456839115360315551057131560607597571089143483731185542426448132818908726850435238963933176749030261744031088989464900952776719007577878047666152348766629994272739514611379899930045686085190671896772850185069395629520938266360329184674807986046352057432205783808897589233627413491059068149999440633518447634535745027935525049807091015796070195569497575113076920923653254651396391197645002141430584045689596211970683509114882728649628503087189285696310470323110274742054115694378873601109248802947233432528352570110247813550923286666665281079671993088014808338169916807419122342320738186876954089600254544088152454260140227590979312501754666027058174981912853280818786752681639009590818713205148863471365910513247176804876829625626518241801123808095214455102998918420614094609820109223647355367464119568246596799172384368977729248342090871910083448346676242378181990452524550759701364776214107920442985244)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2436525943521749829172438078508,25962752079892577412450068075025501,2436488466673677744489534002271,37191554706249824998502,34240472037204135482472,3773395996563116707419159270505,3763492480676610709047746139242,32026394321216353145964,37486702611429177889902,769328260500775290709740963323856499991079792871380101,459410703171527897864082567,33060384698677232178313,276872497779647279658538124,2466254643221887598878313485453,2515764992124405370963802002575,2515784337298990773606111057040,2515784337298990676845866587281,2515784337298918619251828659346,2515783127635229241674271888531,2377133843235266650885569975444,308312538371308845818254485,278084522940507657128973462,2377115705658155273134339331223,2218658173032152669816417490072,2466258271770738349567987487898,2515764992124405432543969350811,2377115705658155242336739464348,2278072040624558996555669771421,2387030107042360282587636503712,2466254643222374060205836932258,3763492480381408751883483223204,27451890065298370401446,34535655962384952005799,31583672463447323907240,27894305572710895981737,36750039967126250624170,31436639013189729227947,285340291935918021595534510,305885389230775280165754031,257528946796054668970464432,308303240906033340366492849,279289906697023172663088306,3723878398533908715125376586931,3763492480381408787059264885940,3723878398533908730530352501941,696981374102595161235098419262847787504822,493256788495342665231176887,493257378863210619048629432,4090296556919147956344774661306,4209143638755366494641562391740,113023030461,106579530942,282920816586834132208522431,282920816586834130061038784,282920816586834126302942401,282920816586834134356006082,282920816586834128450426051,282920816586834128987296964,2317687329479345266027755345096,30255578934535570724042,34682797512225863111883,27451890034504525223118,27451601773342047933649,27451890003718199645396,2416677798529620899475105158358,18661797764309604744737698552288471,2099771190740063979258993513755,308303093296032159240262943,6253324199153043715372595002687911191823701341028619195727,37487134910811498943827,34240472021809630516565,26043881732822558899625518589285720,20447046011897116604632826269275482,308312981777792936201655643,252573927969500865359264574892102456689,256319725251937743998358899,37192960029468036306301,167502525477800362327216208234809529745,232141208373124451030963603,155537688445777277236388497035341141397,460619628919076135833965974,20852614922617408839291871359669667,302267467019816075650635175,155536227795336892351680873532749190569,2416739461273719753907621893548,27156778182317086840238,20852813059522141571217234651485615,769331549504114292318185675692070289444570191338739124,2436525944407211570107343934901,2060145019929785945975989376439,2416739461273719729718365951416,2436488466673677744489534297529,34978377824552296486330,20203548090230879117517950564865469,411048357058066173695497663,270827721143586542874301890,20528264772324473730645643441903045,11107099725437737976168049202494527328829117897,422942885209306256587949395718771159851556467021527559746417923581,11463938879179923340099044263020695193381901823]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 18632755614424931461519543287734196743070418875547250745058981181214533954476864697968149096718318207053042000723369492187944939999429891516110383877818117933814216598736419424972687820003667637716949217463325193737074479003909033846488377561568092081943107608254420130278526321421403892631751089787037686078156043769441773587629080237331996180495022920154692442623830939040443510377840222273722165747288773936509716832080099143524321610350415183530718800921178185894393300140862209753109173425065558274607950042315938065123661426905615128559322262230803923124966793522827218457637954638071791530168950802297469993786601039441261197683390795060489715442206052799023783661490720135453685416856751428039613180238889632548939974053585204747107799384155771482367240879598353876590571746456642765812669625654822923213222550999682669792694546642961440245340823191309272339388610840773609763214974385038905962448471801838985375130971891971637272691959883922821721128750519162210821123166447025025836765908524487988821481878932195500072276714388553693724961432996008511014450329688502804701858833245293901141016474622607340829766769783911570252202520984888280780541139882520096556210126312894428233809748334835589578721258345892994098016255660125957731552462205671494433822048552681616933296692985743527425803553190716970110738793587735956309629428970572488041516209179542313813756155871021703430755324627666786400346414705125566005458697369418108817955928815352260357891185491119324057714692667307285793822153393720959265723997866658765071687492440242456560036712972190347291702116800489858462678231087265459124192247235979017128938377316232194116255297827992242091144760872112371677511411408617364017691242486463353023516984924401069697399773779459854460550503483338291978177047079613903274951123395746667674913244050316882106544348073341191634037974739673240075828338308741934046171228360912926370707841964935234882592451828408443859153182585525214951339067118858151115391714458350072670015094031572257857154914369372714113861738729341375487998821319830624682123648564755113410792685870247616389534999983579523483909669452301324888939841891048961218838150725633562562705780923592211449720828557927893729040149964682133822625763037165143721303831400827387592638006398779743044828159825404276360739002805260269700256300461350577347091092071452233920377311933916261560828293423824722518773084958785952515304442305220674702482480983644396440861988107849437753740984885040945083219045214256754876618960629228134314810442407935988354293952821093463037446292593258975935637274648251681752425518003674430954186215085923247710113338782697088729998961216452210142935049774461603891147973626190537913087683249918793972780897805308388827392463424432614223787151605216154120432429140989288973893028424027995517277870817069159978978280279505298154189674996951054416023132680158518925227389373008878342358352508433927155816450442091028294747188112602474170311345977825603479553881094024050873687975854386012638762023778863639220730260556078357183631972650863722477320963833213124701256083649091761625902959836586393875770752951514268551658430245253365906601259757957977654248830288610316804723397387130507632043584748752038840539630092342379066270972261065537598216305027708545331744263250907195784047477111952179566078632738415192131054016192750573358416072)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [277154422952952319775224271699651991094,299846662153940440689710656,95841588810,26043881727984345999176293940336208,26043881727981984815934859117729377,4040787420632753455921579234915,1125473186273193690495435806302118689965776031868655207,295010370147122172668810856,696981374021624002115848816784934402692715,2307797108824817486477393729133,2218658173031648205083621791345,3723878398533818651938318456434,158193547971970129710770387913176585845,696982703249649489134464017534816590239353,37045314008291889780347,28337495925805704812157,2297896001934901052658784933502,295012731672674566862411391,29856974723800044570495395249559168,32911838036754411624066,27452052210267646137997,1285060426603059688528044073344819240179345,298634195586411921426683539,224885882604043194320361108,34831632655242214119062,2436495720228595419067758450327,1339506269842891825582891323307040767284896,18661936413591938275638080912037537,295010370201167567220512419,27156489905753658496681,85080734133492979066594167933251491509,285340291485461300493063865,259947093583189105867265723,29856974740725743986936139279144636,1911604304621328452658183083712,2693894148418124077380078540483,2287990063768852693607158781637,301058541308287839143499463,229723062631075845329589960,301050571432054504695731913,11329998275099413221886201342199200397278385868,36602375944750834128590,1842272409013787194297947920081,2436487257009826217531498338003,85080734143402544010713867017989527256,461828407020607583086941913,3050424501049698372593137063644,301057360770741099560048349,3050424501049698372587767830244,1065681701128784267321395332142932783121537472054204143,3423140386208716533,85080571794990405781694210867874371322,17525824341162468728607610947966724,261155133526676654541412102,222466703393909317098968840,20203587747834646347409919605282569,93912096600168494096973870386361557663089077688077,2416716488878863553430177355535,34241282748907394602769,2227012519653604516969650643044061765900051,295009779797257610433042197,301058836456188616423282454,85080896432393560500852723380489983767,36749337333015270102808,25962752060549764298615998326019867,164839363372904209184767779658851456797,1842250647316016467262979249951,44214974365898902536844484252674918008472383723298,2416735833167915194939288622883,308303093242002159461766949,4120019202840080170391631828775,3050406367162404153156858976040,1355848464654430051047785915155533694572330,262368634679266714182948651,36306507388855183972141,301058097577522590191425326,2416724952687964710671736805167,37487819605291029796660,2466258269556624620181180454710,165508034338018910469621855349207013179,301057360662648111432374076,296215310875440560202356544,295005647204103770776639297,3723878398533872664338930374469,297422908529501671079778118,2416692306525116194132773705543,1328619227943772032709028435807449602922312,27585225986602111447124855753578315,1328614575402279006253741032043989604046668,33832128924828120125821589575046989,1260165177169609706096111527340017896493736958324053840,2268149173217337386396398688082,243021246520722781740603220,34481304688683962324103680413308759,1911609144309572031850236909400,3723878398533818590357076350814,33797822254624552359794,20284826335851861729320266833139571,310731128745110952420087668,37634654943364911503221,123633052124568556099725152166978983800,2515784337298918619251023353721,227305210955804592599897979,15416473566350498960768513977292670,37192960029470452225920,3050406367162404153155515979649,224887211706512557116888969,281713661888837758700296075,29518339688731844581260,37340443892473248225165,2545486433547042891816979208079,36750039923142027220883,1842250645987760821963344123796,295004614078322860752017301,297430878387744801109088150,459410555597586292834473879,459410555597559907776632728,259946208121428378947196827,513811036672437910421018524,279289021235282238562310045,454574999820965605759784862,411053227052551430178740129,156867484299491730020446563746992428962,1238086335987229865071686883235,10304553583165017636569135665092517,33832327020622881016240913838643110,10385831800987052239343518724790183,15091123008167146522075523541243816,1399406600569422210427754350870164624185257,10142205168611741242949953351456682,83086567492511346599498405828904490923,83086648750910034172654521025814075308,83085512698250258351621328679371315117,2080039781052617337283866620197561972004782,1023691663359497750948041213714282748483503,763345238440767760225959042253959650757019796424693680,15091925293661563170064883855923124,696982703573979861394791368157268372232123,1383067065512405388183758773152834301794237,1355827192300503030087043259396666790057918,37340497948865331533759,2515784337299044816801639503808,430393531643407235837728706,297424236695074984881854405,28337333719248204765130,1350389322679107626046644106750268573063122,296213834703536110908839892,144236329477869022768143103281522874327,253901135869125508853241818,2525695110135119790055116445659,308304569071606643158718428,3783299521305050719057461843934,1911606725719918924455430035424,2505823989943959364494886541282,3763492480381246611295070230499,3763488851832612105955277445092,28337441763843861026790,276871169560024181851690983,2505885649293406934004113479656,24502408684908899866776931010025450,165508034357877941549655576294008362987,3819448340680710125,23319422911065019684847,308312981777786339131889648,2416716485041508486718147172337,165507790523248666357857033138774808562,297422760703314519340652532,1822452069906255648387078723574,165508845664166816709001282403216201720,2297839181240535336186712070137,279289021235262444668557307,23204492943530348321450127889471484,305885241656822690489341949,301050276284162521898817534,2525699947904541684425098729471]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 218542777074487613462522185707540591883903187626419492188262448585417503362859287875104640568876669567195706290494652456132494099991688315736001288457742050358704121534826416064413379162586178941794439994730276687673911618141388113058811821719827074204914316830758039545123789820288036690303647987486812129750993865248979173277818423182062370996460662580933952715364346471266077864772533898479409530290520848496664918326535171026422093376003692384989919769193140296006035826942618564008655132837910894730038980782019747710880170972888954242382159091248928674455049512033889322419300712257225488918862234429450351138546860777844025565018712584783918701254406630018249820122300211952567443437080818883028705156721171179905757325804374588688243828488760463129636064800027958958667969959627449309087706029888214241286195653491608687849279799130927705331948340045825162277106284068555077247080798966737075802477479433451133934775131728148759512598399105292448259551230841779155523095835443171263658918157632787238211646494071675645560406503468146606613323973484504819044827045756278790438605626844259349392289587288140993431122042131773805675883505395548631024562698669890976931698329533373527460564810195021144111545898689910998728405810203439350956365524470262710877462141449263345745519382812568998363266978493179709625538319008681811446282901816038060950740298795597862920790456840671430563922577907809339605794882871545654434250706728163388440778731612444319806409268822512890862925875673628279652800146915719892839244414658925177370395025553552187540911717005720296991437585904006340093350911615738877503649120168604950955603578877715970351400368980171980525270231847867155530685300425932767152403546145389645434718462500505094536554931827966921968145382379230288050850344348062415569728244048927118905953167600847559419908639059416585704985562819508040506608318360341790908563274312536028423344477295036695907069870664315921136497041723870297399436559306605041900445579263930945509860189391702366680386294742577445858722636479180240963071487198633181431946843475915764860139592372205439619012059847544217153729520679730362864589129510575111427229563582914215496305065135467336157816443999017332505389690617159953787726429075068980200339250860034692377317774342476587872992461772744908770770217941532915669673276912821272117858557225896065054131420470394192100266202460824860859585614337575608794564671238185954187522849691831932226860361631337988957377258105671996552489656765876281154845508115830972031191220040553137228939704225799667521211506672760947325276357367553637606754875607421912063993245950544061437131778643383524017542907499491268275140103309240529579396324262496259837488526883833644992242509902504032671444738125169290075815955968938378859271835151774206591208213573008224065889499161721803517655407308771878092597280830568681813340206635840316260995053141715208910277800937723632400057970397808773700862150470655329769546465777217425676037518102105422971483365905037289428127017679957700642415088499530597325770999198259013097510623770595046448853436102287499013689514183995788872627118160876369886871720051457812970703771704869243857832310291047548949519619226295722834093906129510819583898524169849375612529940115042171124246412609830642771176870210998405940176445388077894894702688426171687878286205632093234305595462432991690376836454409979636177157857571365614913367701838459355495766350149332868032719311995720999489155238890949307254026877938737122222885094985665014824485748718420726474308252195716959494387998181826951090713904859584455514190119962347237472718726268541955376094228230911058927705858577966176984760369415191128282237732)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2079960525695456534581293455361,276871169560024183193868290,461828554846766162560096261,1747775317402283200554601264791981019764747,301050571432061099081242637,3723878398533872686337485445135,3783299521305122741461758973969,295010370147117773816502291,9220049947518342364630779733300458028390246252816864778260,2436499347153718307328715692057,1012748121562419363268428543039043153303579,3922018920302993473822690973725,4050764677304114359831013496862,3931922433532717853440697571359,1260186369255588659557207879828669408779549923661256738,18243686607529851354858780431838919354449336355,1012750780342929491594304355894836433393700,1012750781316604006905566364672278699120679,8296568741402431440926244781330535959532607529,430406665797251917004544042,308303093241988962637879341,8296536068313599910259693291662879780931573808,32765309057824266590261,233349840089919732853708854,3218868970904338815098802018359,297429254335577019732662328,2466273990020326920764349257785,8296568749378773010920468257842807182115149882,411052931922660649335396414,162184315222353895374032518914072778817,3549170796561995842,27156904261108635736132,31436566948994058131529,28558900509164714169720502517012556,1012736156238391615325003055817730686064728,33102734679071863861594887078877273,37635645818847963879518,27452052210247781718111,304682955638128525574445152,1034582026787847104762750624130248323438709,301058541092115064814180480,36749301304219057395854,20203617472902699031936261636823185,299841054757941240663939219,696981372966463282975253967034955984935060,67965401915706199578600570968619902525624654370965,11330134404665263943788420705508040313122134166,30992789678531565876379096182626455,123632808547465874569368680178908960921,745380460314489391264928669443891729772850000131070112,4107749086650341541,1842254275126492994671937919143,307094610071945784262989992,4107678717906163882,2436490884672980910339377469612,1862084288445315304944275396787,3763492480381156550302202992821,20122368936631224314107737525557430,257528356446190115055900855,297423793973223808626890936,297422760919513692418054330,224884112257237610619803836,168830130385582931286406741260045719743,301053965632928879660013762,147559967434233426578848588498827286725,35126762546024131369158,31731696813386354170055,37339507038180726315208,27747164064665387047113,37339687186570310457546,28485069849815329577163,36750166096499361028300,19148862829527799074737348799174861,305890112173789270858406095,20203617472906831408853541868869840,1257880076069948437562737531089,170826001046072047171356732283953158354,3723869934872273547237672098003,10142413177600879592782470374496468,10385851615280202633383372511418581,10142403264407387126731452154255575,257528356446190115056687320,84415795567515961472821514555293178073,11106805690896742052464673838951002910356216027,2466261898843615314620559726813,37339687182169042688223,165506167970098084325191779459247446241,10304702135972683325216325318252771,3763488853160777663870545041637,37487819466751490955499,29856974723800339790458168640313580,29856974740725743986920746115438829,165504545337712082090589205976615557359,2476177510334555939558418127090,308312391463996776758843635,1399410589551483781020071896458841609279733,32321992601750800537849,301051014171944261736044795,33060024428309432408317,232141209364057107346561278,36602375751213432477951,4090423497671982354560352721152,276871759891869938404858116,696982702600533162113296851814684260571398,1822452069758681695797402310919,3723878398533872721526152501519,1911609144309572031849968474386,49820572404814647039476703857959714747799028601349970222455060,10214906551384495966144734774016418629868656926,1246918225531523219501006039022570714241322,308310325320560923475482923,93912587298241932407313660523020433997872496449843,10142205174656370341023099225151797,2515784337299044720041395034422,295005647204103772118817106,295005056854223827994548564,2367221859996695764190116354390,10884026937243897532080031589239174628882159961,164843095772086630362388716330688977242,1911601890016730553324172908891,259947093583189105867463004,251482546468226288100481374,6228762358285271203919090813999557343238429924231112104288,1372167394649112762597458120581828032469355,222469359995307095705196909,6302376030178603639258287910697259232760627575518119401839,2297839181240535336194228263280,6253291268230991699609143387180171253039828653854793996666,2416686261896018120986900142459,2416680216823981986503558207872,2416686261896018120989047167382,6302331123711644674115845009196535306497792801811851549115,162184396292547005593388268486601284073,299841055262535713952668138,275661653282441019546442219,6302331123711956900883507278121347968668494842658089769455,11329998273770347425973915544249193392640530936,299841940814399215719193083,526604850231238458184182714701918827941285604178069232302375213567]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 3104402336543421496118658197928044761020103656920045118269949834170047873304645742182443808437645064709116433844059689920812692222222408360881222939680640024891635875519013282858635548114153538880501335417572966005947982625633570591290692571826639744448944903572940502064322345819497656497820665257002429825712838740633118749987471886935391817040202317384175492569917780823074299548932091689897365192220277523536664932881964226069485575974147288333780718603428922450415052838912195614082006621790801173001383077265049250965759393760144791958952222421592979120245782535767649012382483247921599547487797042980531867989839638116511176214905038076351065803314030323555684891306270413849609393399995878415693027008861492164933555779291981614260495681650631652190989173971084971272222892968651205143388548859586095019860033343220089956765085731721326692225454067973612968908196112923017281386477663613100410822192176034908223962680401243802770707125223218378083319860424581546195757687798850028986578528020290480516489467827130341979978132286117861916339827719887654534850304619712866158285628725014667257307590857530605663097259665661334663045614163108629140969110937308577719637298351215135278023924023216307191239587540281266853231643293791155660115138309478105280393147979503913279583984141162130961952151651070640758003901934938579887345899762415594052511168174092534779151949890414377703482677330639873566535154421692057949868988997449189236875710044422983966853117878376913225498885720457115453218421716645263106872565354573858064069683806629158771592437645909695653659441312975494002050659856511555599242774371027188454857897943841328506247120229584723655648076194277600184393528846832168365032724645673565918395741527828400343929094980479111421975757168778660836829840464943216183249261584233295415748370526318184070590506326616731678384020372376273215415425300349175727144211850795284000143400839921631769859537930450626155607745938022606151371550045540656981510374411939862443268433550185970951605256046587710948808593976469186008098012511410386204233994685369769478191800941540484798448963902370922566332163418203210916270502321337903834630061478966571175780941286946222568480161671898166427957818829283014173138708541726831606501388036270321669774265578995239892184447254373028771885269249745680513877751272450792480884766255050502389605997366022663629644270132314244319267291957763865003490244686226416643362039026985009673582806021400061026410873622792959149355657404277002935136179294951777722785963227528355127988053785911668742771884516912274068234704581677737757175816368130572531359206704705736901219541007815088084416397627584280532826283543012911946208797285011698476712493880322097875811870307192713306875164412120500693150940195959063764052760480644388997154112981876540324222158760185553118940765425893274107806722133686916338127050813397202370007759706762870063946414874319187352132739466214948645408667607186673356278636499514773996221960036631957522501445636898162324508147014505233695198231263734054067244851079415376062222123770457609084963297839161822916317132759869171677135535103734814323135738297474114755662353955461567205158507082102267875837861318195818330441727232236144057628666931309180390538896390799691639520752844567177668912948122039420485647725476745072969205198972596470440623305842629641976689900793936826689598260985764490015161013386836026506335730567559059393806181896315169384344659204193142756821921215514708021873227262587327285621828196585835280065263117264979443942285395504939845135319930988011720482)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [232141209364116480169122334,92815345869614393113711569645145311183545044900391,270826834672990930912221736,163514354633383330987262670050824362538,2109692848188682590625582422628,2139382855178826843498389609071,11374392853878398524981001363770418398880406191,224886768011721137924250341,696981373615975810048128034555024592476903,5709671412662073895343855719628955127978793704,257528946796050267701943031,301049538378344382580562682,1238062155109366094078000536326,90988647114574818807463923612821033299417291463441,299841940814337643068038023,257528356446190116398078856,93911471945161416244565087191483530164899952368536,298632424662947659642936217,92816059362789657928852535112019798887212265577374,67964554383927528612991329914374994784081460468639,2416739461273719729719708130208,2297839181092961383599183141811,29856974723800339592255804840254390,18824027328157957710540156440845239,2505813108873713047891819994066,6302367047423585173348647825647056645941720083099532303358,93912720993786208025299251781458295377415776934911]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1778808215946617145109605256558428462096436781769011700148046029919100864544299681320791112239326096336244053073257927562812411420010536017889748715237470772448873816407311404203903492551546839078403746533172259278055821404116930647227203151376234987404761128430256125238685895676467899802884041557798221894838262319404060038634785852046748773794551652274454100259562442440885184264282354803759080527720160619267947086787637629092601763346924959754408185482260851494340519682565300406386105772834613323749733653253368019139729406699627191241387218993648428950854837587436142701679828617945796000482050838263897534129516278904397620168692634558565036267652718527132548527835229686186165185192968490956278647984153150217836237808502899213779709597245353883723740085453326039990585002757790305350778798634081894209037175622821137733987383929339047963148301464205310267675173751983197290980684198662965344128875441425699869483754092128959260489141675041617979225832313547167743019859442413210268954689036913801824339893735873798055513509470500710211235303477695602093468882845003045141020834473794691755712438803990770561111851639546509271720781626243745191899670605766108136296392925650586711958150732279142517179063356696496960185353531108383259189505805753763006025064173660379016155135522635198127852936050852553265319646908613988078853029690371399075071628307236015858178878869190871868161933575418604868766918155299643614998301836632014690467624610557246968977714217590072278600254304704604193933551679162122006843560299000522123518179065445783396762791587132437072762677174380308327760869417345217714659445610633325606474226193575038919293756182749455145994946571849690222606228938146400807655796552162730108197592115893962968702901048161562866851442741022044372823536582931500578377831508631236002625198902845682703409614636802967727817803568999485153425690645935952422205730300524469777880564365649125867307043926598549528268711963166768871968862568160804986682835195682879826546743081917328795657020825687574978322118728880343983729175147650181294849636344920165907229050821166060242770995359563429488092187072278839342825961491110855949242360489747013440046601042165434076991616708224325502188059878477077397061358123638192338369022296213173867996020942071158686129952280924494444295266707605449771292691061760523729377874191925904518605373263800224068823982894489695026132072309249364071392905813185176203117532540386119986767916418417037703145900862768424482254817607161514554174494441257075082407147917942948766437657235597069496728396847271172704117255585815794421543790127109190473260315577186048229077702516321419739689375614322312791305360332466332658824946634358495598725775844125691263152655794705056785382390532240225925728890792116326764036059036473184874748694825858393000548017037807301485120166460553308472748379143094866772420703843342669729426810573705616128372918307280050002298872700986953788938301772924693633569373097375936253995860996234028222387025191916084)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3783299521305122776650426031107,2505823989353699598325020269583,11463802727680836943916636619837848137170852911,304676020473101509591964721,37634672962157171809331,2297893587181972508024955378745,280497946928776286155480128,297423793991242609478179905,1361292982525135343816983522477452548480068,304677644092596048650214470,29856974723799454148540266781776981,232137076788919857973075031,2466271569954772120498770582627,308304569089632041884654692,1822468994867730253194719403109,279289906697023172663286887,279290349526967332749220968,2287946543324916370087401495662,295009337021345648611597423,253901431413351854534925425,83086648750900355681845256570205641845,1383067065187886834525332046360882188196985,696981373615926283982157780998709385895041,84415795567515961472821507958223412354,2060145019929785963570591341699,2060165572996939028769177803910,31436729082983253712012,16227839287229204654881794856656017,1306812574569922252256852138792596624809116,51628377692632292891065623965706050799442442295528368712883362,6302385006355927877164916423791013537387298930289953643802,51628770140211416746143427226305510072014453298412972787801386,33502710378242754944299,25962682755250377431154673724071212,1911606725719900910056115051821,85080409535713575534448354480558087476,37192960029470448065849,304684728561435147316403514,27451890063096927395131,275661653156333624854224188,167502525477800362327216208232658148670,479971000187099347343777089,37192960029468032146754,2227012525333233807966159720683461835267396,34978377824552023924039,2495990595001978371716375027016,1263279692931679371525645197321452721184073,10973262587139491819096032550291913697477958986,163510703383652418382148109888631774540,36602159508052907957582,1125538956746035802450164574633931958349593800105303383,15091123008167146522075523541245273,478762075232299007497543003,18778240222567150884229062197039521588446829916,15091162627084697228513195717696861,15091162641593873603720533023464798,123625506028192159301242047457885560162,8337332511594416360750768212513686190515975900189461454180,117293802969997526601546309756686080473515557002598,1137523270172149209037890663028483507490554550023757170,1742413216454054364667745934950188952067447,297424236713100378507419000,10304583307029900516083011270188413,245252951054120384636087392799660187011,5675491713105267720520770285409159985382795540071681703497639465360772,137389450483297442862939257310083766615898878778761,6302292198807652940803909175758723269284096881827679477215,3050356800613450082207563685345,212686865038518680231668419382079167970,14318091182861026305386321031659626693967781347,20852753571901808783888054104038885,8296574192568307928551667445364760592991952360,6228807262923702725684451211574159686413619097485424008684,3783299521305050683868794789357,278084522940507660618636782,278084522940507656860540399,278084522940507664913604080,278084522940507661692378609,36749391376205698670066,36750202129710532730355,37191878787283050470900,33797732176031713467893,302267762221753456221330934,170826487982358859839975569012543004151,233349692479940542497463800,276876482852898336198139385,301058836402119036642303482,276871169560024179972152827,3644649025913052998198540934652,1350389321137674223656349733915780567604733,85080734054259980406329507454762229246,85080734004695224972493117330371517951]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 45240773372073647987612476965644919016405551737702725140596471367598212761843286481507490127980744872952670786631700261169428236618158549888485061133544064521036030744831414196662456111005929010414089247560983029020732608824994142334473762530738677129499345390423028512777788631908238765734886292576063459136891337432373203573686018742664408144354885856610674856292415477528934462106370319009350451875125780644224050950454201793400602302187162468711157902628428293532144545123858270711479574119058965153090667622474484352538898365286267371150209724195412695166025978602604777408692858180632201821364831745211378999735781141811289390271609669681671053037660852161276579253130689564849992326087067555915255495902273604530274869689408736156207112773500201509070053794190876960451905458772874846317614781874455023625297253557299603864073933138075492799273969792412078964130648193986363213918275399976823170822879607281436969893342210707950904084722967997077189123725828019042135883695384388085988069453389590339516503377292740579967619893248495806262189272556827088976029492533730921697526175921789868831763470102844342442093938418032643693407008689955058280519001810320362390190571506942581977968949740502369677743285193209296734632428261536752602784018203752140512382697919156532644649725755740667803779881513208421528543520998843023976689676844683518245219478284483619161189967964097799550465514421939242791741496771461988779147487117082768016074200867272374696717022451793214022240809134029642571288434872057964775540613991367819828465472330056575941558875196391000605682009151506897782606978588888602809829311313860276954750306941659128048301624630312519198398614768960544674808357084032358226162445124671294777242154073218090024409581189828265346631959782286196961254789610017740349952737590674932406267375850747961166201396677025835030705293032457629697825047098071808579194309703682238148531389260805485182279118413894184768903978027040698905789403499256719316404413278473786476845199956605065908372261802766929130399877532252222274719836335113520613054938619180966155880692315461933585971604379879238955213558768418967631934058342060187719467314908339281995487512054526103491996625977991708291475516934672801640933238128264917652614174681707982346228982992964640230605909260086011602665986353996537875726340554789514916740958478967986786145938569185699769030774395443353198505636220898845808782751054163305280859107827086238114892291892255234751187525673321748281561600538684442441859961699934570849770163412243017685617082731908068804879170345779458384725105502192908107152973526639449409709444659139991870147475166747993734651096383738188634716821726935588205854051616909234069996492931775548434718273009163849021011222130375147961741485453951851078757578892490506935433781191337673193753285119956827531039318705337445006535796603437441538771382337298538788907385018078978929772181427161637435223888824487381212220599051450246490863597458142674475079481904040912632041241720323208377015035527386597216928606907226936849229422897660563858833047374019965222414448214032918394951456437966067499259878903460728696422722774109469785946574804831615994884917254792635185794862098704555261803266873303947315250093546406423476506569041034325030519361745200667413994964739631142967563556636324882170333461990691039899781563852)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [137394892180912573541279855301993647252872681528832,1017740785106740278411958980595170218029496737414127105,301057655846588686485724680,301058541290275639657799178,152877447324841993793407611504829472269,14318091169567123229879875365145215125485821469,1742394607749465657666584266939680467459616,526613086720478565782481193134007184183682480899981873779173662269,1257883702847082989287178280587,36602375933722696130194,224886916252417603112083092,33945864616761186131607,36750364191115850882715,310730390442877065688555169,224886916378535984059195042,36454369578419421519524,2109677132448427753388577201829,34536232493510022733480,29856974723799011426673701659516598,305893211515041630182514360,27451673804524988505785,2367094903008582612568322842299,19797493859870474862281299786014397,20528215202739534847906555639963327,20203558051784798136689548140027587,696981374102783342633197795423546388782789,692809047009920376040133091480610349817793409586386699889134706376,1355848463680844658961299998069621283167948,2268139502106072516116826889934,167502200899823163720375942702526013135,11151712104870540692481951467333570424154693336,3179184781838547121542683598565,20528155833606477321839016595496678,165508845783011480840794212081480834792,301056475002671826032467689,301056917670486403828227830,37192095212952838643448,2416686262191166006373967011577,92816461048457704230114758345766506281751849803521,6228780305889593299984018891928984400895373449789414645510,297423793991242603572076295,2466209908391679290516879253256,142243623358562666810177155021781409545,19148892559436278196886993324809996,2505823989648811459313651228436,18823967907038138227804587121975061,3050424504739119251528302042903,2832481768008691151386056269593,528257788446475393460402586519970270518654055570415576687864094513,224884112257237610619805490,37635519740046482906931,2505891689494709878547434774325,1339495632530291669677091371290320760020792,163510459955120675453223502888382046010,9318590629252610373675950873860371301686726659916391325501,2270487580685941199787120872969363383951179,730408836783576954779015770328110909369640044333965133,37193104124863022014287,1383056429903547442393088152048206347018068,151550166658256470671679849866598981464,139581702939297785411059506744557266308902676144018,769331914254950287729101869568451849631867120146358167,18661797764309604798780893543866265,165505113284798694438383777390461263775,316485244128768424533337577992572683569987314389020998752402190035506213022111739539995807616620022059608221462994875,422944692671240231408138923878690185152358089517533332765312196607]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 10546835350659546669357387369443191585264908710298335140945228328244212755179676179722386611135736032118163658893367884903468307631821747602954161240982439282986750043550825204119577357395036574457428863487378709609222629158693277785839666941881440806150411617749496624367379898018596494141040548153641449517170048774612265843327813347647341618253683880631074742107403790734890421239567616048056394001307053781875901298761257355240371977453849938481045595807016610812668806034123351559674272726907004282678148997972994471243642261364415377619814527726326845856304629260040301971901143279389067458338173188765999155186841763384387820565094387444472776443561006259231698505624632261471898739846462270028832416331854870207603738169215276394439856734810478142279638687549208177012881545174360967208607014784018725643856235635453999436058939515200478474586249242696169934435684364167951576878754125279837319723517150040355381956623736807205404630805510098895439799408930940131362131539350361749854476368125160001165444386592377518471214156062931914415374991586944333207145746078109326350718440706221358057295991871414470655059067298380000656037109774710338786630888933367078379034372390496788079560459943629169052918561946745727442725369368281190051910026209591193622734259136341804729850240676770250006135353021801696392386076337504001718223658067680815949212248015446702339251093789949053641393983478847612441388001080085781319432624756168735896664845891959158346948663129124886822320036001837234653177397273404720351386153026454734915668667005780633931295945489022296793250060519202241475191466899698635518702082526983685915940145685930119237900810302112145372278882598727636114368402885405489158941774311945506635482004802147430991069216191406183052012960654162816349595370655904749872555682788588338066841826348119586841488271122746457449160031563893296229690039271203929552826940025577145347189297624796178403143619083007594443079220101332516323940370571852875129583804727037702295374984549319742907073734862014804648909600276465860358048072540519129894650936850653057136296734853482237038423511197871733859688151402960368431084698867285516810583435951966497094256280719462368027367348204637037234430591695808240428217055018121578257954960022235005608098554337184491143713632867602679355366300568264224578607765068256196857020600569425725369541285175770463673115629451816065498015955090722458818695789250992638741948202516937614109948915335441500269707563882461902378450509606818924460274710889297006466836039838326397319877298124519507627650680769419743145119669267996862966350667453999322128299482537840400718484016746079309914496011090563961804098637518053689055176093110992703404872916601707182524803051066433628520614954385386825630379512071712013466381196855021104772599544029081826256241112981972725921653373341286898705500395574896097415035566727444896529768470271675472493531750876848490989389827848403865655820053399266140055037371752775272607195803358139542094115012704205729095373012996344694543441471780953677395045469600989064129148355018984484689115710449192195864532555016255462250202087377445614942)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [11463938865883180766806549914572540544424517834,11330134397353536242898578528489651618940002512,6032632857684922123457885374957714181205356248305881227478,696981373615975814883241521659121436205271,85080734083962077393206224299293122778,422945697007475988005364817305420239064639108618876545850194436317,696981374021673524558879597248357961179360,132938216052067610376147694732619620580,20284826335856732030056890752540901,153831344191861453289086230818074191004328452235496,3723878398533818616749919838442,2287990063768978781201242530027,1012765404690846372334294568327643224908012,275661653156300639505391853,276871021986051799087096046,1012802627780653473142549590531466894057711,2505817945019713386166703956208,310731423892980938812465393,310731423965091317998461170,2515783127635229241657897328883,304684285785468187633426676,2515783127044140771376495403253,310731128745075759459639542,2218641246004390527161289482487,299847992139194518105268472,37192905946661630943482,310731128745075738251665659,2495990593821332564853233459452,51628500406023504915402590101883699909643634130957581560488190,6228639625761024116058600584409251312084845634596082884863,304682366459228466641182977,1355848463680844658959824222470938713465205,1328616569487384284585354351132468401578387,20528096412484591299289254939402648,626988864717072134353934324178316329618483974961043505355190346153,11463971532990405176884533812959952547312214457,2060125676673878196547737526714,305894244352561382026781115,2505815526429988194764078227901,769334106507324614321413778053509316080940233730204097,165508683236476939823357141791163621828,6302367041575883718377986440968984028193334362083747996110,769331914254868581407749099478270409397289253007172072,19489680051319246945347547761908372884103112101787981826228251146817457780296796086783]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 252639097446030023820635892690678674665824205644350282590663805107302020648293929250534553073726423715634584718145485046610054660628616115708733588444706653219787967821375792310278567015237479720894022398272760260427584225260157163019627981327936195615913194349453190845581866627586609702958016340503879975341723967455587206449443267181758681379408412578970236772378631082523747543569344986188653814908640588786907760309501370199202477085136897355988038279839239834039507536444693427898908755620017815975895804159989414093459402248183510507007105705456673734210926451467953285862299524474667694706750582096695854908787508291756700500415765831798752343789363220683062592182449486111185434494154093430344015868480884614484376107723460462512446893023768731138630785898731215250143448549833508016188642153147890646189430472326461636706488549058573278997194463402573094141505012978937051599074770106605283688089791585157331536956444047299897825902280949171320978416003072826849184031366969244846317993098217685267364999371987577711422599765978722901774069946617406667355608774306745217006749248904463217416354928798315684281858467077621118373421867457199139368553741947881664915470748367936352700859549349526742649263944859970979389353209945051251805525850718328835839779650920536878419956515934937380803767880688398290878670021388902221955610047864820319591047177297882038910843702199702745675988638152497144843506141895129682288283485836832726592893271169788687567646239154210841158790885626436300250356270667011646825045649343777118914903586016708285520310598513799961055434229303061336435891694852533815518471136866059771931181229247880626435316560546671049256153167468299257167660549986760512991905133014266405065821183465584960410001133715778530931752103328897486057142602557114060744103906471844721067818454475553566018603639916931995578419547897150148729634654789406424443088644677462058320454308314962814787006603264708865768751662345728879715525592435254486336750140954220370111819749778010738391561496409713834800057479392179410204441524447189726352178875054008694295028611210721437833019963482454887373454926625544626169011214138158158204619617475256746665864708124986153539422347391309920083366472515169953105798778051464197470635464141115464850487630178076966862007712022180976257449434279449257192005898971382794197717911558675691125880488711637785756519556240247378207877488593679753741050068136020340764019047606343672479755917252538926803449742431693899340786652672118041334965740921980152733472620070984180504681815508885358687067513326255091299716602746955413864096262805983425560549294711345461854660626506386103328148854164791227323304496279496536345541448465350809009292169888104174211250179879343538097101474618742428671698168975868510567723306072240874959860422452425046594673952284459912094690484254200144691188251652228608378863357441371615955460574059961631805343269148878555675179304852622804991230052374199505973692298893320964150230032614281398875207361003100)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1355847134209034071157218930617616778994337,19959772943740316827779469420602351,132938216052067610376598118467031081971,1399389981893159723980468959564586640909300,166173703189600829880633220191122039802,1246918225450324251608496097572871464625149,158853131288477098019104687334299411454,10973268010386063768025558844629642113934238719]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1711723902598992377884302014557994533305710856970085637213215764642129655184377878640262499257907929515794674753221385230535062852462225307536039601922980761554433645173010244773508205011302714807791363466802828299580253846526188655105747151584072975796345364854974511493197284559469883860009531739280256870682630749506472349752228345575512187172544461831257429332292311992304570249848929578483221846455371251875288419518310964867244609402946641848625129160249693131151451768540699879360736476098397829481405282425179710591062160313080758394233290101398622060064782776014709024271961375192336189040827015506739751888896540479024026059159522209405606216159518081288585785387939104262975891035077959342184560030503850584662697810535544011657086023635263159384637164990937627232521268897139792085356285199450692831230890949721632488743660539494862553607511161413543970636733468670741133202225779820800600531640286352709716940136373245164491836571794910931799836161521266262809761851019507905019297299699605494449809583767091814602480423990446059712748110483115077240630808918306947750634966057240049091100031717093409333038094119932447557517742167999741231844161104560187701702220570869802082525111442903082388275364522549769544958887376911932546866510869158655510590767838573597589094951703461110194897109138956058921194928013617938300389044474233025029597497522354130883570301841375339508943074018789911910553465376642426722997220803623864908852738921288161842797362712438253730410739242764831384196062766498181311930651043616910633258504276077450135342259290567801234782202972341709730998510864481521096255607637555750802888033470501442087949015420671529270386989671289170166002924066229953213784522289776709296357497283338464167341560929334984585149340821456572369214242518122648422230225613637155855427767371553871466297071340324013609021938081486202593307899680827173937314592236872274104779207214398056850190378938628470119903287733161550648885111199462412770317339226493279594232895690535414353423401875401613021283478617518506456318921633220241308495974604888156105471789287070738732888666060336404551362615036563178200603795810236385826134687947186657545195299562698854219997147966926617601377244244182400914858113370875976914028294615554055533856991594914771507668203003803069897116208745079172123333145420770792319454370246999741413092264164029010690436116600916661904560607176336086140022327471429803099817485255644481744678458184934392203498183300563567467404691552360406546140758503397128330289866599680187181319933597473841539822306261387326178119431293713654984879383977211160240423131406516103747236627300534391899045437927428148135409963039473811227176322925833442233065406715764645749246418629027814208839028759656463407028495089895139217568011812252370076905797415922166389915927500)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [93911471983275036317617845480679642118294590628945,11463802727680836993446327449989758326714836257,769325337497538745181703473155497509529901218229822757,2268139502106054501718317409577,123628346011267627605947015449157608748,36454117370227918185777,310731275328152850512291122,233350873161648636757353780,2367224277700796961888633955638,310731128745075742011335991,93911471945161416244545243881309200061538185422143,93911471945161416244545226953985839543795172812098,9367382068550487464608092344590485862881560509645566944579,6302292198807652940802577513477624548391441640031293711685,769322778174762321875314637875684966237563880794006854,3464769504381544179021373578345878231762644807606032805669560061535561,51628966326579045223944501299139791340272481127806407636591962,9991822876148350268737615367322381711505696095,275662538870036418782209380,2292265652168841666710628013444242944599397,11062411092178525110114456211972674050153653608,1143479256414892543775429112174736554402991280196330862,109671452055526012564599287701167580527,11463802729674922465170627907595662505207571825,6302364048420842691464449463317752798626825146919474865544,1399389981406352166005152991694625617388984,3464767859881396788054631880898488521353670272635143559100680927356360,6302292201365414686834076796355761450637192174678486459875,310722420764764738428937700,2592612638337046622484680165748706428795575683747273177637188224432722508999461341659387022396358881364498467067377362431]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 42449617606880713636223131415886774602333622214377006334569153625398310596476330958052693095303066812460612167830657662844918204531631599576414979508501249360852478653387068092516956102429639585082472733519656413466548237384979405667902351307002333309677851681514383427211311406127386658239428010616970490880212343719487587381298229743495922769953150457641127286207267269801854329657074108538086129865157824913018673517859543243302114572335076494507279439522509524059987501716931111608072048174562685127123423116059259771106881684504105517053583831689312476189850074821134078522496981572701593250870715582253731105909830957756765860895536646090703448990346573772432433546641189492232518197762642239077387420916532032653938193164446510602003810403158662159840318623894855286011995759902003476746894568628743458557710806639036991486631253299299551072896968470825955558565850955906991220339541243166983509448242744046918698676113970240432985457907399719525983450351825341254791821666123049938152325814003175738042360184581184711817677350932864808109967550599977889561982049308986363824932862767421097486219770085762335157603764261478607968746580850734045357624080931685702390123616082299732127666942419446001459290738855207761203750464714538012243512532077581107522945721896324408701257574079300583140185082342057621120828059972013997617539788092774546220811865423596479075541067368058777756992207647117230820394833764282324604221737921880154911720271002799090328101667035905958266026659286754418629034379230291464537193656555640947127737081501417799888280326877659227579614654530540014772589037301949060082538903886877302512713729007987168890577673369844822062067388995216699058133753717110300006778642342537011435808893441116300013826474720824946204492436240462469171625655416941029610004141452191780965943630181208192425000689293540983405673874065490859197068105368402054644715600139505727552201423976105750640462397234156445511263574336081237814385776357930367827913456338956047343503317581833195532134301570704051432636131460013162908317971347483517557637353572043923994771498498351454825972215323671710555991443231088053448267369208307524234028984813465289793013724403175039618177938625711191740667205344750986236994294525902425008526166768331300783139707124699553011667257094040767316787719625128466771985122462294186343625270093848352495555196901521523179150593120170716623222585616661769338885959769068470558478812919674170034590218712503438147132429185517923458764368544684747349030197059321295791502050334521834235574448832617937325497092562284155287442977549772749232334871409706495256859028008451850948662875621222775123439134977421110392351797453033395666879746273435546479951058830324606085482494125792446929207428128296103131435730137818434689053069015528289294883296133188353972748810538275749579366587674962907552846636937308248846245895122040742535951297003161604652617130856559690563759904021194949179286357945904086115451506868353902102954530680172656095558944161882259065042376324000726054298831074571491977311610340304)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [170823972339642598389300886898545698453]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 150 s11 9728 (Replay.Compact.unpack 150 9728 157990301032486291998257038609196411899308528709915150586194662808843153995620894562968334686287945853172274401011726875919384072317479424168412413406464050716742414058999589687702225409314114350149284913990537907324193969830741235206622751909636536854424398166955855737585135417587448430028041062600202958797144934704039383420509003531202134134365830672091049508706465645592437318309411744164822084746321902380967496193801814569743504276911798152433597662720100199681573582037883472051905241785333931372049015529427221802563612550680352947527340810049261664243244569022985557620012943023007019923092237019091846019363315235293619139761322607187285230663828329987184587797557359128269177588665372465930353427019933386288798682045499721351774018710691885627439628098732171054554241719088376215001250808088)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337514402950239456700809450068360528906787158276481574724698112 := by
  have h := step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))) 9877
  rw [show get s12 9877 = 231584178501592337514402950239456700809450068360528906787158276481574724698112 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have bit1 : assign z 128 = true := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 112 = false := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (231584178501592337514402950239456700809450068360528906787158276481574724698112 : Nat).testBit i → i=45 ∨ i=58 ∨ i=113 ∨ i=157 ∨ i=169 ∨ i=183 ∨ i=186 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337514402950239456700809450068360528906787158276481574724698112 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337514402950239456700809450068360528906787158276481574724698112 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337514402950239456700809450068360528906787158276481574724698112 : Nat).testBit i.val → i.val=45 ∨ i.val=58 ∨ i.val=113 ∨ i.val=157 ∨ i.val=169 ∨ i.val=183 ∨ i.val=186 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
