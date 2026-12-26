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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059)))) (.fork (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))) (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 37933755179011) (leaf 11545744547843))))) (.fork (.fork (.fork (.fork (leaf 20341837570051) (leaf 20342374440963)) (.fork (leaf 37934560485379) (leaf 77524764762243))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 90719172731011)))) (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 39033266823171))) (.fork (.fork (leaf 39033669476355) (leaf 39035280089091)) (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 79791760605869319544422404)) (.fork (leaf 84122371432581) (leaf 110511187370117))) (.fork (.fork (leaf 110511187435657) (leaf 7379454313395251101828)) (.fork (leaf 7379454317793297612932) (leaf 41232558546947)))) (.fork (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (.fork (leaf 42334217707533) (leaf 42334217805837)))))) (.fork (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 86321394720901)) (.fork (leaf 112709673787525) (leaf 112710479126669))) (.fork (.fork (leaf 112710479093893) (leaf 7527046280383705464964)) (.fork (leaf 25840603766799) (leaf 81605370723237347941498886)))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))) (.fork (.fork (leaf 1187857) (leaf 26940249612301)) (.fork (leaf 44532435656717) (.fork (leaf 82209907429036952849055752) (leaf 97316511015049)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114908697059465) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (leaf 1204243)))) (.fork (.fork (.fork (leaf 12645793161219) (leaf 14844816416771)) (.fork (leaf 14844950634499) (leaf 83023128322179))) (.fork (.fork (leaf 116008477155459) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 7748434236364146507923)))))) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 29138736029715)) (.fork (leaf 29139004465171) (leaf 46732801122323))) (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (.fork (leaf 29139004465157) (leaf 46732801187861)) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))) (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657363) (.fork (leaf 99516071190675) (leaf 117108257235091)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516339626131) (leaf 117108525670547)) (.fork (leaf 117110136283283) (leaf 86321931657349))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117108525670533) (leaf 117110136348821))) (.fork (.fork (leaf 117110136283269) (leaf 1237015)) (.fork (leaf 87421443301523) (.fork (leaf 100615582834835) (leaf 100615985504407)))))) (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118208171532435))) (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401)))) (.fork (.fork (.fork (leaf 31337759301653) (leaf 31338296188949)) (.fork (leaf 48930482233365) (leaf 48932092846101))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107194376)) (.fork (leaf 119309428007049) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))) (.fork (.fork (leaf 1269787) (leaf 32437673631771)) (.fork (leaf 50031738724379) (leaf 32437673615379)))) (.fork (.fork (.fork (leaf 50031738740763) (leaf 85232590831888008332066826)) (.fork (leaf 87421711769747) (leaf 120407194837147))) (.fork (.fork (leaf 120407194820755) (leaf 8043618172539877081226)) (.fork (leaf 1286173) (.fork (leaf 18143888236557) (leaf 15944730714125)))))) (.fork (.fork (.fork (.fork (leaf 51129237069837) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280076) (leaf 103914654638235))) (.fork (.fork (leaf 103914654638229) (leaf 121508719763613)) (.fork (leaf 103914386137229) (leaf 6936696433977169445004)))) (.fork (.fork (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732)) (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572))) (.fork (.fork (leaf 1302559) (leaf 34636831121435)) (.fork (leaf 52229017165851) (.fork (leaf 52231030448159) (leaf 86440483642843358226989070)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)) (.fork (leaf 122606218076311) (leaf 122606218076303))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)))) (.fork (.fork (.fork (leaf 8191210140627843072142) (leaf 1318945)) (.fork (leaf 35736342749213) (leaf 35736342749209))) (.fork (.fork (leaf 53328528793625) (leaf 35736342749201)) (.fork (leaf 53328528793617) (.fork (leaf 53330676293663) (leaf 53330676293661)))))) (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 87045020344130017658339344) (leaf 87046200935750735069642768)) (.fork (leaf 87046201075363972919820312) (leaf 87046201075363972919820304)))) (.fork (.fork (.fork (leaf 87046201075363972785569808) (leaf 88521357631641)) (.fork (leaf 88521357631633) (leaf 106113677910173))) (.fork (.fork (leaf 88521357598865) (leaf 106113677910169)) (.fork (leaf 106113677910161) (.fork (leaf 88521223381137) (leaf 106113677893785)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106113677861009) (leaf 1335331)) (.fork (leaf 23641983311875) (leaf 87650737709102135901454371))) (.fork (.fork (leaf 91820295217283) (leaf 94019452690563)) (.fork (leaf 124805778268291) (leaf 1351717)))) (.fork (.fork (.fork (leaf 29140078338083) (leaf 55528357404707)) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (.fork (leaf 55528357404677) (leaf 125906229436579)) (.fork (leaf 125906229436549) (.fork (leaf 6641602578041397330052) (leaf 8412490009117514285188)))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 88859811120685952419553286)) (.fork (leaf 100617059360931) (leaf 127005875298467))) (.fork (.fork (leaf 127005875364007) (leaf 8486285992611741450374)) (.fork (leaf 1400875) (leaf 32438747504683)))) (.fork (.fork (.fork (leaf 58827026571307) (leaf 32438613270563)) (.fork (leaf 58827831877675) (leaf 6862972516324592599178))) (.fork (.fork (leaf 8633913990596238000266) (leaf 1417261)) (.fork (leaf 26941055131685) (.fork (leaf 26941055131661) (leaf 24741897609229)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 59926403964965) (leaf 59926403964941)) (.fork (leaf 59926403915789) (leaf 90671650296583557193433100))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)))) (.fork (.fork (.fork (leaf 1433647) (leaf 34637904994343)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 97318524477583)) (.fork (leaf 131403519221927) (.fork (leaf 131403384938639) (leaf 7010555477762724118670)))))) (.fork (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))) (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 62125695688749) (leaf 35737416622097)))) (.fork (.fork (.fork (leaf 62126769446959) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 62125695672337))) (.fork (.fork (leaf 62126769446929) (leaf 106114751783057)) (.fork (leaf 132504104607919) (.fork (leaf 132504104607889) (leaf 8855301943827497320616)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8855234388183685070992) (leaf 8855301943827363070096)) (.fork (leaf 1466419) (leaf 63225878454323))) (.fork (.fork (leaf 63225475784739) (leaf 63225475784723)) (.fork (leaf 63225878437923) (leaf 63225878437907)))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 133602945163427))) (.fork (.fork (leaf 133602945163411) (leaf 1482805)) (.fork (leaf 29140480991253) (leaf 31339638464533))))) (.fork (.fork (.fork (.fork (leaf 64325255864341) (leaf 33538661720085)) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)))) (.fork (.fork (.fork (leaf 101716973740181) (leaf 103916265447589)) (.fork (leaf 103916265447573) (leaf 101716973625493))) (.fork (.fork (leaf 103915996881045) (leaf 134702859460773)) (.fork (leaf 6936804533563976614036) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (leaf 1499191))) (.fork (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)))) (.fork (.fork (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)) (.fork (leaf 1515577) (leaf 35737953542169))) (.fork (.fork (leaf 66524816023605) (leaf 66524279119897)) (.fork (leaf 66524816023577) (.fork (leaf 94300641436780481776877592) (leaf 94300641436780481642561560)))))) (.fork (.fork (.fork (.fork (leaf 106115288719541) (leaf 101717107974297)) (.fork (leaf 136901614297269) (leaf 106115288719513))) (.fork (.fork (leaf 136902151184567) (leaf 136901614297241)) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (.fork (leaf 136901614280857) (leaf 136902151184537)) (.fork (leaf 9150449853405299277976) (leaf 34638576050203))) (.fork (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738222026805)) (.fork (leaf 35738222026797) (leaf 68723839311931))) (.fork (.fork (leaf 33539064504365) (leaf 33539064504349)) (.fork (leaf 68723570860085) (leaf 33539064438813)))) (.fork (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 68723839311917) (leaf 68723570810925))) (.fork (.fork (leaf 68723570745373) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 139101174472861) (leaf 139100905971869)))))) (.fork (.fork (.fork (.fork (leaf 9298023808194401697964) (leaf 1564735)) (.fork (leaf 35738356244527) (leaf 35738356244511))) (.fork (.fork (leaf 69823350956091) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (.fork (leaf 69823216705591) (leaf 34638576082975)) (.fork (leaf 69823216705583) (leaf 69823216705567))) (.fork (.fork (leaf 69823216607263) (leaf 96114251527134608588390430)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117023)) (.fork (leaf 105015642808479) (leaf 140200551833775))) (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 9371810785588751483038) (leaf 1581121)))) (.fork (.fork (.fork (leaf 35738356228129) (leaf 70922862583841)) (.fork (leaf 35737953509409) (leaf 70922862534689))) (.fork (.fork (leaf 70922862469153) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288241712) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)))))) (.fork (.fork (.fork (.fork (leaf 96718788228420168508112928) (leaf 141300197744829)) (.fork (leaf 141300197728433) (leaf 141300197728417))) (.fork (.fork (leaf 7121298999747529801888) (leaf 1613893)) (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348)))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 7822338331541218279556)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 4899528711) (leaf 5839052807))) (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 14430052551) (leaf 15503794375)))) (.fork (.fork (.fork (leaf 15503909063) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665))) (.fork (.fork (leaf 44535120453701) (leaf 57729259987013)) (.fork (leaf 48933703852103) (.fork (leaf 57729796874311) (leaf 57730333745223)))))) (.fork (.fork (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 110514274869385))) (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 114912455614601) (leaf 128107668906183)))) (.fork (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 74) (leaf 202))) (.fork (.fork (leaf 5302231115) (leaf 6107537483)) (.fork (leaf 7181279307) (.fork (leaf 7181393995) (leaf 817072465783336024931681452042)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 14698537163))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978)))) (.fork (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 44535388921869) (leaf 51132458688581))) (.fork (.fork (leaf 42336231399437) (leaf 59928551710733)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 114912724082885) (leaf 121510062301387)))))) (.fork (.fork (.fork (.fork (leaf 130306155323595) (leaf 114912724082829)) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693)))) (.fork (.fork (.fork (leaf 8707854109071898083468) (leaf 44535523139655)) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (.fork (leaf 122609439695047) (leaf 113813078204559)) (.fork (leaf 1712209) (.fork (leaf 62128917192781) (leaf 62128917192777)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)) (.fork (leaf 114912724066449) (leaf 132505178546321))) (.fork (.fork (leaf 8855446076609906966728) (leaf 1728595)) (.fork (leaf 63227757764691) (leaf 63227623530515)))) (.fork (.fork (.fork (leaf 102157552558725185994768402) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133604958691475))) (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (.fork (leaf 1744981) (leaf 48933972254741)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 119311307530389)) (.fork (leaf 117112149942421) (leaf 119311307415701)))) (.fork (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))) (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (.fork (leaf 103367511432038939215151126) (leaf 119311441748167)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122610110881991) (leaf 119311441649815)) (.fork (leaf 122609976631495) (leaf 122609976533143))) (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 53332287348821) (leaf 66526426882133)))) (.fork (.fork (.fork (leaf 66526963769431) (leaf 66526426882073)) (.fork (leaf 53332287332425) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 53332287234073)))))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 103972048106303450790821912) (leaf 136903762043093))) (.fork (.fork (leaf 119311441764505) (leaf 136903762043033)) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352))) (.fork (.fork (leaf 9150593986187843141784) (leaf 1794139)) (.fork (leaf 51133398212635) (.fork (leaf 52232909840411) (leaf 50033349713947)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122610379350219) (leaf 122610245066955)) (.fork (leaf 122610245001371) (leaf 9224371956933029675162))) (.fork (.fork (leaf 1810525) (leaf 68725987057755)) (.fork (leaf 53332555816989) (leaf 53332555767885)))) (.fork (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (.fork (leaf 105181121517887267174711324) (leaf 139103053766869)) (.fork (leaf 121510733455517) (leaf 139103053766813))))) (.fork (.fork (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (.fork (leaf 9298167940976811344076) (leaf 1826911)) (.fork (leaf 69825498701915) (leaf 69825498701911)))) (.fork (.fork (.fork (leaf 69825498701855) (leaf 69825364418591)) (.fork (leaf 140202699612319) (leaf 140202699579551))) (.fork (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)) (.fork (leaf 9371954918371161129118) (.fork (leaf 53332690051161) (leaf 53332690018385)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332689952801) (leaf 53332555735073)) (.fork (leaf 53332287299617) (leaf 106390194929471084095537232))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))) (.fork (.fork (.fork (leaf 1859683) (leaf 63228831637603)) (.fork (leaf 63229100073059) (leaf 63228697403427))) (.fork (.fork (leaf 63229100089443) (leaf 63228831621155)) (.fork (leaf 63229100056611) (.fork (leaf 106993846205060452603936802) (leaf 133606166798563)))))) (.fork (.fork (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 8634112179769926238370) (leaf 1876069))) (.fork (.fork (leaf 57731139264581) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)))) (.fork (.fork (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (.fork (leaf 128108474179749) (leaf 130307497435301)) (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 1892455))) (.fork (.fork (leaf 57731273482311) (leaf 61029942616135)) (.fork (leaf 131407277777095) (leaf 135805324288199)))) (.fork (.fork (.fork (leaf 128108608413863) (leaf 127008828350631)) (.fork (leaf 131407143297191) (leaf 135805189808295))) (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 62129454243941) (.fork (leaf 66527500755045) (leaf 66528037642343)))))) (.fork (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66527500738633) (leaf 66528037642313))) (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 136905372803303) (leaf 136905372803301)))) (.fork (.fork (.fork (leaf 132506789388489) (leaf 136904835899593)) (.fork (leaf 136905372803273) (leaf 9150666052579048063144))) (.fork (.fork (leaf 8855486620552901755048) (leaf 9150666052579047833768)) (.fork (leaf 9150666052578913616040) (.fork (leaf 1925227) (leaf 109412288176133265261609002)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407546245323) (leaf 130307900334283)) (.fork (leaf 138004616011979) (leaf 130307900137643))) (.fork (.fork (leaf 131407411765419) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 62129722712109)))) (.fork (.fork (.fork (leaf 68726792478765) (leaf 68727060930661)) (.fork (leaf 62129722662989) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 68726792233005)))))) (.fork (.fork (.fork (.fork (leaf 132507057873125) (leaf 139104127639781)) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (.fork (leaf 139104127590605) (leaf 9298240007368016167084)) (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)))) (.fork (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 69826572574827) (leaf 62129856929839))) (.fork (.fork (leaf 69826572574823) (leaf 69826572574767)) (.fork (leaf 69826438324271) (.fork (leaf 69826438291503) (leaf 110621361574202983892762670)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140203907735727) (leaf 131407411994799)) (.fork (leaf 140203773485231) (leaf 140203773452463))) (.fork (.fork (leaf 9372026984762366017742) (leaf 9372026984762365821102)) (.fork (leaf 9372026984762097385646) (leaf 1974385)))) (.fork (.fork (.fork (leaf 62129856716849) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 141303419347177)) (.fork (leaf 8892402629997261095088) (.fork (leaf 114) (leaf 242)))))) (.fork (.fork (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (leaf 7852679251))) (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979)))) (.fork (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403))) (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515))) (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243)))) (.fork (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (.fork (leaf 2007157) (leaf 68727597867123)))))) (.fork (.fork (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 66528306159669) (leaf 68727329415269))) (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571733) (leaf 64329148571701)))) (.fork (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483732693)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 2023543) (leaf 69827109511283))) (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 69826975260775) (leaf 69826975260759)))) (.fork (.fork (.fork (leaf 69826975260727) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 140204310421735)) (.fork (leaf 140204310421719) (.fork (leaf 140204310421687) (leaf 135805995376823)))))) (.fork (.fork (.fork (.fork (leaf 135805995245751) (leaf 2039929)) (.fork (leaf 66528440164409) (leaf 66527500640313))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 141303956185305)) (.fork (leaf 141303956185273) (leaf 9187586568371679461560))) (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (.fork (leaf 68727732068443) (leaf 68727732068411)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69827243696235) (leaf 69827243696187)) (.fork (leaf 67627683504187) (leaf 67627683373115))) (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (leaf 140204578857195)))) (.fork (.fork (.fork (leaf 140204578857179) (leaf 9372081034554964132026)) (.fork (leaf 2072701) (leaf 114852675792889672658419804))) (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)))))) (.fork (.fork (.fork (.fork (leaf 141304224768237) (leaf 141304224768189)) (.fork (leaf 141304224653533) (leaf 141304224653501))) (.fork (.fork (leaf 141304224522429) (leaf 9335178535360133824700)) (.fork (leaf 2089087) (leaf 115457138711704186634747966)))) (.fork (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 141304358985919))) (.fork (.fork (leaf 9408965512754617893054) (leaf 2105473)) (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841345)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (leaf 70927023743073))) (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889590897) (leaf 70926889590881)))) (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889525313) (leaf 70926889394241))) (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (.fork (leaf 70926084087873) (leaf 141304359002361)))))) (.fork (.fork (.fork (.fork (leaf 141304359002353) (leaf 141304359002305)) (.fork (leaf 141304358969585) (leaf 141304358969537))) (.fork (.fork (leaf 141304358904001) (leaf 141304224751809)) (.fork (leaf 141304224686273) (leaf 141303956250817)))) (.fork (.fork (.fork (leaf 9482770506747171700960) (leaf 9482770506747171569856)) (.fork (leaf 9482770506746634698944) (leaf 9482770504547611443392))) (.fork (.fork (leaf 9482761497348356702400) (leaf 3162371)) (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3219847)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (leaf 3285391))) (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (leaf 3449251)))) (.fork (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3383707))) (.fork (.fork (leaf 3211529) (leaf 3326217)) (.fork (leaf 3178765) (.fork (leaf 3195149) (leaf 3244301)))))) (.fork (.fork (.fork (.fork (leaf 3326221) (leaf 3162383)) (.fork (leaf 3211535) (leaf 3326223))) (.fork (.fork (leaf 3457297) (leaf 3178773)) (.fork (leaf 3195157) (leaf 3227925)))) (.fork (.fork (.fork (leaf 3277077) (leaf 3424537)) (.fork (leaf 3162395) (leaf 3244315))) (.fork (.fork (leaf 3277083) (leaf 3391773)) (.fork (leaf 3359007) (.fork (leaf 3490079) (leaf 3178785)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211553) (leaf 3359011)) (.fork (leaf 3457315) (leaf 3309863))) (.fork (.fork (leaf 3375405) (leaf 3391789)) (.fork (leaf 3440941) (leaf 3457325)))) (.fork (.fork (.fork (leaf 3522861) (leaf 3359023)) (.fork (leaf 3408175) (leaf 3457327))) (.fork (.fork (leaf 3522863) (leaf 3375413)) (.fork (leaf 3391797) (.fork (leaf 3424565) (leaf 3506485)))))) (.fork (.fork (.fork (.fork (leaf 3211577) (leaf 3359035)) (.fork (leaf 3391803) (leaf 3473723))) (.fork (.fork (leaf 3506491) (leaf 3522875)) (.fork (leaf 3244351) (leaf 3350935)))) (.fork (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (leaf 3473729))) (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3547567) (.fork (leaf 3178821) (leaf 3195205)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3227973) (leaf 3342661)) (.fork (leaf 3162439) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3293511)) (.fork (leaf 3342663) (leaf 3162443)))) (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (leaf 3342667))) (.fork (.fork (leaf 3457357) (leaf 3211601)) (.fork (leaf 3244369) (.fork (leaf 3162451) (leaf 3391829)))))) (.fork (.fork (.fork (.fork (leaf 3424597) (leaf 3490133)) (.fork (leaf 3359063) (leaf 3490135))) (.fork (.fork (leaf 3211609) (leaf 3178845)) (.fork (leaf 3318163) (leaf 3408225)))) (.fork (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3162467) (leaf 3391845))) (.fork (.fork (leaf 3424613) (leaf 3391851)) (.fork (leaf 3457387) (.fork (leaf 3539307) (leaf 3211631)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3244399) (leaf 3285391)) (.fork (leaf 3342703) (leaf 3375473))) (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (leaf 3482023)))) (.fork (.fork (.fork (leaf 3359091) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249))) (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3506553) (.fork (leaf 3539321) (leaf 3187075)))))) (.fork (.fork (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479))) (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (leaf 3539325)))) (.fork (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3441023))) (.fork (.fork (leaf 3473791) (leaf 3506559)) (.fork (leaf 3539327) (.fork (leaf 67) (leaf 195)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 11274616839) (leaf 11275395112))) (.fork (.fork (leaf 11678048302) (leaf 12080021511)) (.fork (leaf 12080701492) (leaf 12885426183)))) (.fork (.fork (.fork (leaf 12886007872) (leaf 647175)) (.fork (leaf 15033171975) (leaf 15033491552))) (.fork (.fork (leaf 15301640199) (leaf 16643981319)) (.fork (leaf 16644104312) (.fork (leaf 16912449543) (leaf 16912539772)))))) (.fork (.fork (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (.fork (leaf 11678081070) (leaf 12080734260)) (.fork (leaf 12886040640) (leaf 15033524320)))) (.fork (.fork (.fork (leaf 16644137080) (leaf 16912572540)) (.fork (leaf 17046790270) (leaf 86871082516496))) (.fork (.fork (leaf 92368640737296) (leaf 98965710602256)) (.fork (leaf 105562780467216) (.fork (leaf 123154966773776) (leaf 136349106503696)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138548129792016) (leaf 92369177608216)) (.fork (leaf 98966247473176) (leaf 105563317338136))) (.fork (.fork (leaf 10201194520) (leaf 123155503644696)) (.fork (leaf 136349643374616) (leaf 138548666662936)))) (.fork (.fork (.fork (leaf 92369580261406) (leaf 95668115193886)) (.fork (leaf 98966650126366) (leaf 105563719991326))) (.fork (.fork (leaf 13892829214) (leaf 123155906297886)) (.fork (leaf 136350046027806) (.fork (leaf 138549069316126) (leaf 139648580960286)))))) (.fork (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 105564391079976) (leaf 11274936360))) (.fork (.fork (leaf 13892911144) (leaf 116559507521576)) (.fork (leaf 123156577386536) (leaf 125355600674856)))) (.fork (.fork (.fork (leaf 136350717116456) (leaf 138549740404776)) (.fork (leaf 139649252048936) (leaf 98967723868206))) (.fork (.fork (leaf 105564793733166) (leaf 116559910174766)) (.fork (leaf 123156980039726) (.fork (leaf 125356003328046) (leaf 136351119769646)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 105565196386356) (leaf 12080242740))) (.fork (.fork (leaf 13893009460) (leaf 116560312827956)) (.fork (leaf 123157382692916) (leaf 125356405981236)))) (.fork (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 139650057355316) (leaf 12885549120))) (.fork (.fork (leaf 116561118134336) (leaf 123158187999296)) (.fork (leaf 125357211287616) (.fork (leaf 136352327729216) (leaf 138551351017536)))))) (.fork (.fork (.fork (.fork (leaf 139650862661696) (leaf 15033172047)) (.fork (leaf 15034081376) (leaf 16643981391))) (.fork (.fork (leaf 123159530176596) (leaf 136353669906516)) (.fork (leaf 139652204838996) (leaf 125359358771296)))) (.fork (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 136354743648356))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩,⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [1, 13, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.sepC 7 (by decide)),(m.upC 7 0 [5, 15, 23] (by decide))⟩,⟨(m.upC 7 0 [5, 15, 39] (by decide)),⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 3, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 7 1 [6, 3, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))⟩⟩,⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 0 [10, 9, 27] (by decide)),(m.upC 11 0 [9, 15, 27] (by decide))⟩,⟨(m.upC 11 0 [9, 15, 43] (by decide)),(m.upC 11 0 [9, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩,⟨(m.sepC 13 (by decide)),⟨(m.upC 13 0 [12, 15, 5] (by decide)),(m.upC 13 0 [12, 9, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 0 [12, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.upC 13 1 [12, 15, 29] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [15, 9, 29] (by decide)),(m.upC 13 1 [15, 29, 45] (by decide))⟩,⟨(m.upC 13 1 [9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩,⟨(m.upC 14 0 [15, 12, 46] (by decide)),⟨(m.upC 14 0 [15, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩,⟨⟨(m.lowC 15 0 [14, 13, 11, 7, 31] (by decide)),(m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))⟩,⟨(m.lowC 15 0 [14, 13, 11, 31, 47] (by decide)),(m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 15 0 [13, 11, 7, 31, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 31] (by decide)),⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 23, 17] (by decide)),⟨(m.upC 21 0 [20, 23, 5] (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [20, 5, 53] (by decide))⟩,⟨(m.upC 21 0 [17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 18, 30] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 18, 6] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 54] (by decide)),⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 31, 55] (by decide)),⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)),(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩,⟨(m.upC 25 0 [24, 17, 9] (by decide)),(m.upC 25 0 [27, 17, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 25 0 [27, 9, 57] (by decide)),(m.upC 25 0 [29, 17, 9] (by decide))⟩,⟨(m.upC 25 0 [17, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [24, 27, 9] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 31, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [31, 11, 59] (by decide)),⟨(m.lowC 27 0 [26, 25, 31, 11, 59] (by decide)),(m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [26, 25, 31] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 31, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 31, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 31, 11] (by decide)),(m.upC 27 1 [25, 31, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [31, 11, 59] (by decide))⟩,⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.upC 28 0 [30, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 25] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [31, 25, 13] (by decide))⟩,⟨(m.upC 29 1 [31, 25, 61] (by decide)),⟨(m.upC 29 1 [31, 13, 61] (by decide)),(m.upC 29 1 [25, 13, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 22] (by decide)),⟨(m.upC 30 1 [31, 26, 14] (by decide)),(m.upC 30 1 [31, 26, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 31 0 [30, 27, 15] (by decide)),(m.upC 31 0 [30, 15, 63] (by decide))⟩,⟨(m.upC 31 0 [27, 23, 15] (by decide)),(m.upC 31 0 [27, 15, 63] (by decide))⟩⟩,⟨⟨(m.upC 31 0 [23, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.upC 31 1 [30, 29, 63] (by decide))⟩,⟨(m.upC 31 1 [29, 23, 63] (by decide)),(m.upC 31 1 [29, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 43] (by decide)),⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨⟨(m.upC 36 0 [37, 38] (by decide)),(m.upC 36 0 [37, 44] (by decide))⟩,⟨(m.upC 36 0 [37, 52] (by decide)),⟨(m.upC 36 0 [44, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)),⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.sepC 40 (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),⟨(m.sepC 41 (by decide)),(m.upC 41 0 [43, 33, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 0 [40, 36, 12] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 47, 13] (by decide)),(m.upC 45 0 [47, 41, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 43, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 47 0 [46, 39, 15] (by decide)),(m.upC 47 0 [45, 39, 15] (by decide))⟩,⟨(m.upC 47 0 [43, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [50, 52, 56] (by decide)),(m.upC 48 0 [50, 56, 16] (by decide))⟩,⟨(m.upC 48 0 [52, 56, 16] (by decide)),⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.upC 49 0 [48, 51, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [51, 33, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 48, 34] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩⟩,⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 55] (by decide)),⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),⟨(m.sepC 52 (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 39, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.upC 59 0 [58, 43, 27] (by decide)),(m.upC 59 0 [51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 61 1 [60, 63, 53] (by decide)),(m.upC 61 1 [60, 63, 29] (by decide))⟩,⟨(m.upC 61 1 [63, 53, 45] (by decide)),(m.upC 61 1 [63, 53, 29] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 60, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 47, 31] (by decide)),⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [62, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 55, 31] (by decide)),(m.upC 63 1 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 1 [61, 55, 31] (by decide)),(m.upC 63 1 [59, 55, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)),(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 3 1 (by decide)),(m.bitC 3 5 (by decide))⟩,⟨(m.bitC 5 0 (by decide)),⟨(m.bitC 5 1 (by decide)),(m.bitC 5 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 5 5 (by decide)),(m.bitC 6 0 (by decide))⟩,⟨(m.bitC 6 1 (by decide)),(m.bitC 6 5 (by decide))⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 9 0 (by decide))⟩,⟨(m.bitC 9 1 (by decide)),(m.bitC 9 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 9 3 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 12 0 (by decide)),(m.bitC 12 2 (by decide))⟩⟩,⟨⟨(m.bitC 12 3 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),⟨(m.bitC 14 4 (by decide)),(m.bitC 15 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 15 1 (by decide)),(m.bitC 16 0 (by decide))⟩,⟨(m.bitC 16 3 (by decide)),(m.bitC 18 4 (by decide))⟩⟩,⟨⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 21 5 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩⟩,⟨⟨(m.bitC 22 5 (by decide)),(m.bitC 25 0 (by decide))⟩,⟨(m.bitC 25 1 (by decide)),⟨(m.bitC 25 2 (by decide)),(m.bitC 25 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 27 1 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),(m.bitC 28 3 (by decide))⟩⟩,⟨⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩,⟨(m.bitC 30 2 (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩,⟨⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 33 2 (by decide)),(m.bitC 33 5 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨⟨(m.bitC 37 3 (by decide)),(m.bitC 39 1 (by decide))⟩,⟨(m.bitC 39 2 (by decide)),⟨(m.bitC 40 0 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 42 0 (by decide)),(m.bitC 42 4 (by decide))⟩⟩,⟨⟨(m.bitC 43 1 (by decide)),(m.bitC 45 0 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 48 0 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 52 1 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),⟨(m.bitC 52 5 (by decide)),(m.bitC 54 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 54 5 (by decide)),(m.bitC 55 0 (by decide))⟩⟩,⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 56 0 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩,⟨⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩,⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 0 38 0 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩,⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩,⟨(m.pairC 7 0 31 0 (by decide)),⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩,⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 25 0 (by decide))⟩,⟨(m.pairC 19 0 31 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩,⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩,⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 25 0 31 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩,⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩,⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 41 0 (by decide)),(m.pairC 31 0 47 0 (by decide))⟩,⟨(m.pairC 31 0 49 0 (by decide)),⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,151735020720138,46182978195467,81367350284300,81369497767949,151738241945614,310099059052559,327691245096976,362875617185809,433244361363474,362876690927635,362878838411284,433247582588949,433251877556246,50583172648984,59379265671193,59379802542106,332092513292315,464033908625436,340889143185437,393666775060510,464035519238175,94567933251616,367281180872737,376077810765858,499223113076771,19596021796,23354118181,27649085478,57720213544,62015180841,62015639594,62013018155,178140481753133,230917039886382,195734815412271,230919187501104,230921334984753,459649822396466,477242008440883,512426380529716,442056560644149,477244156055606,512428528144439,459649820430392,512430675628089,477242006474810,512426378563643,21208928316,28725121086,28725579839,398961164933269543421546561,58794086466,63089053763,55033827396,58794152005,63089512518,63086891079,34536232497912903700553,178141555494986,178141553659979,204529834561612,169343313154125,239714204815438,459650896138319,486040249208912,521224621297745,459650894303314,486039175204947,521223547293780,450852653797461,521227842523222,486039173369943,521223545458776,21745864794,29798928476,21206896734,408630210234900743977504867,32174977212080062009444,477245766996069,490440443531366,477245765029991,490439906529384,490439904563305,204533591281770,208931637792875,490441517404269,490440980271214,490440978436207,427975384820241810414702704,34536448719079703908465,230925093933170,244119770468467,525629111111796,543221297156213,512434432610422,508035312357495,525628572143736,543220758188153,525630184984698,521231601340539,552018464051324,521231599505533,525629646016638,31947657343,33021399168,31410196609,31409672322,31408623747,33021464708,31947067525,31946543238,31945494663,33020809352,33020285065,33019236490,26577834123,26576785548,3664450022650534889795930886286,66311590031,67385331856,65774129297,65773605010,65772556435,67385397396,66311000213,66310475926,66309427351,67384742040,67384217753,67383169178,60941766811,60940718236,56645750941,302267762492004626020765854,274910391472287,266113224183968,266113223659681,266113222611106,274909317206179,274909316681892,274909315633317,257312835670182,257312834621607,257308539654312,556419732115625,547622564827306,547622564303019,547622563254444,556418657849517,556418657325230,556418656276655,538822176313520,538822175264945,538817880297650,279308438048947,266113761120436,266113760596149,279307900653750,279307900129463,279307899080888,560817778692281,547623101763770,547623101239483,547623100190908,560817240772798,560817239724223,543220758712512,543216463745217,279309511921858,274910928015555,274910927491268,274910926442693,279308974526662,279308972953799,270508584964296,270504289997001,560818852565194,556420268658891,556420268134604,560818315169997,560818314645710,379611858025047785011482832,3723878398533908715133967536338,275659881476161254932615379,295012731564574974149791957,2505885644570463920013420826839,25962752021863252519119547878772953,394127675786517427570020572,295005647204103767823323359,3367337155829698736959615799520,311907879299243541086212322,23909610725211147210979,2416152805,4026765543,10469216488,36780085482,38390698220,40538181870,44833149168,3490025714,4026896628,7248122102,37853958392,38390829306,41612054780,45907022078,129756600832255,116561923903744,116561923379457,129756063437058,129756062912771,402469848453380,398071264547077,398071264022790,402469311058183,402469310533896,391706724319651455163306249,391706724463766643239162122,31289353326164871090443,394124871286943072905269516,33945864629959086248205,191337842970894,186939257491727,472847183614224,481643276636433,468448598135058,472846644646163,481642737668372,226526510551317,235322603573526,222127925072151,235323140444440,226525971583257,235322064605466,508035851194651,516831944216860,503637265715485,25962752079892577304348280902127903,25962752060549764262585005237047585,25962752079897299832976133247766819,110874169638,86178107687,379619974628471217820340525,93181881081063554290827707446968378520659747344688,257527913381994995692802354,2079954478262363281442927644979,276870726549865660946780469,111947714870,86177911096,111947911481,102821105978,110876397883,20203726429766389912307142815322433,295012141304800008190693698,114094936387,29856974723800339790458176694391108,25070326037989090763931326180462919,25475964284228668315065503156441418,461828554846805744978694476,473913975381508598435877197,2476177510334555939557612818766,494455678061052546466845008,115708039505,24339961177120204072243441976840531,23041778044314926414897535674814805,3723878398829110705291095970134,2367220645020199975997378335063,2060145022143449308805405741400,113021456729,102822875482,1911606725867492890238977347932,116243075424,301056917940763964056211810,5709682305685905030576451060872606052309700965,291385511383846930658562407,36750364204313750999401,85080409585223917500413821525277938026,278084965896596592349352300,3268312835528038054057002471790,3060342529211794655077981491567,2198811229291259196762999066993,102823137651,85080896402689045516132031130746425720,110339461497,102286266746,33057736388566721991035,113023684988,102284235133,2436495720376259463441191375230,297423793991242605182685567,696981374102803172644007211920283954680197,28042366043830084112775,229723062631056051436032392,1208819892635047853922058144707430148411787,33057736388562963894668,102284431757,3773395991840173693419877044622,696981374102783336584288512231770890441103,30551231273664879989138,110337495443,696979375635865440794415236090395668844949,83086161844304760700203810415336296856,478750269027835068952154521,484784271504135513069195675,37929982871568310833565,1535532158532876009524369463934031325434271,23446762641284667271572897463931302,21012873488846466820699227309609389,102285480367,696981374102783342633197795423551758406065,3819501137640591795,44998826448888812926619335842851528275559314537955492928852477,7493268190020428870999838392848381638019781119]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 272037965925994242758810593227931561321849047001207904869174600132112037317649633635851007694865980460087855671445960109931105892150388134600227272125361715243393486267499533101662033839086823613365672081915372806114950110898267287785011857526737700371429911293083672883091643173765103376048179235503676957132199370610731997889751540397888842568245292814710571097383276365320334902484647894800110318671793507601552409722864175594674910908947348309502028506397270901706339939166415477430687450120085215748072129648219179711198213412659357166700632691117991584479905991751392446392724673626153108265179037002260087446843064596998623635443584188953246417523740718543560552776546928329078764883093363343749596622702768357328786503327259642694641088343490830684047472627515962460230452057810826880327359897470612873736511419582875100376647258015847149217350292296792319894036293213912505880221375457097758361188012155609034496457451452998018003737341970857343142111401749032815700371252586262105025514791649614501844303400805658434325361589465396555018092148403632023270723980454205047454682851759215088690956117738846598064740304013165289034866402471384343503998246381870093365803640732858338575065329169236055441886891806350619616999472361996173872365909359144956369220938963229298027515443383954229036225290741087058742697943360217128909595896430543451376349693793715867711028941707596230357687757897348442523047570066857493296887115407963207245655187744047314532724513218486819790415877879465534741445211808791794478797334196119971047520234042635269360018045089808531118072274514543631867106189725484018826107866723537891770606152181628926312793181316653372663897899252269050716807660971461885926774092613062568756119075316906475296037412327767963691371335562929100299325943025083206146168384830115138678938889583790546257236779710833255079382061494550453892139326273903337591540506988508824218205884527982530800846909779119207711551903168944711273499906181918249063548983279294935229295312290267380335951995907247542152033002170864007336580939389715722299750263257430584967118249265229028122248778056694891848367014169411567476817962173723163373788686062145663870591360315614569466820874714971421444510374607901655591961454032113962560090529000043374058607498540273807687900832182842866683748396854765839937230784359691366927759639903978262480309355884791540755074562310116823153113193411299408600349978765951909337723197290064411584916405186766183243267210402839019703585014032216890350050576525208833179192542691000543560047718458430881224142272570706505917203878767955207916766171362729036161150640743235931035377586084478864457294548842076430051125561428476923940982775084329160879350650257698211349205782847754058846058972899874726547088950091965076884580892965484058048534365683565602534287958780894983486418363391850612969290939697589906049105666379696982437449380817326488770517199108483845586618782136396027280213044129260080451406613016900800365423596450503228925190345752603817465101179152974523645382649227005551993003279572648312103632117816451073003768142832614265663289371680198124550458174700470427386876436079420435032907341316749576832986743044253669799338566940957390895017805188573937778098607005430927660264343912411588400205495749113825826945926325520668839045571072452981520817120578534133034218289933376007592346188074700026604351924685127338259068202895089002173285213882220788505064888565366294543090566806632808316984398164982909537226115711015745133744762843982711340977569285071827815838136458843476268267440192676291930210120017042351818603907198661126058765719844703879925002573263644575523144175073912359705781458748182896674125215144312406283903907716846990712376597962119684241154029678848545913285643321592011968788396397465385604105243742077928397145831498996082473181248211954570332845209908630408403355922472215384755029810523578081741301879507687714208766061271650302119856277002474116615806355507409883743975428534868640495133326786871888421549729296107110736954211592266491034539643193460633373617570174266015594864877567328746030715268166807497358575609211097999380549128423426)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [696981373615926277934134157719443315626506,27894305440766277947916,270827277899188073379009038,304677200848459262921937424,37339615071770257265170,522716255105494647189502198917861308764695,22473206980309387091223429402202654,75534425230103487293947617273258435862036447604095924597559851,308304126367774272855937623,113022505560,6302292198806983853083158612566991551201510015789468914276,27747218134252147839590,3783299521305122794240196153959,3783298312084155274431668621932,680645826567454980598539776853850388828782,308303240906006947791934063,2466236504464184582819367490161,470287788290532664729211520,105505985153,1938474340153056681989179226570437772317315,3644777174263631533926868587142,470277161668759962972721799,67797605706495997883648211980384342672,680625883360314897316262491129409117262514,301055294375075096216507349,2119602415493499181973710771158,3119739471842978618173023196121,299846663739403247293076442,855683116927736274629962656939991775831081579328268655428778215883263523858758502978528147215543445885921,127825672077495052108858656417940524005362018519333224351243935917778702946815642324571135]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 15241182551894132179892062501169398456204205601278662593878427780399282699425872218330490715484165707339709305351560127034505043384211086733099349454301083352239541508695644116122655696942175943493951256352229121370657180780483557380618775960788659448623559023802692680601453037628405348469617951556968502627675451246402495361644485382035032319172765350912576404624404821189928404404744774878559588941513973157642116690269456895075317175260309620023179484233263480825174915885665669119551336408828814340625437679298795904217403976037359994911542020562130240362318248952242000590545262301503503909700134755827310638933424136045805587974714867079315438321098591816692702770588473481034103628153349059570276313905126067923404823126622464178072492941254494978018464255123195208524190068902507850532545104976794024116061802952596635313842103962166630310470434237059909818632688321552683799916933794023458904054106013215671866500521431783790201577487076605394861460214306924897965357482053905657211063765463716530752826665966150761179215063936578335256683167651123092491035049995583379737907450567611850891884235932834386092017082681328158756131047890023848913498057391422273255567747831177010523102320028501819230028243103293008377893650959277351039816160461643344949699134586283910700559395565363539100988531214870302122253557044676038008334990483549732858353561237578519959426154425051193888640631322056709717239536182567431516933969693254925926057445305093549450840559652043722515377919525725772555725309412156748107042975405225961079890456382282718240326439208546642440768308338818519393974158016422993639068911585321010834574024974284182198740293704591835980354660508908164017692657382327560832232465326390661278364632569740420984102882149048382844410193107293678314291854726553780385406277201220338488035436138147017358642736357755601214590144617561212964561327244738619745607901508131558193794170396631434588928609206341004010777187844896911550050784491869694850684256455616834738359080240812894275572356775078234390576516243985316691961399966137631675751060304371809930102204598213341067141948634839271067901133455646084719553917223489727572306554247902409982088359436122823959930179899152275820289712659608532842631776147268090021169968861581409899168804670321394458804921747397029387534625225244405607891102716006273625111552758543198817777793884793618639044527124618661799847652984634928782223642133071129732080136801371834042700352533301449224155686944411052309553846257506163718160719605446391427564244319474705659405179635454024124505386870789983351627461465983215555149690568008025663891421531077706609666245415986466131303841452785944003409031712104687071677073369942209952284079722147686757366401032057100097397669922791596663626787802729158097489956218930848063624300263369140812046315973902871810551974041862554393566064304715774003552712863048042815844201120762693310)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2139382857244862184151906391049,102283777034,680645826161727554313344698854611398824972,233350725533615477018629336,81753850605307540441347916236635575514,696981374102704108421036125896660724356323,105505789156,3723877189608053071708579173606,422939670058043742998144739612882091186536286192141186031759562063,102823269712,461828407236833154376340817,111948764498,94768895315,301056475002715806500066645,422939670229692228522306048793152822664171152285834130365897676254,17931551794038570250519267783644648,422939670058043742998144739634150144905942343254197002991707788777,1867697475783114968457033656373245222340858990220071565468202457732286722901939691,490102738343719688729432180577781934575446497497689805015859675868369764851494689935611150468964220082238777230235135]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 598493983121017446653400858695461087953354564611287921460879994011328681683053732752841520823111340950307099577977535782239411220015564173068943289660074676448842356244982633749435965913761622138115046300077283656088859697109956596283032441444021715812902392088853261626766447622774139231612870228660298012721280325663472407763161686862724937728559642556584017991310276689433329836417251542237082530045326503796547745218621172160000994680460770984171934947367413037441057020454450422852926474629404845741233892394949525269640728114512034735151486684345257061899293195496646499457936549076476777562690350080338908558342087746959200598454881944929152950806943536349114081405027044025554544652626015289906046816452558183091133985079228271839089994061814196354741568814153806748726804306196637780781939056547168106481425775717758631059638073964997872751600413173201027724013825826726050553594664414741573202963084089910248334883260699715439746009603987454321107301459966037230638556755715713471216086818184042900603406708843291091740692824688697045092024289154282958338419823474233928179996034722043486998393274205977973033286322609741790023287461535544273674598488178052103825725099891330784982159461987603048228948180568098833222728220703154147407528550259585384115268744938393922947387011767788875876162076778881165130693335006642197737353869201624736738734393691839221771452439386143315587058392138663165623925116155596713386428446438988034083678492525095586128876776310210261403813726736505343471997317219519874932691366117411175608531607362263600068066417369707966406986208650086357697022197811412023138276500086037931093235531267372846551027186604959470560159418696194938707836335450684372425939676781278535995208016802385216377001264330515816751119895197681492286919807250171702902934561534710271666137767681261467997443123506035087250876484145232653629472707620302917554913061340873789180764007651597901994559752506159536437746268268629058993846107974505560478309569774510725452974017727310424947878917581923961011536167710977553302708734566328009745625984001179239831432909425494667073452491228272612154388429934286009768077666472666879225715654340800082065747670267957594074375983120123769858618283826681096618396534028757032376773813165998195342563344176703433243423658697077014728906725721520919995751558356594045101747837743255226046766774713645424833191044330995349411474654474876350639655577665184894930455176001160652810942846954965715644437637729110778386918530271672333328396855910883550128831165720574104363720411776317959103502100243933004554170674833704615029070378755428499884941777329600260611563489621732774357290750872075372770408409578077088612382926636158740832816664630649952781185816472102782156370060958871929723375844747031219836671736298147330243541608511324204)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [51628377692632292846453215284775645896793980248064108817454656,3050424501049752422387882792513,102286005827,111950075460,102284039749,3773381483992414502928971339334,3525801946881099906468214347335,25475964356764217491936660864538185,3525797111177821447951515522634,102820714060,3723878399419406515654096590503,1881880445346907620353327535853,105238109825016755720966204099212707447444544689906,101211346756,3464721777115494342640801707088399181302317760161866864895196530120523,3179184781248341435960600041360,46773449806549502104435078530350984275945695025043,51628966284660985566725286672994331766563070175062887298930590,2079960525695456527984223688666,2525695103050705262467712063452,696982703330274003277621201394617241901031,51628377692632292846453223264118972888604945074000131751581674,34536232493505190303724,297430878405763610013013997,3050428136091370625695795517422,2466237713242430244858865784815,3478242895093896119651084725012335439566286374507239061702614932658175]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1710275257563977600456383088749013082886932900124913048939164446484004559403982290616505865144724242912434101166448658277855999592160294786559147591625091207283310390698291154483260041199487766745611085047944246443955957483885850331596623163623003774207446878563787417024054165145321994015250186215473799683667753898672988623009105661694358518548670507709433966402899291298139409792020568841306728416692983450929308270995609785433419554564268125940092080379789551838491091899029295126143534661455011866592981783221255967312503713019564639127335433123254858049059078147456688758174083585800309289397954012710058234904079585133745892834107229252732009722795072615984339400933251105353284654623296474386842113758874322162679587879110629251513533461959744757868286551078588760125563009849099885665578575864806507291954608980891049713026793402148019103063371009232549724175454928952810543527862843975927436658162567962819744597968479023274051519436556674280835838885392649820554391300602591232359472737260039706720714932949196833775108588678068076188321131211529300447414473689482168606643205829838718851499457852403307486074111176365813364977844208493782442845328989538674491104124054638258067822850189216341306464112061280093856008032179907872599155568189472763825104577327012165200113863408674266719930111416846318820422468966460764376689350790162429975174010548231633674492400636610575932187126323949728400853304010349105864672455893778041394860863895111426969724653635964868903666762887508999361125563277347178987410183647350893128269691744430829877302767417021582590877526844797972797927355639624351900716347468127774855725814723420828741652416729207626314991200453769982841239577407175035317196522737342293814386527673444570877161731199920707521699808862909444676402796589342451151973061092814510449323829279856534755608541140135062763548224225895367130100480976166705690152246022507406814225788289813957416101036081542043580468397818273529838210250529443863244539253861451574948359590033733005731713556407915625083354561346830606986698448851904124932943600023115027153350510519596518136958819038446061229004886018851123850781340106708784706911456637885552946246215205150286396664806866131131296424504341888303079309208739634286599379456979534002627288154279852858888573838330740343932976924194114123843479434912265028917814061491471612013432844190120635952579027171840513481667578264854133734516173512877662668936734709218502399709315457958068740378049395337199678505483211031972490579908844113229665409659595294417318869618348302506430276720270123714979583761812212772607338780526250796083253180101320840860285258631311727738249836719826575184707825366111992841318115131755484961144781278434820089519908004065818143761302698872938978437326684739399530493181267515420608623666384146807421695480971292923458550761292)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3169281252668854067275066939409,2436495720376259463441191573564,2466273982050450724810612578365,6302292198807652935358058506392805059740098224261903587477,308303240906033336071002262,37634654943360616011928,26043228021892487421968038046603423,37192671561568915331233,3050406367162458202950262495395,37193104116044647143592,36602664210315653421226,25475914766626949163754738743679148,3654553756333927461526159759534,29856974740725743986936139547646127,696982703330798953933988280747377106000052,301058836456188620449814712,24989077542822864908519858592585913,70456386216624323759461067773664434365,111946930366,372358007887384040822151360,43204940494870398008804077117526120642,2198811232685478125122112395459,115170384068,461828554846790351815907526,3367340786149004507199608330439,59818018515166774244110451217749121227,116242421965,30506011840789780536677421177149647,479948568225676996370372817,479958604479581744309410004,70457359891139638563532955323616925911,110873778392,696975387951878086046353748768250269407449,3733781910583005487027845077210,696982703006230821012279327862065770961115,3773381483992360453135567296732,2179031998088632935745348999389,30830530399284500837764636974946529,308312981777792938081491170,461828407164757958756636904,1257893376615039338133994248429,3783299521304960605267365435631,114097166577,3733780710070000138491606800626,37635771961429442107636,2436488466673677722497690835190,3723878398533908688737902827768,116242880761,295006385145928715806054651,1911606725867618993227567110396,30830530399284500837764638585559293,3733780710070000138483015850238,3109858930269051490465220040960,3763492480676610742045980367105,28558900509164714133691705498048771,2416716485631858351272060950789,2436495720376259463445486868742,115169990919,379621450313938518376618248,28558900509164714133691707108661513,30506011840789780536692826153064714,2436488466673677724694029637899,3783299521305122734857977960716,102821304589,696979375635865440794415236090395400509711,2080014525801965732134944946546010033035537,31289353326164871649554,32027223089113253714195,2292419178002394448254877134422637060823321,213351479155282403686396023352931916059,3109780340941191465814249511196,30506011840789780536712618435156253,25962752096817538850997489246411039,111947454752,3179160593728676871368181160226,3763492480381408776077034002723,36749337333016075901222,27747218134218052376873,257527470516024240295745834,3050424501787622185336264857899,2476177510334501825987165657388,305885979580639835958941997,305885979562621034839185710,114094020911,113020541232,110873254193,295005647186089369313843506,28558900526089675536221329599469875,251480184924657298249783604,461828554846790343225612597,2416716485041508486718147041590,29856974723799011120428926998321464,24583548243775866126092999677253951,2436488466673677744486849550656,372366714822651027402135873,2466199027616526871086307973443,5397335743342004957008384139956039195459459396,305893801864919384413313351,307104349844871064906373449,34831632655246777522507,25475944477188039748974511996180812,3050424501049698372594478258510,3773395996563080669823899801935,696981373615926283982748220930853237168464,111949289809,2466271563903663596975080741202,156867484428278604078075700368811661654,252695751842387430690396504,680645824944624516937202231289189549873505,489630011036498777707059555,3723878399124258614864468777318,32470161148251430590824,696973397761173752458366480077895551162731,1377629194593440915545604265296652741777783,454574999821002989960436090,29856974723800339718409370964760955,379620269776376397172644220,1747775316915505365225059051482657567086979,37192743583977506773383,3783299521304906568672933288328,85080896283817780883480220993607145865,696981374102783361978372380764608531012057,29938104371886057809117016161917428,85080734054267234404707669726008056317,422942684096836461667854291466316994444180868235600510322570566143]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 355127843271874375573110168218255705011349285760288914251675584560369029509773378344847852532112285643018379854016813685038251121213735174292829842639331249772387592093756749549779974028083387907527564539766571708537220060724874033917564268198093803119722740263026755103836191034853269329587176414289747061941151549282976699633149370593750329652850555747376103227527736418218113794363390423905698496844857408388126518425185899209523826376958300337445482447305989919935080505587453991128437899092929628739487584468314448215772003971188507799228904010340998332749139986996557039347416223497984070849155387987576707253926983814909721286216202631785033658888344101393587696912562256542497750152741553891268637759739315063853547419663834420288975208445021020583992760794426397415347306492719318505006105898066132196181015167503663387932809524905137755687416010206845922400976601176883611469908335020097893242605365749679772899261131471232961001935139242713656307438724202242019513435688108166165197085186181054865664619673060266169151822086964575254346985175696317413403712920390477982866415657968467585811620978990635248664137704658001919345783253340302578000843226730082392489703933104083716891685824602520810872932726472287764935627708945773757050912668299351756991553972325207221146417166054001768393722106532622085333067863127029662930739915887456980732379315082950214147194086614994905714324921799133251383202320554149365441328483281330851555509332347357010722121428519255152880638357888885161894897254259903198726248930137176681326936124793708286101256547169641206532659273170488915300385814570512677512392623519092646679325765521580937065901999576550252779931619384403433129683524272740007687348634119530880697907096250809754539021297092692774430894201836479100249156031881776415716930829012192638815559307660796561052113918588356371196707123027264453855346524928438010549548850193572639025338405522399926988261699605652789177942648929333520796550046114583797440648415685071232406459480885106508597676082456543565091219812439308064984090721384520031410000901312377323155861872079585221582473757666745580340541577310412051677270382930105166731286982983540283447059757005729684431911344271003732304307401492944610285694634060494857437746630801277967253227827494321996272131881229644250182222446597094583388509749952484570879042177320712588260921527106116695766474393039743277399886096088894154254644742290741358435492170258445695383930083159242932184867899731436259865394629801924995491153344731055243115377164644480201784778230519059560024821111270236501732145111894285756071888450931895490659443459074931890623835799336331042554261832105526384327549072828547441043627120617832761192809725901982672482491748724785650585164831992071487753710892899016915944399605604311622531267613262665577483203739859441269933847025297835678229446032073537112037733322062949315720481321823229151997877757145312514291957792587625540907144961721181693980920435190363532592438896626672322321264931826683034829467338224643357898924700900286438644577140432797221011201332065869136989063401438114674234905878100819746343129850535785664353412778100743293930384438680643324353745247386463068468287631859537452056625405864738346681695660717898382291552652919157831837497602352860980199016604896330744891616280848)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [93912141174407721942123918050275994922148464695811,2436495720376259463439580764676,19959772940113096557003625862896134,297423793991242611088890375,29856974733472189105270564448541192,36601258895891119217162,383168100815253521239532163320635263188547134939372044,83086161844304760257265753474571835919,168831428945055554463993205817366288916,16772098722737419833344466591986353492928371221,32321614270791040506391,3763492480381300700669818608157,25962752021863695313034906650057246,25962752079892577412450068075026975,37191554706249824999969,3773395996563116707419159271970,32026394321216353147428,165508845783011474051887919428822178341,25962752021863695313034906650319398,37486702611429177891368,470287197922664710911760938,3763492480381246595901639006763,459410703171527897864084013,276872350151616307126082097,295012731564574974148909619,304684728561435151883967028,276872497779647279658539575,1911609144309572045044376443450,2466254643221563339705142221371,2515764992124405331381382814269,2515784337298990773601278630462,2515784337298990650455976319551,301058983453581488350829121,278084522940468074709785154,2377115705658155273129506904643,2218658173032152630233998301764,2466258271770738309985568299590,2515764992124405432539136924231,2278072040624234737382498507336,391706724409732243803740745,2466254643222374020623417743947,3763492480381408751883483224653,32174472690159508331087,33945143970446965807696,27451890065298370402897,34535655962384952007250,29517817271173190392403,31583672463447323908692,29517817253581004347989,30108185121534821669462,340930363327552033328274007,442485446296811935570008664,319167042423477278177630809,324003335781555780356020826,355439244482743809678219867,305885389230775280165755486,406213243949297436000262751,372364058473490014717516384,379621450313938522672110177,257528946796054668970465890,297422908529495076428683875,297423793973223807016082021,2971186666981249111185874328166,3723878398533908715125376588391,3763492480381408787059264887400,3723878398533908730530352503401,3109856503562975099229216086634,236630168396478300677392952305434892907,454574852247050402700892781,493256788495342665231178350,493257378863210619048630895,4278468280955347790035913349744,4090296556919147956344774662770,4090301396164705704361229621876,4209114615680069486109910997622,4209126711137056274081923865208,4209143638755366494641562393210,115168221819,4248752881947676631531862563453,4129915476241102157048018442879,113023031936,104430279297,105503955586,475123491568991181428038276,109798791813,109798922886,109798988423,282920816586794549789334152,282920816586794547641850505,282920816586794543883754122,282920816586794551936817803,282920816586794546031237772,282920816586794546568108685,2317687329479237153246808382095,30255578934535570725520,34682797512225863113361,4863988756925356692,25680894517037350787735,24795270626727871912602,25680894486251025210013,32470161148247404026527,1198451700629332496592531135139,2505892906980683546669371759268,4169536812676645655879899421349,295012731564541987458783912,1723415658132555312354313902769,24795342688717003561657,3819512132756708165,2416735833167861145145346497350,2525695107773648276458404780877,2416739461273719756116578147150,3733781919733761615448401386321,26043881732822558899625518589287250,20447046011897116604632826269277012,308312981777792936201657173,3763492480381300689674971224921,3763566225299181187015313824603,37192960029468036307835,286545674791597047582169981,167502525477800362327216208234809531281,155537688445777277236064237862169877395,25962752021863400147115333083208596,460619628919076135833967509,85080896313483610685307660605618068402,2416739461273719753907621895093,229723062631075843718978486,1881891329073773311748234582967,2129510768264001333967905725373,308313128739137215874210751,3367435082362862384083322411968,93181881081063554290827707442245327424675772636098,2436525944407211570107343936451,2060145019929785945975989377988,11151717557364347468128461730913900002324782022,85080896313483610685307660605617281993,51628966326580873483621032352872315278577798308175362221415370,85080896313483610685307660606423374795,411048357058066173695499213,696981374102783355927101626065837685742547,17850659869129268600298579256679380,51628721100354108145615703314981292746654970071270896830782421,422942483327675619916853739186359730249424753067958364061786446823,218840368692951995351571433,257527913490109977001729003,42076065573200877534006096067038091524073006092429463054573520170205322239]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2209155612255760626412692307357288416543383535274609186276614485587418807061949531651860103993209233684932749345845109750197208357658762755320793607560210553797400357667393200977397308280003414524371022059651044772683927998302275135059680250744955850397278548279865671195205447045386507243236392206569499572903896786500886862563161175033103368849633271348889068040583833649397033196696677767272738565641615027086332182847788782168770981984879930105355358910859399821279533439783424407408018897315224365603329314265183425477062247608139904901822553094521890574223329522058056934671883473009312385885073798657739150569203124982238555613586373756523276041922472817274059739249117563486817716749156652349978833807108366035448258272630316619794946237945814584342423929832504832792843270203585296141279140130946839094879316363989492698065300831950977744137915320189099230986862985542416434407894900247353380439554581213847501614973737996432674164711430469806976943343325142630857990686674861577468509452218773720749939174102358292680216313121623531114901251865147655180536243428926394529384033901499051063859289671394938443196223006014682496982694126618565124954050306691159444644932733123923576851522948756408528396966053860940197962433833102092987643965860073395183543460395862060455228299343353765250706965666398846717838226710504958923156259531001245374683632240246517491197475678960160240078402319235566604306809792679296823807696158711650414578993308599899471836130823958191867832962352063701106828418603563856329736753797473323618179449016221738772743363599006004481766694451863666832478211289759499737382745419822324633799602936669740478899778836462381578454670042334785850571704851158093606447131375184779019203805075966940085286138465986406211520438396986492880504442375080082526863453550699160342416101186788704565861216696415667442989826063521121923906396157596706614625357235132048394013160309535994157784172320696653006842450797568550222881267214267611548734821219757976977328226820988955784462600749501187626353802213126584190557488167994090384161609287431887214221284793869085902938227117134569776182487941732031588398953370412568534103025763415224118420416143303488595366520170093872671921915626582890868957330105679076107260025471642219814236885338771541384260614533044215386861953464906251237307457942700170555335489650405830457925689817475877608439386714433052573527790065658719780566052350581423706918533148454700832952674839864662835096777418497632986770607272552496350129270166997621665568356254416813252356037057414976084859576952797896536673352618025121033870977062019369738862723825642071989522441142090133366587927030828037849148976638530895511900240342233056043958179874154840123495966945198462946190187852082674795041966054780994408950966279235503350817797931566053097356346667539977950788007004246665321020753429242626523136818939245560670494752261004277096278526031704243439078268642054186495362278441507196519743956936912933884699669944259962054800004696855725477591915140539414670984855867826552081220164330353953015997985435355047090075072952469601638467018942151734921883702487512982059335946756579966887264735440406557783970209024383940106984970813035037016885183055323990897407674490255229690988143982919591783304819160452642278741847027718992164400461663931432080525171799319210602808937743506542379731610905772939651665779790620328793589894577876818645730930588342947918943346379992960904901641779125935462675181090538648664065978374125462431366564520878744895242328)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [6302334118695569831103738384376317074468231336736826072086,203121971115918910366686236,279289906678997778231401508,299846662153940440689712167,2218658173474874488003027541032,36601637270827585772592,36306615475246240865330,275659880251032605258062899,10304672454428764718536550725426228,10304672454427731070294098092792885,305890702469599640033041462,3109858921414632362678089489463,26043881727984345999176293940337725,2832520458062155433599218326591,26043881727981984815934859117730896,1125473186273193690495435806302118689965776031868656724,696981374021574484514277365536343177829461,2218658173031323945910450527322,2139420334093258523610740038747,158193547872934926567921933926792436828,37045314008291889781854,295012731672674566862412895,32911838036754411625568,25475914766627096899847911732517985,295010370201160965587344482,299849025210844260129283174,1350403942564537833399225782042702287707239,164844069486232948137899918192171687019,298634195532335740548815983,34831632655242214120561,2278072040772331140514298731634,295010370201167567220513914,25962752060549764262578405214035070,696981374102832883206426034821534257519743,3109856503562993133419739552898,27156489905753658498181,295009779833293012843764871,2139403405589468602703200558219,259947093583189105867267216,29856974740725743986936139279146129,2357324384901914691888170343571,3050424501049752422387882269844,3109856503120091105275994414229,2129514395926921905593511451798,4209143638755366494642367700119,29856964820279730287453196325002393,11329998275099413043622835685104440811803909276,34093618750726335110302,167500902667128020416826783050263829667,461828407020607583086943396,3050424501049698372593137065127,2218658173032098587038469856424,3050424501049698372587767831721,388084079850297963568536750,85080734083981415483268999769270230196,3423140386208718006,85080571794990405781694210867874372795,2466267943767591037377671601341,261155133526676654541413567,222466703393909317098970305,233349840089919731243097282,67798741600669224645452894423341997253,257528946742000473762340039,2227012519653604516969650643044061765901512,299847253152285948957170889,85080895838114635599865756829499792587,36749391391605303516365,2515764992124333273786539580622,305894981537693609132596431,305895129976429699126926544,1663987281658921707677504773330,305885979526585640750292179,44214974365898902536844484252674918008472383724757,34805872769613743367238627814481110,3050387024349290319090063023321,203121970107112593835695322,262366568391698090033552604,36306507388855183973598,3819512132757789919,20203587744205210467511671060602082,25962742176372263129407868882033892,305893211515041625350085862,5665004573425161177170812983153790784528588012,188755243625473333767035448267299757293,34979170576848733150446,37487819605291029798134,302267762492004611255803127,85080490189924980418096507144166087930,282916093842033505268505855,2387036154918913922263687666953,257528356446190115056557322,16414045439516299805913073099222574590314290447,3723878398533872664338930375953,67797524626382444011397843746247810323,2416692306525116194132773707030,274495480114227357747361977199469600023,27585225986602111447124855753579801,3179184781248305345582339824925,478752777568851908727479583,2069166696128345225447508863867476994956578,2139403405589468602703200951588,90989450219101622767189114682154341345686369606952,13630789516704225927292148277976362,34481304688683962324103680413310253,28189921856644709293358,25475914801685945668672159140977967,253908023169185270478725872963636600113,3723878398533818590357076352312,37634835091749663350078,251485055405562098671295807,33797822254624552361297,276871759909884328860097874,295005647150023189973278036,162184396411408589521477366148541586774,10142403264407387631154403240320346,310731128745110952420089179,85080734083975374691255843334925360476,247857539806734889492553054,37192960029470452227424,35422018535405181607266,37192671700111676972395,299846662153929443692813676,37488324131611509562740,232138551969911445382241653,3549205980934086006,221259843753699925671812471,33649113238778796219768,37340443892473248226681,31436639006588096060796,1663987280330666062377869647229,47815762257045511871870,459410703171512495842434431,276876482798848542256012672,20041358196073042928672510986952065,459410555597586292834475394,459410703171527889005485445,513811036672437910421020038,454574999820965605759786375,1267801730861713414372449492361,1238086335987229865071686884746,2505894113692605527712733601168,2990941722028486155076035452306,1267792054142494204109090364821,10304553583165017636569135665094038,10142324032618538864017868066004375,10304702164991478743359784409111960,10385831800987052239343518724791705,10142205168611741242949953351458202,85080896363065285472934564519535353243,83085512698250258351621328679371316636,11463938880508502269018927886364352713759923613,59819560017913150879960194246011723168,249922448552422045979533735536020299169,83085512351595613066579389929799949730,2047375332365407684828060050250197219024291,1023691663359497750948041213714282748485028,128617809089700860333219428829049656055407378111916,305890702577699229794442669,10884048715314325628355752232313456145353416113,1383067065512405376094352912977562283810227,28042347963452552650165,281713808976379604833344951,279289906552890390252821944,1274163412085565954763347884287455269232059,24340129601038615233457584094715325,1677063049808832362911214730312141564550590,430393531643407235837730241,25962752021863695295038106232692162,274453169950472785764130244,296213834703536110908841414,1328615239042711351138387875717699641548233,1822466577016127052733388955082,2079954478262417324638456094155,253901135869125508853243341,2525695107773648283055474548174,308304569071606643158719951,680641838234351290371258073467804696747472,268410017024282097609383379,37340209683300512243157,11374665109683054191172297397666924577105911254,285340734711847580704873943,2377115707429132776198171270616,1306833179064121069555352740368888683044315,308308849382854663074553308,3763488852275622205095306239453,2030464684493664487332731297247,3763488851832612035582506212833,3763492480381246611295070232034,3763488851832612105955277446627,2436525943521749829174854393316,276871169560024181851692517,165508034357877941549331317120837098982,263573280728146656814145000,142243623358559037671174720148808670699,17201464286141474253042658635292140,2525631029834655677144770387438,163513705120849009428325977458597371375,3050424501787622185336264334833,37488251812312496774643,307100217071619417765322228,299841940706286436114243062,33059411971728812842491,28558900518836120726630953609338364,1355837825962051556914609976451709145456125,210377887072750523273977342,24502408684908899884795727566806527]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 143273081459011380274789089551751157788170155495622840832514320472362434285063397379317836072473814332062624769227501314321567655398334848826114197509170714364863531707718270437624933765957613243893597095736328149483454630124185261204566634452766896829578448684216105907307334744495656808353152506692641676739844291669746515398885383379388055341010075294838167441255084289486521723571712782650683266915385284853331663610910183497166623421807594085461750345894650220542158854312795150333868347343893862604440345570649060998775801961056685452389405664382336578251059072369208080135243262512563556185513646934777857061455823000579654727368476036534620619012443630985629777911130832353442961052129712946029419623689285405057018387337592949833576706916488874788272981621380532492827317521503302545817005784649242137816370533757852710346562360553138118153812257572146321839758670698877484879265563684671132745087685112942011666088188869530087291942688949607276283235717860296366983818478558828493436816949397109788452931095107233028387789800152457888013109958962143292589911245591964347434439955912748952091837059350609054440691472858210281966868591288485738259660844218454117606341081233188909542273923399824900303649185461377711174695113251276145197017496240082734280758704542317446045917291450572066396644355902808217331556474953623363535424437382211876919996412984247769539761450792236652992962026676095704530965813746494185827224096912116770027578044721816923652403131551183626615234863178195528315618701613659771472531009491047106177096602290263308321492934234708302284896471707398602342716901885974630549009492342213082121042075587643204834549025794530340644975723896746347245868953784752562198452486441857391898974375566988986211242623691391390388933057678136104987524542253970414276240113989133374030056835710449830804431560766936806761594789041019538950617466089611921664491821977775001582641377116867556462116814133185829684503263150282905867737758784194541291873293657566475004743990413959880109416976761025300196875587619211085250777481752706334356401834179512115888172837986492381884033644571862020206470625376241496742622331982938018451402908401304352781830111998912805711025207165951876624569556112121778359540921597592294188110810001046865261977363749171468434190408213086825137941893293660873388615913587215253464003852568197806656324488136781941620593222871440798475523367198795056858480780487099628910700765946675401463687244628970336225157238545239159846940695969586120061884505590728617164750294708564893357746730979136581336258184026893700031924630567755219766681055589063396648457456942503254271212925900289691045703265871280163780320939854301987681383363436787023561760728718187806198689474470370174997275425883327901203045140828007639382118857875054123531048595460759825316724291250058347789324612399341383020767326801700418695928088292886821301848755558838760876160837108676505186647823418488448211211889463420436938098664521870565288271317495034284457831032554378788149930312793539179178421322355117866927422588210103384074741178367900375101335891668218377546129235868247305976558957630925634290319213593988787679911331176017638877016869212638927184080254028604095679953947538680610327397653162817770288885089003396541594321347978607429577164489674038320281828269908208887405048371633551735763722118882966035514797231060932788686434242049406906093934029743455653533262426369095638831846695037067036924846048240711518492718043282888068235056124088231935801801636682826100311015145338424976340127297818004677776535433709983990390775405342956544576594400631500242189366963768375556813399424443489444180803642767921330856088969774513045123687921147302528507163179078293594673707889022853938780100097976463475528669237197350608767777860926462991110573020008235425125358705225410336553621490057975456543172781)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3773394791769709966293831425544,461842574390338157274930703,165508845664166816708965218421824560657,10385851605610567035968202602880531,1023691663359497749737934586297354733592093,3763492480380958365525756190238,305895130102515090966093346,459410260377623521054334500,11107110618461406980922776284980715780295630375,20284846164652564932834603175616042,31073909396492041102154636983475755,17039707665120274088873382851348301961787219503,299838398426794626219515441,36602375751210209680946,301050571432061099081244211,301049538324314381729177140,3723878398533872686337485446711,3109815400085126236027799543352,29856974723799454220597860818656844,1812555803146926324958976581197,3783299521305122741461758975567,295010370147117773816503894,9219996070721983798225603072662782355120187185826428493399,19797969284462789789188843414658648,305892768649057673128713817,2198811232685460106325556403802,1257893375287558382342231793244,233349692191672781339008607,2436499347153718307328715693664,914746799889189085788320324952079732973159,3852672507697369305907833478760,3971514751468765812298149404265,3921997159638240410497545674346,3852672517438259115103194717803,3892286598695391283899966692972,4050742913983030149891693354605,3931900670211633643501377429102,18243686595566799392792119281109381603924319855,914749458669699214114196137807873013063280,1053652073079071069447459431092361664375051979073986163,914749459643373729428114477731924622384756,3921997162146781427337320996469,914746799808108972233562450759506815229558,144702667878493523829621409628265713039268536819319,295009779797226828402892409,7493741914255329007830958923515170754182454909,430406665797251917004545662,7493709241166497477164406695743588637710950018,232135009762719116714548867,253900693147267739824004742,2139382853850607218198875577991,37487819466750417215113,297429254335577019732663947,2466273990020326920764349259404,7493741922231670577825182400027466163068018317,32210130306090624194549959415242386,2109665039205212408040506629788,2218658173474928531198555987615,1285058431381535286321715261055730434973344,10142324030199653918863712181591726,914734833104827846384630898353179348573872,308312833789489389597859508,37635645818847963881141,20852842771290977060072776491048632,25962752060549764262578406019604153,3763492480381408787072150281914,299840169602647393511415485,1034570063735885040519894489866705799749314,1742361375101885261485782379924036588150471,20203191565916973827344874234715861,36749301304219057397462,20203191565915940755633550971379435,3050424501049752415786249101036,297422908529473087269969650,31436548934595548847860,259945322245334287285591797,6228816243121226863909629223116287410403103902066188361468,760343313363815762209862127097408998960248588409773823,1663990909469398235086463442688,1355806588373983868078873846835461120859910,4107678717906165512,11107083394542581475485917338986481749727649558,2436488466673497512512098410264,31436548886215157980955,1862084288445315304944275398431,3763492480381156550302202994465,257528356446190115055902498,297423793973223808626892579,301053965632928879660015399,84045845298562189888819130682570909738448865992490,233350430385732287898361645,37635303532075701673776,31436512846421143691057,232140323704228159727869747,37340155633507915407156,37339507038180726316853,299840169602456078488182582,37339687186570310459191,299841940706286436114243384,28485033816619727232825,28485069849815329578810,299841940490078469628370747,308307963849053923833487164,259946208121448173377920829,17363723554511601278219570327592766,454574852247034997724979007,1257880076069948437562737532736,1257898213499882300444222693185,1257898212318317783456016441156,155537525889351312689712738602470088517,162184477422205975480760238734799281990,3169263123504034425896656478023,15659832768614491373715712181018440,1881891329073755308344841183049,10385802025136883935279261779664714,10385831787685474004658636735684427,1399406600569848070265815528556756437573452,7302192384999163925776390898786125,10142413171556249846133802480869198,10385851542738455350496855082737487,20203696703488673520364641367891792,257528356446190115056688977,7493741915585124831840895984172037572926545746,83086648671663730686843616574586756947,691528878591938620259518656872487829774164,2466261898843615275038140538710,1257898212762012445133373874008,10142324030199653918879105344380762,164844069010805937675897599639363526491,2466237717670549623838492696413,77467972860644099158975226086722536908492767502174,10884026937243897532069148304969246812118622050,10705577402894659084896797758756486894868242276,914738824439837111184107400937478769811304,10705648194920556672152526915038904631705214825,301058835699517911549026154,286550102550648480237821803,2476177510334555939558418128748,308312391463996776758845293,169496691514600754814918196137550946158,34156845569445014835367112732188528,3464762926782958635905433142473213243894232542462625012066790917021557,1862080658273259230326254083962,1267801731894731082500184088444,169491985906422890026094479427348209535,301051014171944261736046465,36602375751213432479618,7493665687683042392767060768374501249753751427,696981374102704114470388257062384223166342,233957758542908038501125959753068191626,3109852884902137712962876284811,696982702600533162113296851814684260573069,17769500489930573759258854502375311,164844231250270890557362369942523748242,3723878398533872721526152503188,6302385010741280288253901499377368755073244036960835870634,6302331123711510787962263282586396589340109651230936276990,2436553755900015486634059866111]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 4416849228551634311191539603509360319268974826857176786860563535343742131165758324337746020977803727703257484951937954465354096808353692618317700710052798531816520817584323934431471543372125277328203354026830773258650165532982879696275638729169060965603628693277600565463409351108127544136377129525775856496916903321906943479713305915044840336342671015829140196831753369194463096854912023659846584656568810402214218008687030649929112458946622805233374931248225656625306738583610443740429985772837845659789738133766489855521644291912904352846110141816434200846157642691383852191732532705239808718440046605505630130947372545655211922679601651928254520734388875976699656793576160225493463005142094348909059050077630196420016654135118767482504970984899191685474541912930560122245491692432289283988992820909104098132772016788948833332903193887912143116282166814774475680763714404178866100066749703988613672525816796986354992231964308970393643243665278638744451268810624926758313260622593289181670932590365900903958018913387663174145570907484155313492293141682871163625270618277107970953876682260421546684747011847400790174394584328847671103760495953141665213962912524680361389787958679215556474625008006740231967042177937834937135009670917836129476908875408666740020756147815687851379140541207374170457457776637106672580340689178021275643567941621859930977014597747586015338265157271951806550301198815973709042812885837961308253058784099123908376923524653287824031737074448034673454863943552370529501296375907139847070757600171388798116456782510913818609947838684174654114273471062528358878532961297721934742672461475574094294930239964122749685674950737496637349348591061419094970325105660685709525205140068506683881039323253633722666693610476013835314944037172882667995601664706968931591109626548988859014017753803785531894729030187588559309381426201082501054897134145641708480916682849110418704010432087835540272751363604516795628866210379818952511087081146578115255429897099863030646496984178655367465026097754477008764646494440749478731664992243353237055208370331140244833326926179130755421815385575211084990591986028438015154743818073950730239768943564851043449539426640836614069767637163354390407630198506319410231720522526814756222658996468779207474447975337837839964778061260128252193167264548007781649962402167509485126674980139850771266140640363195051774306874288107126042258402190789438677607820939525636902494580233810702039561236642390113731973897148187729662525495897117026703065111997770226899213739479559637734131700679379780994174390310679411987941798241767410928313803140815040517206029165740682465295331192837493583103903019890577781379788032281446935558197612787643371436958089422394813488135343814844529678696162259121932414004065020425391869595618358035514146216394976575866691864954512031366420176239215427015096470469918028041872422408761776770600650604043598759961235545157609799852176554907662356244453473876020532586322951980596487886627020366952554500886414494164246707404108197835455413572841393128615660416416209005672155594665953072766590246715290395819086149400207457099062052033713107986628455114963878069898840223037886893476489033189333772048076104519770957057705030858468451953464157307369299817926674428249350283972672729889609150970237285969263035941944891178595908738346881106562109805559089557869487959068455830396075044507501391063319232211763756803462181408864989113257705159865819809800616491825255244665316379130565464976850575124104259436265417748093866084379700360668716214049690287388209188411539024270693121147691503208601120086)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [40640839380120407524315226221478899768916679332723036045910321855325577227,3464730006044351764340048021479007886287932367328186451110266771087420,276871759909884330202275997,10385851615281973592885236000530590,2515784337299044693651504767135,276875449258699078823485622,1911601890016730553324172910794,259947093583189105867464907,276870726603950640061489356,276870726603950640061489462,6302331123711644674107204215907703479230447134700127658297,93912720993790860404552813284012276869093257388346,2416686261896018120989047169339,92815345869614391653378078182225040659342951719232,2515764992124387316982068027714,232138551825778662972858812,51628377692632293426332510722939823199550088995216705988075965,2129514395926921918788456292798,275659881548210036771398079,203120790380165410546000320,699373185674838150169325503965511208668019200519041856800886563267,1306833179470006946115929158059786880950724,15254075620891415865506705872921030,205417325635240088000411332335755330017404955769886697072958761061611558938468906675937743,1677063049808832362910771954400180547756505,51628990804589639420947021739345397074302956515427061626839539,1822441189131085194763027259893,1822468997081375579634588557818,6130712580339623937120821515945382292455127117066755383807]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 145245787544533394081505899762550418397204229822883973807769675971525672994237974479506415228082910129271266247035010750726177718380272308998951749929154583408436057518886475429552416103698607276255503368630793275850395246515286736638386669104898654259778023804322843113995176874220009949448049051973922333168821436298194282156270090327909534108209601509466612686180837706949195881273357386597176529366973288273617046851137019148154158059658759935966703866466611924495967809065396140054165629654935186653596994541226468316370067921453808367671217310739757748040806104414271792195804590598456398687997332923080688947680390512504710801674224475473784788486139706936613778466358620732589731120689923501971703296519416642118454122752224093631094369117441573137227078210961798007768479792746012280993346868918201897726952921939593070357230814598390421323332146456383646304243562775869372295898177384432110440563074735620404551846800725170018111757286730991021772916937497117735720784291438273344384656253912577665601309807996463372325624042065742299931065367347393683674121655777673301644348160822710724901223379651477176980434179907947408992579405118606224575629921684113369116950093709363824695298899765960386388539860753896171346274949968385505959601866339912669605037809144605515856330954501754458992757143841201057539944117286951087171484278027399402483331393511444602652462558433975200196623102422329517320916992521026820466586466064369764820455342612322988379903802153337839141066205777731049777700625668248391116136111958161257122912148457903182116026859236905141139525337499279880556523102747562364800515128176700544272138026383623562101724149398344757135091870135715829809558637458948935455807291075920400192285563122910515865652964619556580283663505614576406818888173916898745135556888378552198707507665159362214569903856488203999059629181907489241425969509200446177062866639803796302087993118368106884452104632680974023024243260974447340697114078181034008121754848706134496809556028483329122940932612863980076898342043150702083197184015004536048806500328035369519664082890657021482781846329107937812805459846522947125348187542923266280589257386159380710645918947802947544521405074240627408634580057370953999060272390784413948702469055364689109661029602916905667715899178682461217822299538789407101538888992222765456614724593465909182227218706565331365567278237340384365886909890308446514828888702278574268429736469432041597403699352538244299571657427036630698583816232388743714235498646226639514132904467883833420876153143434587810339237976152923968574185321231814097729394283874195789686028864747500735818974913278957317469118279913380278596237112123659137858286025101007206226946333915035664445172177411247821651684253432836617340439804724111503770064178324045298152009429325548396546613528483408730177767292006431632795995344472244930101830757722800647042067059166873565761056400935255027060424198182652021444072731627375607170720619357498182451394855322732)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [36158483019121455375006,6302292198807652935359391305023707852688538762481293861558,2069125490060475883376072430736828223791799,7493540445160713799436724301084631473301103289,2525695110135119783458046681787,24340010752750362510993420037792444,301050276302181319259103949,20203617475326897377956381836190594,165508034338067274143306322863960892295,1911609144309572045044108010376,165507384894864844945265952432606913470,93912587216562862338600359014347299634110111425480,6302367041575883718377321989666152314601938198898303837138,83315585216073159013850702208935204875939045712856,6302292198807652968032480217713723377071063768077085975532,422944492196375395782440204072273377959696467880992384173974234111]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 646336018630784050400668358043833190673762141452720187102496714510842370743396200889229036924042236136292696054015098231192694670359483696037982278840932005558448481923862091393434417721625837238420790492675367720804630321886631351817600032164285687489023820910453681703111279356987741640162799042611022691512357970925833686084894724501078397570969197479010512040733446641734354258738538165087300664778844411085469352895224942235708981494420233500136022505810175600486221428486778915162996642067814720874683044599401802021969584216460783595554474145839862540671757619605814268362300758534005894397305981708292241826704008794852168634923173718166316030305017054735508803632787963113357455777697613034645868981593187457030914955868381192324298999699613929919745552328599888440552122846115986674059542497577770546342933331112617434364031968684944580331825315615322261126604606465572420371364385817719637024353045802652538672077534408856035797616901318977451652766111577258748572127901630593955899072341653268971910633566198479209722875387435059554409993162500051986777466571171341275736367839524820574167305978044890575224864625530977780774223638836409830030616836190252343706566594334569187275617380798978982620382506808129665395822151777305388270973125407303031384389895398865321454386620868810658634015421641332258619631917993393948857195380258043348418807669672957025342714852877122228371629400239301562129385368817080735029358592932108728892350866537287022482243584081848351887678619776281433212724568010726476581434900354991475927156078246762221371485307225316644951951367993237891034615586057641849264042392345544996813413718784048050805988305545276485201782116904379774350735729658666554706749612334191082165375998894253424131999768478156607399658777002356804747549730432303592205399760498588052314603099948915702294711476551753224361156734406310638762045615827605157262602967742516414088417004884318003853786859049293908012662331164943055757138912193338242118039506608733222193046775385114350077831461410616250839552490293181439757751665007688727376616925998175603953533694446065019465566849814657394571507236478792179118988066913636016942250602859897282471765975519353899120354338771591726555135925471460266606345248959290335795383984771191950947203911064070928349110214411606301399232942077289036851823228726570701477779663086531419363919815653827020125512546734056794007906837482376273521260209046859470092696094914632301442410854790853081813259291913395489755910306363398031918254263130165023514387725337955735986742806914001484242282709622634393908265292679264305893112096117383993593139969667699236870130082175560720712667313102556546124249829832597629274187778132029488948116307556303842450405048945763886143751054758755409658099224930649615895830574039891194700093169150096968860728020)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1257898212318335824243342091272,29856974723800339592255804840256521,221259253295808386007868508,3783299521305122776650426033256,33507798548936882687172607150040175,93912587189319669220813964069702640978895230477480,12133042793893494673844923473066356216504132781,2505823989353699598325020271790,696982703006230871793214283726070234621108,93912765595281257465799089101893904478041221113039,93911471983273707089740924575736970674958188684564,93911471945161416163435448775104988258313073599802,37634672962157171811644,222469359995293901565764925,36601799290461129057599,20447154954256502023191889649476929,3819448341754455363,199392961962955412395102782254962550084,2069060364785404880003883984700941268329798,2139403409131369572242070611271,301058836564314606005331272,164844069377282134536930393012661527884,2377115707429276911177456428365,1377615235183951320220501092234226453194062,301049243176385011509765456,156867484299469968617625568094744487250,168167626293144642125350187736642233683,1372180688714170281161430970728140613494100,297423793991242609478182229,270822702007711314342683993,31731822944967077963099,379619974628471217819821404,1742394607749188349428592042652660005348823,51629137924161562546348213507696069887207924116898788861552088,122303661839795043801570778263749666266,742379995758208708816051424810670498099008964771456479,38633507671761127045929640250580131427249978674724404578727422051312752827176540201315399490934114164482811897343]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 3228485698194456397769445396002991652432002352215211712410945989570070828355386082380757981171689261450693281683398794099915739112307001911532015893099743925173291944191546662827819822769654493601563142992165389150102014256491624743051173099446333158562279705153688963668148417986711554212850584445392831782856315784948287673025104221534949754435223671474981868996370188829471209554068789804591831333843448338606476977365675007682428490035040798463836648233589456791727621937472897019279840471967781032924971076415943386774820375897664124896533702088782097804213780046284141182775678827419492285014492423800611454364041294323176085784013491527149928997651760895553625319950565544255673120157689707909236504167644120467973740382215334572892514953624741882073419579585435081538913144609395085254341268209946124467666213425560925135501300280583290606321365449018764937969890628929373073937208997434836448726444829081690412632947219300129421933997711589522618472768562270252834969341366274338282781458434210685098422832152708812108894482873478134972959758723491398681239724935639285393220692098028741686246166409655152993919270122191383230374604187554990550452087947444488660857801648846207273175937190397050733359522678243347518007632465056715693267467374973060397273241137056806600857943308310866802844966601712332496882002107460421538355968538047878478203781198759572502209543835290045192840622584368910612749139213309133174602982436821891801449410664792282856485175024151402509853374803055273985215331984584676201601407997675932715433495251700618850886657005836500551515542463731309614513190062390079298195666053372768917197195258816679012104385306971543111562981514445751607811703197529776917538736163554278765677862183831485639114903628802011694557934575965884053727119345505140235846472010648258543676318465218859234627363842434753608766298719121954271563505828395189369581942898913876628597878008346927606457778862698202008236248868008598176320462854149758421422919059460969248724528590176197644593553911625270867525498389595204669083506553802259257577120653380892609632108176601736210096085419463212048431565686645655381596316831401305191107119629645718759606421288533699754291524639213473381183191497129267855013970161332161465510448939657503497003890890501256021849637760495276397259393073993588449278428248046803030141060090958559472365834455450665363593461636082039780291057047786119736708586831308756528338000295444982807702790968993160424248242727585254938508946043256069374293391076647650226455910023498440347253073065280231264117521241327461402425776325996773853342313336207906339019122661053512663088466373413521672076895337119260574264951736715182336091753846258648622454437302419737733982223859427520594663635591416747791350391685835444181432769284605406906682681762022422784780215703995337956098694372035299303621965523145526812106191964563560245326172951102369515846552774400132733924452712000798836054402355331411345512)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [6302385000508003240521022156701170734155737627342625056327,93912854798262051507142209789531711165720578762332,37192094951268534363742,85080734143383199721626390246577940069,2047347418577496177410013833326671870895719,308310325320554328553399913,1355848463680686174829059066782514700101230,11240904201946239534567874542024647284098213489,29856974723799454148540266781779900,6302385000508003240521022156701170729876093002242009081811,15603949473863636921583815336765734608658962965105597735272924241137986387549233358847]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 81699760230265221542499208847024531346439485714054160547933682799517572791395512239979993167167442617025372263789780406646071010597708440917135701774879218595694142098634663827420428003723034409576937869491183893250755934306527713926682618504350314852160154055033931917300559509919384201924188868408354873321718191717974159886000548139461651578208539225388532545590064644988343183823187840260411297392387905823964941957790858969994748826645357204893922378866847862603037668956241901837441015535994564987454338767490412718316639828195405726866425043372036433954189073242641440073966082914402707767153819976303286213213078107366518453182368901529379652937250450376927882687761975977557127168478622618040341374846226523684950193188123725835528143929226330123334312957258885317041638204625696052724757774992037171405117943685650452510160070285698793411591016535096836469364274215226964283335981613619464808789690057313143626787733337513636231132153027147435992639210968228296226201907278650941548677352142790833222845201697536710345304271664172294777034100331633661540672863612124341672922270789873247062162065098342507735342218488778056802801176277656544686269899523947616803840065440204743341443156250711380464667904749921461555812868114124072584316223980776484819656226132065421950285534971418361528406061085003047980336924693610465350390421370085257956791558518765965137386662850988679596263558041306534179962855311344752637336347520820816335063114384167421456247380966759445898082585297479244611359773899868594568810410231274909943114793091429385438377376031941458036059134970374379412629685868843275350781200557262504599624846303486255683061079606079949661781835558930231153133007881345726340626427369025289931739610264075102972026753166779595613573382289293026585523747424239444847562917001488523567516082558245304133535968493304049054971431401439583832774094852537877993872922897310512855553694033633899786834159942822851398934935105084863466700994533459890931158386703291026303832819439385397618668447711656748496520389204997232651424477155518360401674894614292616457183354224399455548634630334715497414704311944936931077573671033174833919905464724765586337627821359892043722255971696838851429404412630145941753789512939876330461175609203533340532213402583555170066993649836858125936495886107226781274273235233330712582885221759860741736044053449495131383111907210768201684019465203156558381268869350160596766559835113155053687689130303495129512240108729340634448587540599801311976257923824828889089406488726291371198974876670819746338670687164516448278970113952269173297992362601145483350235933774641477645565496688913051684950977322890006570467698804157307884748344607588365379507194995783244342711996659146237955292973871023722896712489757408003377387648622477174015447712285306673890978987034866618482533738422348998800406547934573743833696)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [769334106507324614321413837487935879913550624444393536,85080734143412216007620714575462934593,2139393737577238715814478751814,279289906697023172663289933,3109856503562993133414639052880,259947536305046874896705619,301058541002038669656860760,85080734143412216007620734373381941340,696981373615926283982157780998709385898078,2060145019929785963570591344735,19960000754931576289883107172821091,85080734143383199721572292067951683684,31436729082983253715047,379621450331966111025309803,696982703574049205384822085774369082189938,51629088884306812599585430694595035179875302663582039508527254,6302379014197608959910330895336307999451941012872686217411,25962682755250377431154673724074180,83086567542028948170751430060726692041,459410260233473144847771851,3109852876785516261938224769229,37192960029470448068814,304684728561435147316406479,290170534095339431124183248,217631442927400348351375570,34535655960183509002451,290170534095326230542198996,167502525477800362327216208232658151638,470296936974776526600022234,484804046810152076696496347,494475453367069110094145756,479968343531693559997671645,37192960029468032149726,111662453838325186633113115182850812130,3931900672130203148748774353123,111662454155253553611341235466000836836,2495990595001978371716375029989,15253956775020424180203468629649639,111661966931741680466873888959128283370,249912064354854254770968840865172990197,3109777922941762106782305298681,13630789516704225927292148277979390,493266528664461552213305599,479968344648700631291537664,470296938091783597893888257,478759418901152393321523458,470296938163849989098580227,475132641442308505797404932,13630829135621776633729820454430981,111664969342447779731961811060960962823,15700639383182988605610421763246680255092500745,13630829150130953333196330930284810,478759419207366377093736715,111663427859507233471161426821830027533,17663899887511416463281698640596886189572532494,914763417429824792857406916247177575442705,111662454066129125075743457971095611666,111664320344970261942849468713617598739,212696925262254238987666263858603895062,51629064364375600983683007653847949305062272679120866412603674,232139438260286119052847388,407432794354815809515301149,297424236713100378507421985,3109834742898240070094595467567,10385792149422749001145461331372340,25962603507745049944881226211928375,1257883702847407281449993218361,245252951054120384636087392799660190013,46493628113758353166503157022718584911079379917729813715002359744029305150,137388647656470295760506162023930515139329158949187,51628377692632292846464133570754214738903885128650025713543583,301057655846588688633407905,24340129601038763005572956227250594,310730685590656896152381860,3050356800613450082207563688358,163512407046634375721274707653522172327,212686865038518680231668419382079170984,14317993181539353075108843284570720376313391529,111663752140343758044618678271417133483,443700570132328147255044524,2139382857244862179753859852717,270824178864266266725853615,19797889998264751588655474400471472,24339961177118580614623372737948081,278084522940468078199450034,278084522940468074441353651,278084522940468082494417332,2278068411928530715574631934389,36749337333016076429751,36749391376205698673080,2466261898843615275029819042233,31879811257309774588346,34093060229597429737915,302267762221753456221333948,276876482906941517497280957,301058836402119036642306494,280504588657459513487665599,276871169560024179972155840,11463802732333135048025430383653871852211939777,4090307440055771812398194141634,165507709661013764783986484940566178243,2505867515848834523959157991876,20203538195173783657722684865161669,165507384894864844945265943631678056902,85079273245348761317871070309357365703,85080409565416877609771543265702488520,1372178029771351357195844559624349263768010,137394892082911251868049577824541670222937361000907,25962752021863399948954746429090252,20203587762345888667822112917170638,153552027870888401300793807,6302292198807652935359391304746394769695228459059093187028,85080409377202842645930999019253574101,26043228021892487421968038851881431,2525666087502454565110855281113,10304583255039596334212659381971423,10142323978210678118726260724509153,30505942512520507894598563736070626,61388733772473343433737007676067195460707186354677,463037331867347935726840310,2505894113692605609086530791927,3783299521305122719464814520825,310731423965038532850395642,212686865157380271538707378892490713595,2109652950389792153916683856380,166173459632324530463520941146046212605,218840368692960791444597247]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 5226549947134714764962394007362425246868023273194183883392617358736610564199830076138616984019170638521687076416021262547370940190818038775415272670276002568329474135500960913596395324050261858925743956653648458590576363230250394633775758239681610860179616073823081386727135446629706963131723499073323928499765012661640799886698551479989688823439218684266191235202824185735099432779234049154631413392548231698391388901195467894395856899987318456387342216323579009429837858055989239523410388253147720008940271115326637532396199347339683159795757288451235008854434857105973722561507742300303075409111750246378146154446936914725975238728484814898350701577165223409260528830347364196545564777312643480926006712642384487408808390065876399670265170362454672506831233901411303677976793382682418502363244786343091906222152399414961595925821708176505224404181084125816204432264333583055614920221971843090866143498692527754782634724249466530241493750677108108574313835057989927620024793558738070212930922710474282836479340244984048754234821975710509045045346913904546476461580398302843602330052005936482770392444986862858747445239906407860069581143628545689664848726887571963672496950695472022597421511307394337400001905069981614879096234380395701034599675078955891209494240135064734973182612516572414901628576589313482901503874518874759705376013923221489052917562693214238215853861763350690835974433857697387202664593878377766792488577773666047636256229315282326865863343778005885186060834459794643180507173204027366224161071401670127987739667638203649500183233376111201093663883461962836449155559131006777697215050158223323721450614965044970816477511373492373784030309913033094841415974063583379931943513345377061143672748536950518080204293886936848373858459904745927907092673616325625329734058017068444024048246427583551115698491158996331016376676893058295771768492285965061684308624084530351354308765389533017081313996906750373838970626389427790365461246431555443019968506445827424266293848734250298180695642863652119077239613670136141837281503205491346711702784435841024162108261638476048586350424793457800103602866343252455856462098891404370274213681619936218964114530049439289990059765815292823936066654019220903400816871815761827933527834131249228879227292258265211685930065599963395415705860236272906609933815378856805587029202148402601378898601522397430475944335204966933264413696902188556106543376735715426969212270526147335543486722298066567192214597226120124463535085734711162132768890929768511589651741916867558999335048781987799846387847377368939207847002541369484338839128286414196516263078618982885903615993129011612591638895047838594976606537014129878494490250309645179135943142736398145387072624159985861071352630081933460565360260616784245860033103699175775504026608145865980272319548318934162939864359198411287549869020155614628514505588718365855599946478487146540305186487506644124919542666043474660253823112408231419080882787574343382533190847128987038382441432822564144947610804603359470876750277175434528502661121887993007589633841366274592066929091047414845263710413790165621183221977125728557532253909921474473414613370131816973358497437136068236641939976620193255597177420491444521771325448479311569299203944339918734923694898574582560301739487428553613310063016196048972980997613385691764414325243955614074629343740328746066381304669674030131741395950799096881733234015358883708045040)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [33945864616756353706503,276870726603950640061491721,1306842482686674560739539740471879649372684,310730390442877065688558098,36454369571818324634132,3050435381382128947448821459485,34536232493505190308382,2466254643222392035027027503647,305893211515041625350089255,2317690958323325808568800913960,10385831735697826784412456428415530,7493507765422902514799670151600979930830219819,41525139010389254001548705459561130247310268813508828511861121748067035698,939912169387854602805142567680942666622063462081243701,2317700629729882789376825764406,2971186667128732985179490134583,27499873920593741338958226601251227331477313585539177319634689354988661334,3109815400085126236027799710295,162184396035040969574486173396979952217,3644650234838872595242509937243,3644650234838872560057064106589,301056475002731203686312543,1272149491666300455630629935343632341795548090330327652,1339493639824172352440653328730630655322725,276875449727126210991499879,253228319048638126180440218127293557356,165507466272091265195126142193055836786,152214456147492749851861476288266250870,3763492480380958365525487299191,5675491713105267720520404909999827259977812690123500792751275977747068,1355848463680844658961299962005639891528359,769322778174762321210863196382594766176413530140715743,2268139501810870539154642709217,25557103902333738253865460967058153,2282726176588515126211564356625431090613364162426841929128766565358124451375196976,2371693403672386440237887422393492438194624742486453469909461965133660211062352715,8162987527348340185634384006353299834551806799,516740059376551329529506787456576784538347928678616261912215956426,232515089176569892534053193805251548283134482095324835479699283477675696729059,6302385010741324906105104998001887016095265008203244776425,3464762922362628336194897084894768280528599701257730333785111215221741,6302292201000039277509327895529032576917050881738936691696,38332839181682610905674330058662912912047132810998801453702824374873452551240477816913006020474773174730326551551]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 7125646997654550174025497386467188162030277227943020020371788694151331545033981990293235069821225925824699387568108979084867746031013042516212701120150287888054883484469930043234079734210658060489004152356376723682900243332084919791662547345954169720138634671634407385025350338618191160903702419873795512399413383763632659730076721509258597313143663800758530720385022423245270821209523952367805783248121173185272682266366192708074036362695760103104286181331987329375884062190108002884666008852757394513244422847388687417540530323865990265183230116255614124351950920260692293289139883020775315794088991740305328675466798885498186549250854411641853132071713047139988535665641825886288092602873141284161629911711097086000942914983897091665491999824891242350138893118404753782223811740051928392656611005284002467943731829568908699525534349916449921066583408791811657569307263337833244283019628010741949119522364647504788142958010857806222082807470200331621699403169715797901316876593202170972710314511491311635123939635232155819245389445216530419415660300832718473227058129012249972785366260238017206026010997653662875604919262794086675119801506610207743865410383776946478100368757619519179813208459374159601167363534050764776032826934706334737552010110100149355909635737002739929545163638232767993436541629849916937263513002309930812809254713653277769344845736147133553393163072030388143985486392039338432700734388319870761032407663854219679005394332182947153782752688175031340761063691692128046213358235015258333041509960643085255637197649720228295488131530621302473617024342965413280079542183357421399782725128098638286319440377850766831207372722004895847671274970924298788344639920493436241001334024429843475655258637234419439440900313294950541577550457715623156623411265438367889348774131406954757150239564722871516538439695630908545267600822604935438579050835593529900546147369074133015557384117695898915754829049821025930188637178623521649439235931233131876412252498739281808145981473204674294826395503631936412289641740062424278739503400532274949589853937763520848665464018354644930774622088651922076033953597428015271929119783892958996169571343135545831793592454975577278172746180978434549356363546953816231778846977073493383610919251380769039191677732504118421495119675077038028103281270545073903195379667067312363934634748084068022031779364795119605991217599409796521228739432300625030533728155841886091831320652257783042526519027081170485344419776856741178903655829551080898590417276310451246086564879112924212633847533305836259169303190706716178452124730589190456104313300661719865587607494729368173844052283882279636596410919919089674500480184876621020034765537801335036632029462968052725524087361114029598928636071044255930071150217258965788142078749846656564541361260995148925367123719371318998066159385797773537568875553186513455597564764236716408051049778226742308604487784566238231711839678965513128139520786029678882227682205476840217479692210303087155056208028494)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [442485446296811936375319688,301056917940763953852591253,168167139366693642988383472170231409887,6302367041575883718385962701825345725490850050212252364080,301056475002632243613281585,111665375079792089842274924432102534450,270832296386511996796022067,37193104045675904544054,32470161148235592412472,11107110614473479485845602284815819513313635641,85080734143383199721572292067683249466,297423793991242603572079931,19148892559436278196847410905623871,85080734004695224972547160525899836745,3050424504739119251528302046539,2832481768008691151386056273229,27009258270715322576207,111662697227240430453158202549866245457,19148862835576412651540199165406546,14318407036684603828876869458523040495712251222,203123447504174285474508119,20203548128916948229182234786278746,118395950399195983826317429840086650120174567566688,20203577809255040789880484108447079,2268133457181772466007695437177,914742811799533731927039638967558164589946,282921259470781905940786555,2416744297419774144188091247996,2109704938332592719011907382653,696981373615975814883241521659121436208510,18580866228942576397764409462893951,1238076657496366618994812562816,1355837829613103192037472309521716237053314,132938216032259358608152706859912146309,165507466361258009233949879826811989385,1355837163701031084945828950485562014576012,257525994920628925035195789,310731423892980938812468622,310731423965091317998464399,310731423965038532850396560,37192905966452840246673,304684285785468187633429906,232139881090491981160164755,36602538098514862845332,281713662087026933195386261,2218641246004390487578870295959,37192905946661630946712,2495990593821332564853233462681,2218655755032849376381345475994,1742361375101885261485782379882252998782364,1295922874538893641164783074424582957346206,305886717540441756907351455,1350403942564537833399225727999505953959330,769334106507324614320358993718916286280362400930868676,769334107622568767921037108769188015668562326323473887,308307816238953788271701472,3437809562535771750099892767533116709357208251066516939609993907547622,769334106507324614320358993718917320270823441340575207,4715999877706472437768074797184070467824681864558304958147779236699045925344376535525710461012226899682012661,2371652694522162515106604190138562470335518581281349916304167304932678158362357246,75533640721094802847192556043067815926108576559261228770405887]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 278168447887472747270750337665655672396196968789967799499019303542184734399674931802892172935419860527828113192744132585355084168070219737002671139614050212455865976584420761608504452881162593825776326954564433893466742950545719617542280617605508460791199105191398322996736913645986253708234170128291185432457087454056774521224457804267452736865601341817200677099300309140887074909147112612151534909865905778928099884568719658623480397668560828478113172627985901070791430121741128900106298775254933565848058958280714555027981673961894690419282895236449031617759069957693689922943349342311479494217907244553176629699290037547245634997691490789026027974970116593746683777431626044146605411076334446713603388959034138214925719026791693576962241707699643303180873925727135817133970872106336896766745976256732792603842420871739729084585010773739226901698813511331218282228797725727267930925341198967133470920637177853768083339550477692975667148724273549371520498533874077185022915114826065164908321945718200342708312245646975241343958865068522132060628557657770059077289637432744496621111389376866839323107611613901271813870295578979969689084418856047790629861141765385194199003348309633710489208950592227587786547323439342039802242320785825419491808430848870237561373073176452621411354827322399227780172144416947005177100303822303282508641663092276108443184360880739791682929796367306097274701701279841054312346407795637464792100846762894833615495033750683724434168350537215889513151627814659570149297497612395915290008911528686943179285976033567688065233157902237512684321887916020907463025291881145319389144951873572492412703927477190390097764868898017949209500628584640136274486450686757375718429511037296614637074345718245950814930498111163059593822419803620345053121342899388638785352544481519158711626314895480844288490885522570292068680906924309273927917697036144533559521413993473116526654015975960708797940198211848877287862071959750149598414827496808694745574725535579913007152877623416253936674158875435537417655492666758162255068473002843449741192747479891289878259112811790920501625665440914394646040490989268498009630307544587755642590329262108842909465746233801769335456656341597646579055205034625529777873192469129774964069288197763570147828413498938834222700179783879771577819363106547668399645863301067536324737743254668479368370017575472980906846227677803982105585736507522867200775665926270392206241664401054076649560212893217862237423557229910176001232680382655668684140227417862509821907337011674099351756688404433586714953033228587902100074507179856552887051669115830550106832663267377834759442846961264699234088388599752583098281404697818055246014996528075349580512300298247556783937565080410943355816958788080636610892549783451675606440511889161143641723162724023968996333763866099266308826078306969346582773978615028051564426789412991224776901737930830245450893425144551695727935526571644924760866534025538045992882586247896624097261767794875043963232710419340463707680538751732404318400303985315226101072904670632338249643968095129199138157281191623832299070381531537838871387117021241058951535892916341)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [93912854798257399209028197475453648227581421694690,305894244352561382026784483,297422760919493896913399528,422945295272964923257751319416189977092471269296071368644765167420,61388778417530518583260438389597620576049402195791,22828686593468883221335252353395399712844802116891025319948276406632611303590931345233,6302292198807652935358059480562566505151378237745085558615,34388838709089866919769,10385851542738455350479259406708572,1355837161834989979078325829808446653083488,11463938865883748674275452013770458474294292336,769331914254868617967036462622739927265242572330577779,93912587189313022837297542419465827453148314480501,20203548098694097940764881373638520,20528264772324768932591817417043835,51628990819569301835514330782729139152356730709431462695022485,301049538378333387464748953,51628990819569301835514330782729139152357616153147000753500115,11240795292976224873912894503358666107857809365,64283701462924648762516600418068331485013647247154730150899680,10714357138873224348696145248364457403943332701538920062335183285135383676115183851957121010774015]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 30687717944701042325846726959209551231379232561607761308060296773291156785082327133630676473134697764492645329742838031346565809506512196536257255811031887811804819597608620763767724539596255417426739561828618716304068710446975585348068486549374865260957273764245292933541518270714283541295978838568878864486550435135574178810068808418203965801651954193267022146506334667828255586316291474705480076807155781406672745845869003524164282108706034693788352696217231909915556357971654571478181494061563837174073714439256035365967153991879650844414378708096595043857609694028482804740592838179550200760057998645741796923919854213214780694246899125449178666547846177712341802568680280006189186461705091197840383881620427816594880097385097246886027885139160178610393258229572654485835813189180975054942525284526380499945314973807442063451617850527175131248118118883749610238139420853307005538633219571090757473934825851594899782903882114351993651723336746616746516611235903642858649782865396436480594093359262425639378357606203629710900543206760030703017710263563484535389030671690096634948595895976952551852368585591727026285045986110410933469039588106567951120931921229058317524566547058361157687852454927563940118903668226273267596358187305164318357327699267145583638606932909319178688633067956947854321159250575389652370290985349121687735193187411447964107488696401598123663730721316201859877233551653707161677698916809065946766146751654234145722158612993367645318374205669752598147659604575737771426468396892923619313711316138701733104119755129200406482280848515522160741237213107367219448422378486684812538038583910967667115398635899715734628019814006991284408569276432355685586161121212844902591211522801811988975726705311892563309099040199104504243471991637471068521520641019033192099375827497476800300198668381438246617601893952762948518603445904803258165236051008481362351997168701625669479752076285380235781196636490000730997831063186465344978116477413743057791861892998006698286220486593758056842814969004632074232112509817189055789027064554180329695860594065541328988891578527670056560234476323484891570977442156303831120645868381403156264638496093776654151735959714122026844495390226730039924144243344109521006951517604737079554515824669461881198258316288926652186018468021947963940910945671700175019293342117078774280092202134901546415730411262675647099495882429102250204545731963478809399605169805985905524102676260514754583503518829777301857557862772730863337376379353960476080475676262198910291596299671256640304399698724124371968495956784542342895672196045224956837079112914745178634537872963075662620207113818578514070459978656553182837321199012414813736223824315487756917523895380908436400787530327716872733435958108558101237706415884678425726172779527721058979981572377487736094611945305924787439760515485493513080797986883811410224)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [93912587189315016841679255691252432527495431205097,165507466272098520963887338980832981227,914749457533696081619175343019698848379132,3931900672130293233937608683863,7493747365421205851991575825252142120921182552,769331548879459285240252117410218584606227815531295147,20203548139802003062268759551259052,165507466044309090516716259851260670390,6302379014197296733134027751953396501728554551272256319950,310731276336919584624095695,62083687303960348828847711730713377756810079202669581828467334843947282682272711318937805304068952183012789858815]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 9170622450750269580259169692012113931176133382591735356271606047164855898469077438277063554877825660027211748382302385888201737776156129144069612763531952837205805190992515448342067789774298779429681371319051613614586583485003319496453232276481552371840442721047999631496482417744315319015663678599316903681431734903089739014027072875090223925996561949849710803688089018032271790972395992799578306010761596733514486071753555906856037080761882107111719952295372647990357242978901664706662608320343662088059075203402590308261762056287744539191102089810013308486196099530426679092419034873275418236046989711593456359017135861912548057107317000284849323228363448266338340680534288244098770547176799319678619453688543656193647426714615790526388050437920250178685464986792309650867280202697703567132771727430537586606436605545239847930475453531625741687369129045900556824702746159702959903004563164938372632051963404454091295801491607412665220329448076357456853506882830335790033200781346221067152269767815999960677054870894697142938779494544312945306090978783029872430713992643178099507105833752506117226777231169274833880633267363285966641133390495937458734995251074192751424813974412062493105638408768890414063998975491446603046499116350405837719777376083612971862080316220444794943634356612055424198713508918864663937778839567913687971718910950269615374336888482057568519841515861241806691934916948924055184322645432529262338006336441552096641923682144511134476566346964367189783511884918177685242712927240568993062010577204295665344267181300406687850186009572786061527212946755056913377446800938545622548932925790371601201288314359349318494864671428133158209683539624072113964899241151601637453960680514769570137234772884204803850191429243237116036787006293981126894538589914855048058328073712106673036064823017739852624388011162116454826765071113309989810475244963271538896838961846499371784134000286007280073789304189148968065435291414150762980611428192746824692578892926370603671781001916858619728289710054590376252833063059720952022003161001529614183291608690808634657269561000143759318053245508746083185372197525825292975683035827985357510754319629419912729065910823941895692646422031500718471783026781578851262240103968950910050043014749247189106379734244656650589605057498364079412126447941347785359736372188122226141185891464134910544722147273058666744331779924270081007283406590318112397739114423972534820724065093919580258249200399349580171138705997527848891411220993259010927580393006142995371175481588856130392178347517336640066895539286747867126940886122795750530138968233121055215395015873422934018393336561910482781701787692496191074085606999227324970632183507605331320939458532824185357472531666214842106693321217210059569161757234578730775165444511181820014728804580368177593411739977251564686629977933)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [93911471945161416163415605466702482257783834292835,2268139501663296586564966298260,372367600248345565317444249,372361697308262978403545755,10142413177600141777082515439891101,16771075148725017987283223961081766389643096737,36454063294047040320163,310731275328113268093104804,233350873107572455879488166,310731128745075742011339435,93911471945161416163415588534361661478756947342056,93911471945161416163415605466701905797031530869481,769322778174762321210700501314594208664834510445654762,3464721777115494342640802331645418897945433393886944030338308689933039,51628377692632292846453225258935086809821708688648293535986416,51628377692632292846453224593996540642269678725032091038528242,63078620529364175967957370183871115425683149949741543436432115,63078620529364175967957370182897341887260955542474689587983095,411052636774753270959321854,11463802731668764458846792790933481332103459632,22342597011536357921899125882324070380104097088239933588443469341888790337861865517880,11463802727680836934010692993679333057403040656,1047147903534000885555477557462618900831253744776201516776364251320828143669888142483254752155,2608796699880797532524340201283240714687985699887399788308422531093523230897746846,914762088851024565538786896619468082688929,3464757986854052780000626651520428333389210549255608615607724238189487,28383068260531997340469778498786058330800622583529698526344885574686749632,8578349729607397171842497728886456991369501627252438784066204842803975001952877229227741126341578,28383054780553240103997334237455672825785668756921861081016644881351848948,3464728366766752942382487089533163186741414643178938120241289658381301,175073382935972778421323895462171012011588088721032049089653748131189410519823340068287487]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 13318093040386147001025344039709615141813197533690777785418848286475060626695423103803353698769865361403791460601021689038512289769335176225213629713839182873378015056767102446341320344303496775960855175665154385147962429783435855203375549479099039527182362760189974249671251754754334577336258427988455564458460124475091522071150386007042655875830588265902630351147705218552402727747794414795031404091050623452135085354632957995154447802875161320533809978055740634975528139337053024588674760663668348907385481506719806700055089158037772257826999876398746166996830905395097855025708005983497926860405125863155714266868272601413107875425776233593211663389424215770756819693615636898866918660221389019673223289902827684416618536598084116021684616354298436020412346000519374391047770185005413144503333682132548825087349696118910439805942871254708587533882133256717751438334846062988001856890698323361462081627693268708728304519774457259141285739267186549348306214432947700431710527896889652420307846833569271148223017850837871439838639708278716931133877149824566913261894603209435486332450976385778571440514261641347902266693161389044087489171529511860797599864858717430002085772718233474378105738275378006333248674660354525521935338731774160305505923831383162679311553898601679584468684870716363401799622512655034406932810058632717285187917411360372300340444585954917292167749808350123639844667053474099551103880002480013929978331871787803041566400191196388736253433022891226748734622001767127984497037427843703798501308735416588632206358303224083147111471956752757319720823941817526329175007606398878831070592879587688095542521409523979890619463867429610604839242894526354945241798393143776244363589898374335446477595212737247247012221353252430221333470748283523160440255897988383645337918220152340822455288512614225178527324358247680049006270012241676211917059722397422803896599695782002095864630832786091351418930384881889331579031949845171978665507367469697161534501615472962043367607031099785741671929922181118559733244938310741168650891698757539701920015602874128987644812717441964389401207596692700324304457081480357053478198640114858010901933531022729168929326551898817973183133296701813803629426634419669215049751867113821970522624071374513780272337872914286671545994491240145783322300820270437988379105823740898740057216798614518780150689805198605393432117366853633133725474422331371934215673358927045253195806683535379940612792784603835714054519573728002763737502402666563233963416717517325668206912894557442076221323333561986468280373695901847499613660079797229740495730543693338095087107584481182194965370711199793420405430237888467432211413811011492554988364389258369443233730593800891851779151620932690772363908569544797451544198143762262569945976642536121781719369319374446942328469401250607987002101047628784013209490363123331392113853478894615137770558162220461762316407120159855313364997311249438100203411074686527937169589382716116567128137355551801723790896846546904579264648651892432538558467815456988314280539406636358678608093399050267790646363142777649128685287990972554150568)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1399389981406352164796227045860456130688207]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 208 s18 13312 (Replay.Compact.unpack 208 13312 5709749073703617520691177662878000551285215643213267266523511210826347788561728513285124021849114294448048289204573304706495925843792610917699851620557580700881950200589313056722939569803814276420687623764440963013092496910883588963780511984200834629333998783980529145548323426447243899664266727032372846937555042515029402478969570414098431585262522634045348643051579115121181798858187793316812098449761099216467256454721852629595653835085607042080631453692735023164726390705840200557094044616445284266866848904023216722657277466880514634091487319518522448159366248606104219850407814244902649094023982649225572162218675539738946058551156219219557920459306635568738889582019542120927770522263618655981127766333185268348555222531897839626032367256885680055752734352687607681591425978447305779498212481409301655170339176168920163063404824587398088256321173886731408189817401032064213762018429627055880920384254259959935385894239453597256332047914387802809839958289187355006259623418889833364140246558792373663991394169585463811433124318760859577428151423456677164203806219337575949813337649763022888478950039761910310935463613)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337514402949865312281652738921300385589611790111681131657035776 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))) 13519
  rw [show get s19 13519 = 231584178501592337514402949865312281652738921300385589611790111681131657035776 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have bit8 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178501592337514402949865312281652738921300385589611790111681131657035776 : Nat).testBit i → i=40 ∨ i=45 ∨ i=59 ∨ i=113 ∨ i=157 ∨ i=168 ∨ i=183 ∨ i=186 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337514402949865312281652738921300385589611790111681131657035776 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337514402949865312281652738921300385589611790111681131657035776 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337514402949865312281652738921300385589611790111681131657035776 : Nat).testBit i.val → i.val=40 ∨ i.val=45 ∨ i.val=59 ∨ i.val=113 ∨ i.val=157 ∨ i.val=168 ∨ i.val=183 ∨ i.val=186 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
