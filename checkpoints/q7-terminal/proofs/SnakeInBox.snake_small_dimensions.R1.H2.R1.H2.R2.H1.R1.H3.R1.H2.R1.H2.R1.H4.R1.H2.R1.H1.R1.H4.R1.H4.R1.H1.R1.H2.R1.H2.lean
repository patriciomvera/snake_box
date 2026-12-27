import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 1275109379))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37935634227203) (.fork (leaf 81922811273347) (leaf 108311090339971))) (.fork (.fork (leaf 108311358775427) (leaf 108311895646339)) (.fork (leaf 7231862348606289805445) (leaf 1105927)))) (.fork (.fork (.fork (leaf 39033669476355) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 84122371432581) (leaf 92918464454789))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (.fork (leaf 7379382255801213173892) (leaf 41232558546947)) (.fork (leaf 41232692764675) (leaf 41233498071043))) (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 111611906973827) (.fork (leaf 81000834017453136196747268) (leaf 95117487743109))) (.fork (.fork (leaf 7526974222789667537028) (leaf 25840603766799)) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))) (.fork (.fork (leaf 44532435656719) (leaf 82209907429036952849055752)) (.fork (leaf 6493974569610265067656) (leaf 7674638247921714299016))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 1204243))) (.fork (.fork (leaf 14844816416771) (leaf 83023128322179)) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (.fork (leaf 116008611373187) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (.fork (leaf 29138736029715) (leaf 46732801122323)) (.fork (leaf 29138736029701) (leaf 46732801155093))))) (.fork (.fork (.fork (leaf 46732801122309) (.fork (leaf 83418980732527781374738436) (leaf 99516071190675))) (.fork (.fork (leaf 117108257235091) (leaf 117110136283283)) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 6641530511650192507012) (leaf 7822122132367603810436))) (.fork (.fork (leaf 7822230220957885309074) (leaf 7822230220957885309060)) (.fork (leaf 1237015) (leaf 100615582834835))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 118209782161559))) (.fork (.fork (leaf 100615985488019) (leaf 118208171532435)) (.fork (leaf 118209782145171) (leaf 118209782210711)))) (.fork (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 48930482233365) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 101715094462613) (leaf 101715631349911)) (.fork (leaf 101715094462601) (leaf 119309428007063))))) (.fork (.fork (.fork (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))) (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 32437673615379) (leaf 50031738740763)))) (.fork (.fork (.fork (leaf 85232590831888008332066826) (leaf 102815008776339)) (.fork (leaf 120407194820755) (leaf 120409073901723))) (.fork (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562)) (.fork (leaf 8043618171440365453450) (leaf 8043618172539877081226))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1302559) (.fork (leaf 52229017165851) (leaf 86441664369572614550765582))) (.fork (.fork (leaf 88521357615255) (leaf 87421577519247)) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843072142)))) (.fork (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (.fork (leaf 53330676293663) (leaf 35736342700049)) (.fork (leaf 53330676293657) (leaf 53330676293649))))) (.fork (.fork (.fork (leaf 88521357598865) (.fork (leaf 123705863954585) (leaf 123705863954577))) (.fork (.fork (leaf 123705863905425) (leaf 23641983311875)) (.fork (leaf 23642117529603) (leaf 94019318472835)))) (.fork (.fork (.fork (leaf 94019452690563) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (leaf 1351717))) (.fork (.fork (leaf 55528894275619) (leaf 55528894275589)) (.fork (leaf 88253503491431971867082756) (leaf 88255274378863047984037892))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 95119098552483) (.fork (leaf 99517145063587) (leaf 125905424130211))) (.fork (.fork (leaf 99517413499043) (leaf 125905692565667)) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (.fork (leaf 99517413499013) (leaf 125905692565637)) (.fork (leaf 1368103) (leaf 56628003266595))))) (.fork (.fork (.fork (leaf 88859811120682653817520134) (.fork (leaf 100616656707747) (leaf 100617059377319))) (.fork (.fork (leaf 127005875314855) (leaf 100617059360931)) (.fork (leaf 127005875298467) (leaf 127005875364007)))) (.fork (.fork (.fork (leaf 1384489) (leaf 101716168335525)) (.fork (leaf 92919941079177) (leaf 128104447402149))) (.fork (.fork (leaf 101716705222823) (leaf 97318121824393)) (.fork (leaf 128104984289447) (leaf 101716168335497))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128105521160359) (.fork (leaf 97318121808009) (leaf 6789194545579406164104))) (.fork (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)))) (.fork (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 32438747488291) (leaf 58827831894059))) (.fork (.fork (leaf 90068884478223274941366282) (leaf 90068884532266470469812234)) (.fork (leaf 96218878664867) (leaf 102816082665643))))) (.fork (.fork (.fork (leaf 129204361732267) (.fork (leaf 102815948431523) (leaf 129205167038635))) (.fork (.fork (leaf 8633859947400709554314) (leaf 8633913991695749628042)) (.fork (leaf 103915728511147) (leaf 130304007577771)))) (.fork (.fork (.fork (leaf 103915460059301) (leaf 130303739125925)) (.fork (leaf 103915460059277) (leaf 130304812884139))) (.fork (.fork (leaf 130304812916909) (leaf 130304812884133)) (.fork (leaf 130304812884109) (leaf 6936768500368374268044))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707709976289488486564) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488437388))) (.fork (.fork (leaf 1433647) (leaf 26941189349415)) (.fork (leaf 61026184060971) (leaf 61026184060967)))) (.fork (.fork (.fork (leaf 61026049810471) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 131403384971431)) (.fork (leaf 131403384971407) (leaf 7010555477762724118670))))) (.fork (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 1450033) (leaf 35737416622097)) (.fork (leaf 62126769446959) (leaf 62126769446953)))) (.fork (.fork (.fork (leaf 62126769446929) (leaf 97318524526761)) (.fork (leaf 97318524526737) (leaf 97318524493969))) (.fork (.fork (leaf 132503030849705) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 132503030800529))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1466419) (.fork (leaf 63225878454323) (leaf 63225475784739))) (.fork (.fork (leaf 63225475784723) (leaf 63225878470707)) (.fork (leaf 63225878437923) (leaf 63225878437907)))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 133602810945699) (leaf 133602810945683))) (.fork (.fork (leaf 133603213631667) (leaf 133602945163427)) (.fork (leaf 133602945163411) (leaf 133603213598883))))) (.fork (.fork (.fork (leaf 133603213598867) (.fork (leaf 1482805) (leaf 93089501971846011145191444))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 103916265447573)) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))) (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1499191) (.fork (leaf 93696104730989123407855654) (leaf 101717107957927))) (.fork (.fork (leaf 105015642742935) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)))) (.fork (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (leaf 1515577))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (leaf 66524279119913))))) (.fork (.fork (.fork (leaf 66524279119897) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (.fork (leaf 101717107974313) (leaf 101717107974297)) (.fork (leaf 136901614297269) (leaf 101717107875993)))) (.fork (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 101716973658265) (leaf 136901614280873))) (.fork (.fork (leaf 136901614182553) (leaf 1531963)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94905178124558541550665754) (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562))) (.fork (.fork (leaf 94905178124557991190806554) (leaf 103916399583387)) (.fork (leaf 105015911211163) (leaf 102816351084699)))) (.fork (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))) (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 35738222026805) (leaf 68723839311931))))) (.fork (.fork (.fork (leaf 68723570860085) (.fork (leaf 68723839311925) (leaf 103916399665325))) (.fork (.fork (leaf 139100906021037) (leaf 139100905971885)) (.fork (leaf 9298023808194401697948) (leaf 1564735)))) (.fork (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 35738356244511) (leaf 69823350956091))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69823216705583) (.fork (leaf 69823216705567) (leaf 69823216607263))) (.fork (.fork (leaf 105015911309487) (leaf 105015911309471)) (.fork (leaf 140200551866551) (leaf 105015911243935)))) (.fork (.fork (.fork (leaf 140200551866543) (leaf 140200551866527)) (.fork (leaf 105015642808479) (leaf 140200551833775))) (.fork (.fork (leaf 140200551833759) (leaf 9371810785588751483038)) (.fork (leaf 35738356162593) (leaf 35737953509409))))) (.fork (.fork (.fork (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)) (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704))) (.fork (.fork (leaf 96718788228420168508112928) (leaf 1613893)) (.fork (leaf 55531042054213) (leaf 55531042086981)))) (.fork (.fork (.fork (leaf 55530505150469) (leaf 55531042021381)) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125908377247941) (leaf 117111747289221))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125908377182341) (.fork (leaf 7822338331541218279556) (leaf 70))) (.fork (.fork (leaf 198) (leaf 807167736395659413314345648134)) (.fork (leaf 14430052551) (leaf 15503794375)))) (.fork (.fork (.fork (leaf 13490512007) (leaf 15503909063)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 44535120453701) (leaf 48933166964805)) (.fork (leaf 48933703852103) (leaf 57729796874311))))) (.fork (.fork (.fork (leaf 57730333745223) (.fork (leaf 57729259986953) (leaf 114912455614661))) (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 128107668906183)))) (.fork (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (leaf 74))) (.fork (.fork (leaf 202) (leaf 7181393995)) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 13758980235) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (leaf 44535388921925)))) (.fork (.fork (.fork (leaf 59928820162635) (leaf 59929625469003)) (.fork (leaf 114912724082885) (leaf 130306155323595))) (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (leaf 121509793849485))))) (.fork (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (.fork (leaf 1712209) (leaf 62128917192781)) (.fork (leaf 62127843418129) (leaf 62128917192777)))) (.fork (.fork (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)) (.fork (leaf 123709085556937) (leaf 132506252353741))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132506252353681) (leaf 8855378520966094717072))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 133604958691475))) (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 133605361344659) (leaf 8043744303020015894674)))) (.fork (.fork (.fork (leaf 48933972254741) (leaf 102762974726248130400632900)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))) (.fork (.fork (leaf 117112149942421) (leaf 119311307415701)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))))) (.fork (.fork (.fork (leaf 9003002018649834406036) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 48934106488855) (leaf 119311441649815)))) (.fork (.fork (.fork (leaf 122609976631495) (leaf 118211661586583)) (.fork (leaf 122609976533143) (leaf 135804116066455))) (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 66526426882133) (leaf 66526426882073))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 123709622509781) (leaf 136903762043093)))) (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (leaf 123709622493385))) (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (leaf 136904298930377))))) (.fork (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (leaf 9150562459341049888920))) (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 51133398212635) (leaf 52232909840411)))) (.fork (.fork (.fork (leaf 121510733439179) (leaf 121510733373595)) (.fork (leaf 122610245066955) (leaf 122610245001371))) (.fork (.fork (leaf 120410684874907) (leaf 138003407790235)) (.fork (leaf 9224371956933029675162) (leaf 1810525))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68725718605909) (.fork (leaf 68725987057749) (leaf 68725718556749))) (.fork (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726917660)) (.fork (leaf 123709890978005) (leaf 139103322218715)))) (.fork (.fork (.fork (leaf 139103053766869) (leaf 123709890928845)) (.fork (leaf 139103322218709) (leaf 139103322218701))) (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 69825498701911) (leaf 69825498701855))))) (.fork (.fork (.fork (leaf 69825364418591) (.fork (leaf 105784551419033653416149022) (leaf 123710025195735))) (.fork (.fork (leaf 140202833862875) (leaf 123710025195679)) (.fork (leaf 140202833862871) (leaf 123710025162911)))) (.fork (.fork (.fork (leaf 140202833862815) (leaf 122610245099679)) (.fork (leaf 140202699612319) (leaf 140202699579551))) (.fork (.fork (leaf 1843297) (leaf 53332690051153)) (.fork (leaf 53332690051105) (leaf 53332690018337))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332689952801) (.fork (leaf 141302345490653) (leaf 141302345490649))) (.fork (.fork (leaf 141302345490641) (leaf 141302345490593)) (.fork (leaf 141302345474257) (leaf 141302345474209)))) (.fork (.fork (.fork (leaf 141302345441489) (leaf 141302345441441)) (.fork (leaf 8302034753247350751392) (leaf 1859683))) (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 63228697403427) (leaf 133606166798563))))) (.fork (.fork (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 133606166782115))) (.fork (.fork (leaf 133606435217571) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (leaf 55531981545509)))) (.fork (.fork (.fork (leaf 59930162274341) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756))) (.fork (.fork (leaf 107598678058756990325784612) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (leaf 128108474425541))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130307497681093) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)))) (.fork (.fork (.fork (leaf 61029942616135) (leaf 108203214782563847118798886)) (.fork (leaf 131407277777095) (leaf 135805324288199))) (.fork (.fork (leaf 131407143526599) (leaf 135805726941383)) (.fork (leaf 131407143297191) (leaf 9076870068535266394278))))) (.fork (.fork (.fork (leaf 1908841) (.fork (leaf 62129454243941) (leaf 66527500755045))) (.fork (.fork (leaf 66528037642343) (leaf 66527500754985)) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (.fork (leaf 62129454227497) (leaf 66527500738633)) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (.fork (leaf 66527500509225) (leaf 136904835916005)) (.fork (leaf 128108608659625) (leaf 136904835915945))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (.fork (leaf 128108474212521) (leaf 136904835670185)) (.fork (leaf 9150666052579048063176) (leaf 1925227)))) (.fork (.fork (.fork (leaf 59930564976683) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 131407411962059))) (.fork (.fork (leaf 138004750229707) (leaf 131407411765419)) (.fork (leaf 129207851638955) (leaf 9224444023324234498218))))) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 62129722712165)) (.fork (leaf 68727060930667) (leaf 68727060930661))) (.fork (.fork (leaf 62129722662989) (leaf 68727060930637)) (.fork (leaf 110016824868412175078228012) (leaf 132507057873069)))) (.fork (.fork (.fork (leaf 130307900350637) (leaf 139104127639725)) (.fork (leaf 139104396091621) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590573) (leaf 130307497500845))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104127393965) (.fork (leaf 9298240007368016167116) (leaf 1957999))) (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574767) (leaf 69826438291503)))) (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 9372026984762366017742))) (.fork (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)) (.fork (leaf 1974385) (leaf 62129856946281))))) (.fork (.fork (.fork (leaf 62129856946225) (.fork (leaf 62129856913457) (leaf 62129722695729))) (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 8892402629997261095088)) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (leaf 7852679219))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403)))) (.fork (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515))))) (.fork (.fork (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315747) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715)))) (.fork (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 68727597867123) (leaf 66528306159717))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (leaf 68727329415253))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727329415221) (.fork (leaf 64329148571733) (leaf 64329148571701))) (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661)))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 9298276040562678857908))))) (.fork (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511283) (leaf 66528440377447))) (.fork (.fork (leaf 66528440377431) (leaf 69826975260775)) (.fork (leaf 69826975260759) (leaf 69826975260727)))) (.fork (.fork (.fork (leaf 140204444672243) (leaf 136905775538407)) (.fork (leaf 136905775538391) (leaf 136905775538359))) (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 140204310421687) (leaf 135805995376823))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135805995245751) (.fork (leaf 2039929) (leaf 113643749955258445950943320))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (.fork (leaf 141303956185305) (leaf 9187586568371679461560)) (.fork (leaf 2056315) (leaf 69827377979507))) (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 69827243696235))))) (.fork (.fork (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 67627683504187) (leaf 67627683373115))) (.fork (.fork (leaf 140204713140467) (leaf 139105067229371)) (.fork (leaf 140204578857195) (leaf 140204578857179)))) (.fork (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 2072701))) (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 9335178535360133824700) (leaf 2089087))) (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)))) (.fork (.fork (.fork (leaf 141304358953199) (leaf 141304358887615)) (.fork (leaf 9408965512754617893054) (leaf 2105473))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841345) (leaf 70927023808625))))) (.fork (.fork (.fork (leaf 70927023808577) (.fork (leaf 70927023743073) (leaf 70927023743041))) (.fork (.fork (leaf 70926889590897) (leaf 70926889590849)) (.fork (leaf 70926889525313) (leaf 70926621089857)))) (.fork (.fork (.fork (leaf 70926084087873) (leaf 141304359002361)) (.fork (leaf 141304359002353) (leaf 141304359002337))) (.fork (.fork (leaf 141304358969569) (leaf 141304358904033)) (.fork (leaf 141304224751841) (leaf 141304224686305))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141303956250849) (.fork (leaf 9482770506747171700928) (leaf 3162371))) (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3227907) (leaf 3252619)))) (.fork (.fork (.fork (leaf 3260675) (leaf 3285391)) (.fork (leaf 3293443) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023))))) (.fork (.fork (.fork (leaf 3514795) (.fork (leaf 3547567) (leaf 3178765))) (.fork (.fork (leaf 3211535) (leaf 3293455)) (.fork (leaf 3326223) (leaf 3457297)))) (.fork (.fork (.fork (leaf 3178773) (leaf 3408153)) (.fork (leaf 3490073) (leaf 3244315))) (.fork (.fork (leaf 3326235) (leaf 3522847)) (.fork (leaf 3178789) (leaf 3227941))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3309861) (.fork (leaf 3211559) (leaf 3326247))) (.fork (.fork (leaf 3244331) (leaf 3309867)) (.fork (leaf 3326251) (leaf 3359023)))) (.fork (.fork (.fork (leaf 3408175) (leaf 3457327)) (.fork (leaf 3522863) (leaf 3375413))) (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3522869) (leaf 3359031))))) (.fork (.fork (.fork (leaf 3408183) (.fork (leaf 3424567) (leaf 3359035))) (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3522875) (leaf 3350935)))) (.fork (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (leaf 3473729))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3162439) (leaf 3211591))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3227975) (.fork (leaf 3342663) (leaf 3162443))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (leaf 3293515)))) (.fork (.fork (.fork (leaf 3342667) (leaf 3211601)) (.fork (leaf 3391829) (leaf 3424597))) (.fork (.fork (leaf 3539285) (leaf 3178841)) (.fork (leaf 3178845) (leaf 3277149))))) (.fork (.fork (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3277151) (leaf 3318163))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3359079) (leaf 3457387)))) (.fork (.fork (.fork (leaf 3309933) (leaf 3285391)) (.fork (leaf 3342703) (leaf 3375473))) (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (leaf 3482023))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249))) (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3506553)))) (.fork (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485))) (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789))))) (.fork (.fork (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707))) (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3539327) (leaf 67)))) (.fork (.fork (.fork (leaf 195) (leaf 1138823)) (.fork (leaf 9664782352) (leaf 10200743943))) (.fork (.fork (leaf 10201653272) (leaf 10469212167)) (.fork (leaf 10470088732) (leaf 10604306462))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 11543830572) (.fork (leaf 11677319175) (leaf 11678048302))) (.fork (.fork (leaf 12080021511) (leaf 12080701492)) (.fork (leaf 12482723847) (leaf 12483354682)))) (.fork (.fork (.fork (leaf 1105999) (leaf 14227767303)) (.fork (leaf 15301640199) (leaf 15301927012))) (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912449543) (leaf 16912539772))))) (.fork (.fork (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 10201686040) (leaf 10469212171))) (.fork (.fork (leaf 10470121500) (leaf 10604339230)) (.fork (leaf 11543863340) (leaf 11678081070)))) (.fork (.fork (.fork (leaf 12080734260) (leaf 12483387450)) (.fork (leaf 15301640203) (leaf 15301959780))) (.fork (.fork (leaf 16644137080) (leaf 16912572540)) (.fork (leaf 17046790270) (leaf 85771570872336))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 136349106503696))) (.fork (.fork (leaf 85772107743256) (leaf 95667712540696)) (.fork (leaf 98966247473176) (leaf 102264782405656)))) (.fork (.fork (.fork (leaf 10201194520) (leaf 125354526933016)) (.fork (leaf 136349643374616) (leaf 138548666662936))) (.fork (.fork (leaf 139648178307096) (leaf 86871887822876)) (.fork (leaf 94568469331996) (leaf 95667980976156))))) (.fork (.fork (.fork (leaf 98966515908636) (.fork (leaf 102265050841116) (leaf 10469629980))) (.fork (.fork (leaf 13892812828) (leaf 116558702215196)) (.fork (leaf 125354795368476) (leaf 136349911810076)))) (.fork (.fork (.fork (leaf 138548935098396) (leaf 139648446742556)) (.fork (leaf 95668115193886) (leaf 102265185058846))) (.fork (.fork (leaf 139648580960286) (leaf 138550008840236)) (.fork (leaf 98967723868206) (leaf 102266258800686))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 11677589550) (.fork (leaf 116559910174766) (leaf 125356003328046))) (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 139649654702126) (leaf 102266661453876)))) (.fork (.fork (.fork (leaf 12080242740) (leaf 116560312827956)) (.fork (leaf 125356405981236) (leaf 136351522422836))) (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 12482895930) (leaf 125356808634426))))) (.fork (.fork (.fork (.fork (leaf 136351925076026) (leaf 138550948364346)) (.fork (leaf 139650460008506) (leaf 14227767375))) (.fork (.fork (leaf 15301640271) (leaf 16643981391)) (.fork (leaf 16912449615) (leaf 17046683727)))) (.fork (.fork (.fork (leaf 125358553464916) (leaf 136353669906516)) (.fork (leaf 136354743648356) (leaf 138553766936676))) (.fork (.fork (leaf 139653278580836) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.upC 7 0 [6, 15, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [9, 15, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 27] (by decide)),(m.upC 11 1 [10, 15, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 27] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 12, 10] (by decide)),(m.upC 14 1 [12, 10, 6] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 17 1 [16, 19, 21] (by decide)),⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.upC 18 0 [16, 22, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 19 (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 17, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 23, 27] (by decide)),(m.upC 19 1 [18, 23, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 23, 51] (by decide)),(m.upC 19 1 [18, 27, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 19 1 [18, 27, 51] (by decide)),⟨(m.upC 19 1 [17, 23, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 29] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 29, 5] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [23, 29, 53] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.upC 22 0 [23, 18, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.sepC 24 (by decide)),⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.sepC 26 (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.upC 26 1 [27, 24, 18] (by decide))⟩⟩,⟨⟨(m.upC 26 1 [30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩,⟨(m.upC 27 0 [25, 31, 59] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),⟨(m.upC 27 0 [31, 19, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 25, 61] (by decide)),⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩,⟨(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 28, 26] (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩,⟨(m.upC 31 0 [30, 23, 15] (by decide)),(m.upC 31 0 [27, 23, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [37, 49, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 39] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 47 0 [46, 39, 15] (by decide)),⟨(m.upC 47 1 [46, 45, 63] (by decide)),(m.upC 47 1 [46, 43, 63] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 39, 63] (by decide)),(m.upC 47 1 [46, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [45, 39, 63] (by decide)),(m.upC 47 1 [45, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [43, 39, 63] (by decide)),(m.upC 47 1 [43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.sepC 48 (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.upC 49 0 [48, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 49 0 [53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 51, 53] (by decide)),(m.upC 49 1 [48, 51, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.sepC 52 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 53, 23] (by decide)),⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 62 1 [63, 58, 54] (by decide)),(m.upC 62 1 [63, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)),⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 61, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 59, 47] (by decide)),(m.upC 63 1 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 47] (by decide)),(m.upC 63 1 [61, 55, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 63 1 [59, 55, 47] (by decide)),⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 5 0 (by decide))⟩⟩,⟨⟨(m.bitC 6 1 (by decide)),(m.bitC 6 4 (by decide))⟩,⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 9 0 (by decide)),(m.bitC 11 1 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),(m.bitC 12 2 (by decide))⟩⟩,⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 17 0 (by decide)),(m.bitC 17 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 17 4 (by decide)),⟨(m.bitC 18 1 (by decide)),(m.bitC 18 5 (by decide))⟩⟩,⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 4 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),(m.bitC 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 22 5 (by decide)),(m.bitC 25 0 (by decide))⟩⟩,⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),(m.bitC 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 26 1 (by decide)),⟨(m.bitC 26 2 (by decide)),(m.bitC 28 0 (by decide))⟩⟩,⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩,⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 34 2 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 1 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩,⟨⟨(m.bitC 41 5 (by decide)),(m.bitC 43 0 (by decide))⟩,⟨(m.bitC 45 0 (by decide)),(m.bitC 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 50 0 (by decide)),(m.bitC 52 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 53 4 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 54 5 (by decide)),(m.bitC 55 0 (by decide))⟩⟩,⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩,⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 13 0 (by decide))⟩,⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 2 1 21 0 (by decide)),⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 13 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 13 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 7 0 22 0 (by decide)),⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 13 0 14 0 (by decide))⟩,⟨(m.pairC 13 0 21 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 25 0 (by decide)),⟨(m.pairC 13 0 28 0 (by decide)),(m.pairC 13 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 38 1 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩,⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 61 0 (by decide)),(m.pairC 13 0 62 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 22 0 38 0 (by decide)),⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩,⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩,⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩,⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,36243148801,37316890626,39464374275,43759341572,39464439813,43759407110,39464570887,43759538184,43759800329,81369497767947,151742536912908,327691245096973,433244361363470,433245435105295,433247582588944,59379265671186,332092513292307,340888606314516,340889143185429,464034445496342,464035519238167,94567933251608,94568470122521,376077273894938,376077810765851,499224186818588,57720213534,62015180831,53959954464,62015639585,62013018146,178140481753124,195732667797541,195734815412262,230919187501095,230921334984744,230917037920297,459649822396458,477242008440875,442056560644141,512430675628078,477242006474799,512426378563632,28725579825,398961164933269543421546547,58794086452,55033827381,63089512502,63086891063,34536232497912903700537,178141555494970,239715280654395,239718501879868,459650896138301,521224621297726,521223547293759,450852653797440,521227842523201,486039173369922,21745864772,25503961158,29798928456,21206896714,32174977212080062009419,208931102888012,195736424386637,477245765029966,490439906529359,472846644777040,490439904563281,543216462696530,208932176760915,204533591281748,208931637792853,486042933760086,486042931925079,490440980271192,490440978436185,481642737930330,552013629591643,34536448719079703908444,244119770468445,525629111111774,543221297156191,525628574109792,543222907768929,525628572143714,239722258862179,525630184984676,525629647851621,552019000922214,525629646016615,516831405510760,31947657321,33021399146,31410196587,31408623724,33021464685,31947067502,31946543215,31945494640,33020809329,33020285042,33019236467,26577834100,26576785525,22281818230,66311590007,67385331832,65774129273,65773604986,65772556411,67385397372,66311000189,66310475902,66309427327,67384742016,67383169153,60941766786,60940718211,56645750916,302267762492004626020765829,274910391472262,266113224183943,266113223659656,266113222611081,274909317206154,274909316681867,274909315633292,257312835670157,257312834621582,257308539654287,556419732115600,547622564827281,547622564302994,547622563254419,556418657849492,556418657325205,556418656276630,538822176313495,538822175264920,538817880297625,279308438048922,266113761120411,266113760596124,279307900653725,279307900129438,279307899080863,560817778692256,547623101763745,547623101239458,547623100190883,560817240772773,560817239724198,543220758712487,543216463745192,279309511921833,274910928015530,274910927491243,274910926442668,279308974526637,279308974002350,279308972953775,270508584964272,270504289996977,560818852565170,556420267086003,560818315169972,560818314645685,560818313597110,552017925607607,552013630640312,379611858025047785011482810,275657520292919820109484219,295012731564574974149791933,2525699939344351588941450088639,25962752021863400147132925538177216,27451673835331179581635,295005647204103767823323334,25962752021863695240977312612389063,311907879299243541086212297,23909610725211147210954,4026765516,10469216461,36780085455,38390698193,40538181843,44833149141,4026896601,7248122075,11543089373,37853958367,38390829281,41612054755,45907022053,129756600832230,116561923903719,116561923379432,129757137703145,129756063437034,129756062912747,402469848453356,411265941475565,398071264547054,398071264022767,411266478346480,402469311058161,402469310533874,411265404080371,411265403556084,31289353326164871090421,394124871286943072905269494,33945864629959086248183,472847183614200,481643276636409,468448598135034,481643813507323,472846644646140,481642737668349,226526510551294,235322603573503,222127925072128,508035851194625,516831944216834,503637265715459,508035312226564,516831405248773,25962752060549764190503219527389447,2525699939344351588937154498824,696978715159895089184689961613275071385868,110874169613,86178107662,37635807919851809476880,257527913381994995692802322,111947714835,111947911446,110876397847,20203726429766389912307142815322397,295012141304800008190693662,473913975381508598435877151,2476177510334555939557612818720,494455678061052546466844962,2297839181240535331792960917796,295012731600610359648588070,2476152119350389026202514690343,2139382855178826834701491671336,113021456681,116243075371,3733781910583041524623104545069,301056917940763964056211759,461828554846805749273661747,85080409585223917500413821525277937972,31288614639056880046390,85080896343200216257398988732896514363,102823137597,102286266686,113023684927,110874038592,2436495720376259463441191375169,297423793991242605182685506,28042366043830084112708,229723062631056051436032325,301057360662582140735721801,102284431690,3773395991840173693419877044555,696981374102783336584288512231770890441036,113021522253,2466273990020326973536880857423,110337495376,696979375635865440794415236090395668844882,66464969889521584183671066191439466838,478750269027835068952154455,484784271504135513069195609,3819501137640591707,295004909280271238586569054,301050571450086497807700319,308304126367774272855937376,2525627403204806843238224007521,113022505314,27747218134252147839332,3783299521305122794240196153701,8600633083084024076584563507335530,308303240906006947791933805,470287788290532664729211247,470277161668759962972721521,67797605706495997883648211980384342389,1881890119114936044387171766646,27009186215327559356791,461828407236833154376339832,3763492480381354750471275680121,111948763516,301056475002715806500065663,3050424501049752422387882791296,102286004610,111950074243,4129922732009881355041239863684,102284038534,3773381483992414502928971338119,3525797111177821447951515521416,37634727005355653271945,114095001994,284125610047548079492993420,3723878399419406515654096589197,2357267556681259363553881133454,308304126367774272855413135,46773449806549502104435078530350984275945695023508,1881881656486534708601947722135,696982703330274003277621201394617241899416,302259054529800367040696729,297430878405763610013012378,3050428136091370625695795515803,2436495720376259463441191571868,2466273982050450724810612576669,36749283289814641971616,302259202175839138057359778,308303240906033336071000483,308303093296051949375623588,37634654943360616010149,295011697718145550341771686,696981374102783336584288512231770889916840,2495908377567178661045159596458,3763492480381408740881655828907,302266581756288516842918316,101212262829,29856974740725743986936144111047087,244588337076039802588686110225809772976,3793203039553154298817187156401,308312391481982579375968690,4120019211105230444888229417395,24989077542822864908519858592584116,70456386216624323759461067773664432568,372358007887384040822149562,297423351269384840449135037,461828554846790351815905727,59818018515166774244110451217749119427,30992789678531565876414272769593796,30992789678531565930457468298039749,3119763659362643182765442077127,301058541254246842370396618,4288379048182891887777912721867,3733781910583041524623105069516,30506011848043778176238361639555533,70452816175774495827795735522111001040,297423793991242607867564498,479958604479581744309408212,70457359891139638563532955323616924119,110873776600,696975387951878086046353748768250269405657,115168023002,116242682331,3773381483992360453135567294940,3119763659362643182769737044445,696982703574227489305465605738508566008288,308312981777792938081489377,461828407164757958756635110,302259497341767518455140839,30506011848043778176258149627236840,3783299521304960605267365433834,295005647204108173386584555,114097164780,4209150892753042071183292895725,253228318989209752806616308309103350260,691534197451419366315262964140858274222583,195868859424670205243167224,227305210955793596409876985,276871759909884336914338299,276870283918123871910334972,3723878398533908688737902825982,116242878975]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2337303054547600588434301009123250444251516693145445469392323838193199434984472017088193116326811413883515617978292485975548190274494110325875250652862773526243275535783656903602754058074076564926408061513630763615115579716405051701018968404094022627654931818490867768120109820237481216963609786423852992718914409581096431341344358562754641313318432796697238753257404332708235644133278401418080762602705261000818803972035242649683233349877579265689817328368563760440870866993130388053814163889752260601518484249535557528640852993466437809204344463298400916171359021197285691585594007045143387191553516753242454485935781149424301477095507775676578375785322993184768517504573127061949817596655048768695665051696056704151530484571073312218208682790340358444152802452979556108245476833344733660381403603359167552422536796097403604549068107297637742551911516300674707091583492196952770817080947763877793029601259308773592268310459548092332597115293562079060388080173439518921881238741633559829206329666852908673223636758536317661702649466360335308780662567702835513750448904554770034827197871062986133875299200827223714475698456411813436227890470683201663310181510343621512570378475624540470761596611924795771862057900123984413068431853678868998627548848956892532350233873298286184818018023679697275414927059352736852806610830291792050681914833686384778612182207572399244847360465327195145613744745947857535391313994081903592260118435972635178342247146237220162308325520738917681043011692115154967208354372677320750376776625258822921268120998781244181374564031742927104996658842288415828152079065424353401824063087784793053007032676702367453441386735284901672534177645940989220594904159533817181018741472829356074920230719712855950554946289233237791201543866934920228450132076712515503938752110846803550872801947824909016032831115639051259228146665128650320074134793498345179031476422981198455372428791968934894372052291543411929197520907896354494221795573272282775617882679465251898277913405829647599436607608880690867165904437416142995153248334734682567785687875271615420850779188159809709928790415687659613418935545856893069356291175493128213452946738877939458816138446245596731582101059810061624655688109857526787090253527498387721293069137430274072504687599993309733801372796546842809664635179321070296487986784327178323693993429180256159880907425935714595961054216582326357826961433458458042873441033654251464661024465944186586767097372466942243556101261576759521159550836623977818688999063438321566602957845547020129458425632406749026253544080990728442715714914553974631185265370170005644391581752449820413951524548046710139441140325734944180576633105695455358442163037275933428727897175455494076138365585994070794353691298298190058833972262338591550416642105056456757230966600266112609054596173537087366742618643466960528404376345531213659759729630722277824816287397531406492051638051649296910438256705749554161645849530387239902787675876563764849635416873952350076141161896864732270199576759663676287118654832479277007832886276155777648984532646592507187235456198808491831021885710208878275774526335865854955675327968365176357949165453117742355539343721937130716528142380435104400836849500869773461480832100449866560643707107345847040092734414173805036862349594079433027121303759511847166387157974046071531787959587051183883677681228979488951972808052258545269906537000427941356163523926465115443380266907003731739306919734428266493110556978797430502077112755840907097065638199824958265369067947983077242232623194142817257733312901954724936559609683362334883024185219076197000281163595238646563829460758837464744436602473320982198270210469281413797199227649919183634206485266697122570399077222452675702686793605358622825847155977153806437116440950743844232001508423653274686621837307060725388771959973754879825162414916415618424908603002403920100285653116825750596783431393973503029532128481057711539359619138591244923556780559807312598428513850540904286887159627824570458035535012268150158970021015813026671880104940099711761796586187251761315287443713551563366838740832431612464314004973579953817650800477581581054596896115058054732029059434913197220009373276677257058951926304806809477234485632828345944155455064139390155383204112768437334884419109980049800209069307592104954763566645250)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3763492480676610742045980365312,25962752021863695313052498836361729,301050571432061101766021634,253892933046530587658666959617190629891,102821302788,36749283285420354081289,301049685988345562901713420,32027223089113253712399,30506011840789780536712618435154456,3763492480381408776077034000921,67798417171261757632956485501488140830,3050424501787622185336264856095,305885979562621034839183905,114094019106,4080405121582948001594859852323,295005647186089369313841700,302259497341767517918794278,253900692985116129179111976,305885979634683029876970027,241814238730091270764696108,2268127411667032521142139195949,461828554846790343225610798,2416716485041508486718147039791,4169536812676645655884194386481,372366714822651027402134073,305885979562621037255627323,295005647150034184015811134,36749283289818937463361,67797605706496000835523644320311874117,305895129976429694563029575,34831632655246777520713,1328621887211119427156409596718410164474445,3050424501049698372594478256719,111949288016,2466271563903663596975080739409,696981374102783355927101626065837685215827,83086648750900355681845256572353122901,301057360662648111433388633,84415795448678549124482310457865507420,3723878399124258614864468775519,70456386216624325530816945786311742052,9317956058027188911068416241286539404453251273538647954024,32470161148251430589034,2228553225847625515833628430956,84415795448678549124518348053125010029,454574999821002989960434287,379620269776376397172642416,36602447773617727246962,26043881735241000870702729293337209,696981374102783361978372380764608531010171,696981374102753647790356852824752967389820,116241961597,2436495720376259463439580762750,2436495720228595412469614744191,23909826915584906826369,297423793991242611088888450,302267467254038449236808324,188614860271684261275112069,33649779844097590301319,36601258895891119215241,23909718829193849737867,4540129834176254606,23909772878986988360335,32321614270791040504465,15416493386690639906371913330037397,2436488466673677744489534001814,37191554706249824998040,34240472037204135482010,32026394321216353145500,37486702611429177889438,470287197922664710911759008,459410703171527897864082082,85080896402675740690495679971961868966,2466254643221347166923028042409,2515784337298990773598057009835,2377097571032919136386000229036,2515784337298990650452754698925,2377133843235266624492458087086,278084522940441686430323376,2466258271770738283597288837809,2466254643222373994235138282163,32174472690159508329140,32173968282603196322485,32174472685761461818038,27451601799733551108791,34535655966782998516408,34535439789602838221497,31583672463447323906746,29517529023204852634299,30107896891158669955772,36750039967126250623677,308303831273912288226480832,360275538129065881879253697,360275537912893099765469890,340930363327552033328272067,442485446296811935570006724,355439244482730615270085317,423138205676134613663027910,20203726411630140552030784188191432,308303831273901293110203081,406213243949297436000260810,295005647186089374683271883,308303240906033340366492364,279289906697023172663087821,297423793973223807016080079,30911660032861337989466484223644368,35049271596843900279592537636475601,493256788495342665231176402,493257378863210619048628947,4090296559280619463344416559829,4209143638755366494641562391255,113023029976,475112864947218479671546586,475123491568991181428036316,106578481885,484794898125908214825685727,108725244640,489619974782594029768020706,489630601404366731524510436,109799379685,109798986470,109799903975,282920816586768161509872360,282920816586768159362388713,282920816586768155604292330,282920816586783554941096683,282920816586768157751775980,282920816586801147127141101,282920816586768156141163246,2317687329479129040465861415663,2317687329479345213251196424944,2317687329479237126858528920305,2456355958758781233551977091826,34536232493501968683764,30255578934535570723573,34682797512225863111414,4863953572553265913,4863988756925354748,25680714368654209061631,23319495072034088424194,25680678313468911031045,454574852247070182097589001,4169536812676645655879899419402,2416677798529620899475105157900,18661797760679285456988463264830221,424348016777308802272924431,522736861222880464553241431856947595973392,1723408403692193909041206792980,285340734711818994744169239,308303093296032159240262432,147558425673965295969854280139795206946,91354736381896747768182624607240354552355786461991,4576066273292423977,3733781919733761615448401384234,18662045397050225903738977455575851,34240472021809630516013,2317670402008627025684533744430,26043881732822558899625518589285167,308312981777792936201655088,34240327906621554660146,30831778316589461103425851427263285,2525699944067294602927847084888,460619628919076135833965401,302267467019816075650634587,85080896313483610685307660605618066269,2416739461273719753907621892960,27156778182317086839650,478748793378407555699512163,2525624985795799388758018593655,51628966326580873528271524741052907308340216998745970544874427,224883226236867782588109757,28383324403065613734788906261872318510008373338373621381496272843174712275,210376116185319447156626388,308312391481982578569745365,93912230453643672351353402086704949745236241683454,6253312223608582829888927892266835793353286122161902064639]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 6122506802423287829506764475621783212964614648997516717791437781605124330775903476563994979301391239929905380989471735037750300705742630673404698405559011645418144419874185270429881830372776495581647524729515016855588544196694627898349761016561684771190769465307568772770761314104303200708131559028729789778409099056725523443914770499449835990288017138251335895845187638133516492657865086828145488334401108018259131139552135536656713471779882290039258299512678071248915515176036414047045944044208335838039462704563236685389240633335319405676021308081976747925783992362497338179389580924026877941276650931365476613688213449854597544325315463989058751201476876766699130110277140711067053146008123909231757494115940006915903549183217190170403811454369765588474385498588548277911031788364255170023667451598749192758419988303460066253569217210906639495233809847360433651066419181244809550851408013687453477802354187857484301496644254512107471658519605656824058567001372753570760689698121230728240277830285418934014513745396265770015218564881012555610375131486586885360467378346028407614210546988827576576965725642023611068996688841793389672328248639370418242685314079718243919902885325604016146960863884001822136023076229936053883645642252820054096554806337599604315017297679013319896610017814803605479673971763459498524004795158184316755967943180850977602361263927342663747964629584458845112942832905322886435023832959969344111749973879230943694423359691086843928474544170475382790700967601538572389226630222865625813551814443760046339943923790592773916990294239976686816467403325497794097014319558380910775744825820250387021604247638413913069592758002433218881480579918452985048789637135311630182600861307079245978655412407482012491382321920756826722488757193189912132780767210308665507696105553402632039583390828707836480721743160728224911903103826123053044474049945952469800815118984363811606005735346724737857489916734887985463755730335085706148456921214881694015201510315445316628268486545223276485640094183934834192813489369958002408760664898128960786065166112669771785737096842749146870831390700856707319797658264031109155749747505498977146485167403797150665071913426484275376770742365961005313635610603693321506161068393860226482478256877132296018106992271067214195212441560328229858434573918499720614560869718085279455430034916372414591968355967558867802335771703276528937497589094606070326124826400969480489486594510912443291753580489250316023213589801257768609479187901175115040220973357234302488135159637775862413467234952731447048971595646839073752483141467645777903295570201479619672304746328283456028501496550255952934035437047622236388342062801396619360446972785198918385941898738524364062788019267167442585684113769875821472514660875927078839963200397510921137743366336901499503019121212209219113845741033351456880309096973425129343296662799448182295642516465242918670287855115304349657418952514788699767963020069462391859154509963158228294159998144393525510433182747216664115735448943416225669403336044576462834400764392836653652124771621026444633624803390449274644891642106724807771354943402200023995092076747639494441965277027243325683827888060008881720409119332884733954119492227319922943894771076351588094376130891923634570733803923627454265084830741310143383005115873057938406845049267694098590203361211171890168454146767850347681504226683080149416174562509403676550279478288282663797112824366237094803256679146054855908317133300306997246350840748413716863698140319373720553212396174250845775889760775558154753525687834494882324358608595579908130484423237922395773314630092616057790019555390354005036022)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [162184964348604980624268238839980659726,264782796933714012697236496,308303831273901288814613521,2466254644403037672546587513877,769327895348585752147964668575237650987173062917362748,696981374102783355927101626065837685740605,224883226236858984347604034,3842681951956134581177951196228,279289906678997778231399496,1812561850579875405708351378510,36601637270827585770576,37191933081186291553362,32173968282603196486740,36306615475246240863318,286549955535098258517791832,27451601799733551273049,3109858921414632362678089487450,2337514919485481402737951380571,304672329250560599309292636,26043881727981984815934859117728866,22392978635996709780170508754621541,9612937585880030404177053209725538007038655396531092526190,117291216067217618419757989511375169434893341103234,10304662541231287863867394925827206,380168002392596665094567311982422365111180523290694797,3733781917667456045622029194382,4090308651047897095822404162703,2307797108824511213115429229713,2436553755900015493231129433234,154209109447480760370777677456198210707,1822468997229237788991648175253,2297837972314715717163786212504,85080896432399607344587011642351162522,45677323562231731524274072920384882694458347558043,17363723546047054487551114667234460,2238416850724183394544560215197,37045314008291889779871,2357267558304572857436169508001,2436495720228595432264582239394,295012731672674566862410915,32911838036754411623589,25475914766627096899847911732516006,2436538037945628872629344212135,276877220776704463463421099,276876482852898336196400330,164178806342230369147424784305559049420,144902403591351316127886677234905126096,15172846946064592977805315045987539,27452052210267646137557,1361285005047542407635135691335782567384278,27451889966313866499288,34831632655242214118618,2436495720228595419067758449890,277154422952952319775224271699652515063,27009258248725089686777,1339506269842891821955375832548627236918526,35126023839124121130241,85080409565393908461938744081897002251,297428959638095568348845326,696982703574217583366856150860193460917520,10304662541236600580203819610641682,2357267556533577324573147829523,25962752079892577376412466640622869,46773628212527706754082531005969578700744889144599,286547741313379242513241374,34978918342278345528608,628608254103506612568437919512816461300472569293975172124856489255,696981374102832883207163850541287111136560,3109856503562993133419739551025,10225193418219527299371861103900852836386578946086748230981,28042438110221288936775,3549179592655148361,2357263929903800535059519706443,1372175367907459352772892260992396011902284,2476166622032429292946103637326,1361289658887129437629985866436475190383954,31879811277092125316436,1285060426603059688532028570113119282402645,696981374102783355926363648201103472465238,85080734133492979066594167933251491166,19230042004891512724025267222091103,85080734113695610434880810926969328994,259947093583189105867265380,3819492341547701606,2436561009897618968197820126568,30992789678531565876414268742538601,3050424501049752422387882268011,256315296249730074923406700,2297896001934901068053290816877,10348711021246370510237513185334371796296537456,34481304692310739782954165007095154,691536856231969060364920366684918390986101,229723062631075845329589622,46773494435282431077162269135135054836240686585209,1782829525577892162237975369082,188614860848215382859584891,2436487257009826217531498337661,4143813095423579518,461828407020607583086941567,3050424501049698372587767829890,18243686561005654557808087485114705637470836103,388084079850297963568534920,37634727000958949561738,195869006944570802757834123,276868955662456577206392206,3423140386208716176,37193104124854432077203,85080571794990405781694210867874370968,10323273131373531958878941419881065943535282471914682127775,2278081712620871291992487630240,17525824341162468728607610947966371,261155133526676654541411749,20203587747832137356028714482013606,31288920883831541241256,2515784337298990635059591910825,493260478438632557954405803,3723877189608053051911195858349,2297837972757563686720450598319,34535439789602838320560,93181435038906418754085299236491339198675286889909,30506011840789780536712614946051510,2456300343153096226788343453115,85080895838114635599865756829499790781,11329775021286607157360113760768518381465114093,37634781048553328580079,8341475164683503656394327512233637939663738354,208709485208534957697089971417544201720,2525628612425774347648218928636,2525669716493522697843525490173,2228486731237333104179958814207]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 823975390619094805934813774119525515898926012511585040355235229241889319021889998330305202664511507590932326103892056250110961875356461601086652004510197462071793614688724098269667485408704046436535497629678799488696436568246114949693630221801786250609251222324239041885897447117568927896260276098902133241944566420152315970747094948511084220013056852580517023011667091504088527530073567598439785361942041461659157138527448549750648848415423847731564760190683876705937228636467141467700310353818929613374876837204369897316555395248332927494213686375707415988847748807474995470062595062989180048514330501953470524631476719431242157108746585807543678538622868651400238649888424502395428120686976570218961081303388172535196397083683955608886660325561745561800111920823571952311508713214349960959256452691272695758873401829584589343193434900927853904603540139743775839829295407985363762910227891761921936542390719627553065685984839962877054085656750087621864125440516216999338583008825698408843534433004480067716228468694218520623390944392728896480885161927641178030179498786030943954250410116862649508243827640786009290367742476102601073063786136146523515492228325839454602858909624805901806784087191551129357814703986292463896967220350373003854385640756618068238939757927757392170572746617936670950407770233605917098565309010005939385626443065359459144818826341319870312189645031128215745688663268947148857790676584300424942421812304176972058173958930490649615791716514936719208492032884849630022272756771687364045461004454900288707465810634383821971955585703961827111915219075553345640141468383866030973819312762506146031422352122497584222636704877843707797501155301487392435963516303362082348717458991723458158329398809999416309131760377771195304983839541208787007608695771950661887660742915425134128301102719202669186095573537445419476309307423371655066480970410372704348120631331231993759393736625398209797010328911855822144671151560198996139050697390075013453721500505939810281233576915244460285074369956507665194184085145848836248178229733795179447829135075755875428581621125092594517294799419732075946083977620816787822777167768095180724969774392756190668662991279086948508385985171262616417381742111989673463255021836013935654374752888387565184242816876381750262874815338054316717573428878133114613171234405974364465440366740743133810219777337740306034638391168037256207775459361666904439604482423147727638750724227573536419331739515698492716674432820905280373652331722496974376253777406033964235805823923672987467334828597959619129815018187836372025633585241646594987808762153073358239256345831566714548237353105005620722950335084789253200910413458843677457705263673262926159126965956289664307613635658707541636760052785030819078595457388755523587581393382728355390867435501316653807742663479935202249180344395349523334961745783509784754451559458070176588780361137454666370465167333960346007155347823906036905063798401052087203642139993722843788627671857805597623990630465611271188857345648334451195509580821825262183034419239670842122226030727200638042773416261431494970404784494925428912882512498676943152112875349398433806509837533760839250221533442726125866393934202091611709454843552966742372386938742692349585730537692943671131781854481563134415738151801690951562451410259764846574430543826494969802596618041802565761624230858062456646319638823803600925220220351668107154801137666753613)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3050435381382074904257051629080,36749337333015270102553,164838876416803102332665157564029081291,3423138174298003148,93911516530310284325601901544121922647966916417234,1604558906218305766707298178772,10304682343441378528099473394308826,23909790886787887797979,305892768721132856131065565,2416735833167915194939288622814,44214974365894249751705042562472903095274088568545,308303093242002159461766882,4120019202840080170391631828707,1355848464654430051045276923774328571303653,3050387024349290319090063021798,305891440483358999166457575,36306507388855183972077,297423794045288006176937713,302264220284781517201020658,238184952586128548187150067,25680714304861597832949,2466258269556318346819215955703,25533338594227804313338,2228552016921805903403476588284,36158428903343928514303,295005647204103770776639232,30994037593426349195068616033834756,257528356446190115056555786,33797732162838648166159,3723878398533872664338930374417,281709381649664939238496027,226094661642538874787731231,1260165177169609706096111527340017896493736958324053793,223678285904993688700589858,470294576908542163070752548,2545513031981398008878019090216,6032620893468080219984429879592840295498494814202958321452,36601078573765005842228,243021246520722781740603190,308312391481989175639512887,475123491568997776618755898,89892877894509108081998732162947393482430710945595,308303683627873510766516028,3644784427818549221708359276353,5575845161403293275908102450942037030537992018,10142403264407387631154403240318806,3065356290900339757979852379362774115574232455392732059491,20284826335851861729320266833139556,37634654943364911503205,3882326258719940343936451811175,290177469963009358474123115,2436495720228595432264582240108,37488324131594596030320,3297028587833333617,221259843537527143557633906,4594082886394812275,3927605124642084724,29518339688731844581237,31436639006588096059256,228514579046659712009246585,1604558904890050121407663052666,37634745028553745962875,308308554216915279507199868,308303831273890294772242301,295004614078322860752017278,20041358196073042856597324762584959,297430878387744801109088128,459410703171527889005483907,259946208121428378947196806,279289021235282238562310023,454574999820965605759784840,1881896165367509754192568358793,4209143639198070324804252407690,132938216022349793812399602693749741453,3783298311641415384663353431950,165508034338067274143234313648702625679,3723878398533908750318340183952,2990941722028486155076035450769,3763488853161210071018967537554,29856964834787577992600495460947859,8600633083084024112648552952436628,19797969280835568923860868998010773,10304702164991478743359784409110422,33832327020622881016240913838643095,1263270388335738587675477683756637178697624,10385831800987052239343518724790169,19878900793226070776454078152873887,20284846158609854566378692655388576,1388518230010332960713868449284855203501985,83086648750910034172654521025814075298,84416120006802767036113277992681084836,11374686894397593926383076676613138339926513573,490041835666744533217854950847330830718887,85080409288071160260177547784528467880,14317775398827192630992840816747663542198671273,5575817938813371564616359048522071755047770026,1248192555934793988723529972610682611881254232887859115,60664682252001687756168255950697324383790985523155014730848181,305890702577699229794441142,1842276036823921285408309909435,2139417916241367092773257385917,2228535090779325331316591237055,1383067065512405376094352912951174004348865,308312981777799533271422914,1881890118967272017599482238915,1743228743095197694121862141893,37488323869906533652424,37488251812312495724489,461847149182795861154797515,307104350925728376260302798,2228535090779487476296339363791,10304702164991035156725125017769936,139587679539010991618061380283449617961382667720659,10385851542738602978499239236573163,430393531643407235837728749,305894243703966059134752750,158192412048087556540521118793806518255,25962752021863695295038106232690672,299839283726515924628969458,299834856075577276946225139,379621450422038109479049206,25680462072496139048952,2436488466673623688094765651961,35130401162714250326662263813969914,2436487257009934310518014187516,1822460533715320677875035838461,2525695110135119790055116445694,30992789678531565876414284849682431]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 26970306537521131111733169132260028909545127150813650519027880176411453921153464040683576639690069438865527058801743797043565018919375086431086994507564236019780224112607701316230558282285486463095824691757247809498570678888992861560697721016930256977462786970669839751612972213815263709620993983733601277566207687105468221835441155230369853484167257963452085097455581563190524248960482608966653526861184079272327791246513859606579663849835229273982840104944736945654779366574431402094393388063131754798741337715548104911932202602983353105090575394185374837880084266186089095855128733029461120115949979439413875485772895654227102394507965133158888099240556267456017934511065664399176987245183190544049288533049328128604968251473696100802214055526166027397433332352585624189801876592547417359208548279553698417191554310455541020724686854046707251705138815953015860638305489903810518201996769952118766735810245146724303554834676669320804696858184311379992250010953570802844764965850864316563675159355989442190975558961338672447475162846996052440213307654025407023333981615243144423519831302654782741620697257818306829857206566640832919564910074059358802444275257037455758754745870600430740454052594210679353370804933304353361687300751054370433326042874967815404719403609393023572794833099558051756866717655059984330342660332225771312774813452928921478889294108593834021902459942770985676112023153609624837448849186978964594379987940927307532734962311228643084882150569411092287468851086841996538653027869745007569185934007361271566451560929220486629792504505845588827813594287918661342064349573837658527936930433191379728981152029269561966938954720829537507605415331930480140090506962413500010793321484325921842359940478001857793123204936041093113357984498917101147727663241993061781893102907062212258396301102648938602978478061969868670612083018454451629586636299654660923084700007828362027422926749412065870938456790114031120676163360873578031583437297421201635949952833876582256261491050382387917423151902495312012661710282095962246510088560026913987259047458280178342111826296335157726844150532578976693018170310265557524954166235452936721965934140919854641392081620843690553816815938662254857177548541967192195283663767050637553715970356373259109631551601204182350451089309249417702721171294240555379025937892451056099296782709555742836052833573423263773113985666874599722538384591305907700076358858126092266082299179836309251772740111822799921729915177690789875537476267161595629778775236843928370377834558007308952373363806937193241343398571438949326128651480926883873194582346153839096728187705890511563585798140112620666968051877521691676831344792710123589504591399548881081328252637165199870220392802110374006369448908443769411989722088556986380600945061084703900558828232969151046322007913046632092849162537021525382310864368802089810018538633409464927822780623026121951421473765464302486087692667797148437692729626591900394373926680981422424603485325026332886208298753615600207397635461009524688175852238070974911546545762045891828940190438374153554057002325541897981193085059988060322441644241798288091216325178486864908688428189616420093104580765298481710779006081247857303504780388437664799371725940679351765761344045850126096322028445599226950757711124902900923767375054111059318458774067324070465739815444718923726990646963661476157869688601836155428833552900585774158375374815977)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3783299521305050719057461843968,85080896392775852466423853477723969541,217629670238307300341061638,36601583168240442185737,14037101340155854333073827189102603,276871169560024181851691025,5983569059884847802047360985423009488280213010610709403668,165508034357877941549259241934612731926,25962752096817538851017276697384985,3050424501787622185336264333339,36601582976923270944798,20284846164660830155138099798448159,37486918810581583501346,308312981777786339131889699,696982702843971547809843369277776825292840,165507790493521178977739732640456382505,297422760703314519340652587,2416716484893934514337260673068,2466199027616472814692344633389,165508845664166816708965192033545099311,18498547963760391418614599689312305,494463942418609938515957810,279289021235262444668557364,275666523384999464892766262,301050276284162521898817591,2416716485631804297076852037688,1388511583788788598091681290216610053625915,3842681952546502449131768649788,6032620893468080045755205312399306940441433649414415456320,276871169560024183193868355,162184639830051325739460424228714715204,2495904748870627799805664827461,473913089847716669783808070,2525699946428766116524559079496,2347411190672011249870581930057,5149955419768603067422090406034060829540010251736688938873738835990617,301050571432061099081242714,849415240650838179300410996046792847661148,345601030226698994749563647144771905121712094961596367574856335414973031454822,3525789855851890215112350799977,3783299521305122741461758974059,37339579100177643247724,4209143639198070324807473797229,191033303629931729860302959,1154341476655569414103157824725302944864370,19392321024681940533982130241673331,28042221911050895464568,168167138960651728249619930630592469115,849412585440368900802466848523251121002620,3892272080959114297225393608829,4011114324730510803615709534335,4040824896299801541337764731008,3921982652528405034947448805505,3971500254099820245943413774466,3852658010328423739553097848964,3892272091585555908349869824133,4050728405987642972412481509510,117292464925288271272839993879268486031638643546247,57004139701066619050608292713352076936820346263691,57004139673844027181508324834983559838341248784524,1260175407993308677785321352192424036260568144772536462,849415244220879029128342661379044401092751,18243686587591431824131793075525755283320281233,57003961191643238010352852157888464634633917700242,3892272091585555914945060542612,849415245194553544443146553105021904558229,31338357219341210712826240653032033523298532611226454116735126,6958513147102858533107863351799659129135634584,3825492039561880499453583271607204570624048721773595924633,56377825827973983312026,295005647258153567938287771,37634654943360616011932,227304768017763045266856093,308303093241988962637879454,27009276309283224033439,2337458099824367543779434043553,996465749962644021962737251069021739817125,2337514919485463383940321646758,19959772942531243344146863953221799,2525695102903041231291102730408,308312980876996044913449131,20690494282981713766736715936536748,85080896392745624008163101531878463665,25962752079892577376419072032872636,25962752096824622490822376517245124,297423351251339651318585747,32765309057824266590614,11329791360822150714290878938725269419184495002,30993245275525609588985824818370973,17038803907059098732656524409868955854112233887,30587597083452576180506879792650656,188613680256594665448282529,7700179565895803602597160531975787409164541011238652615075,221659359833309403145963771750167670174832495716726648912199974915761452751281,1822460534305670535827316447666,164844068971187020420266974388265163187,769333376291936173154880585576864951373138959679756725,140914070745162288867055418536844499382,849411252804551926388766871377462176127418,4040782583748739252703300098492,7699724552201284989216474235856786497996935075364987869632,84044819431615286290853074302456284108854720862658,16815458862395420647613830927671497452791634375,1822468996195931855299094813128,149555756469887555976578540408467757520,25962682755250377395123677681916369,696982703330828664489175043157039804553683,112906711166117936335789860803308149862107585157593,11171702443765999640127226838406191272156531348222428614887311197057332121344255334894,33822371261439059488733248896465160845295237637365768341635471058743864273596040162925084080235121986045426735615]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 23140870222950215212968209951746863317503184552858708222104599475010295482064467961289424446334619477555702278043274872681263243199707105702752592742221372500911563686990311202184624978589180576764578919882102865092936279546871164804525200501995761238522659539414598845543822852925175564836147481754163574935284996050305298966695064220627252486628398729213088126302711167925192685863831044319483736232772049735466242777165601559543819702433203426331982659510214888434033741297572983287603042088787827056824491130006921460272973012885761292490957632259354569264696176165263545305169314203003891005665481388218124173127190290863298865718663184148019601393198328996323463650676523489150833845076312879043149697908114484823565606950253021402561330880331063204534904595693978754468472912414648567540476072134600877201239426580095159763416793684078210153967745420450821934073512669742101745371109771720464110494819618676252380042197577930641651078807068335030914691871900044312916113791182821642899126575472036464601962483945833583982331336831472218439306160102835532541893094037487523291228289770593440512826337187390512301560328458069984338987705590649813846645511415410446399200033764496129061320539702566663865222485679477202270454136278085970134605221263940636163876723608677841625589252614719309490937140647923372244334609958941367387237352481024457579089914166984648692321978794590430986130107592501104746625260983920580559868262432948159737774599535911337842494677339077270017588526828730096820533605495975829401083872662969969984643745580977708417118511526257526724749691432613334594597817547127734228079802257407444573556038151323020448923663812986742707071864489221780516521365872026228091766200598722486877721958098760727344327623040616024202228875202463224160787989762114248260579803284713399225257301913191441044255756134067440502948218913552900246312279544833888635611858845721252292335993653686477053056877879956828392671545890775618791303216026605157631317810397946863357702449570890704684988637574586207634024177882892779806957735634169312360428016532064901607358096815671240599338093068939941902665513291228464116470777102857600189244438647657291742590957412916680795401341406725767764474196883401959915516641541694480309036208941041678027266596119892121846235533844183844908258889292683691055654770032542265287353627710712465745584090107392421772697361313419306197995469492319778421789280018619216287437129067219068053855682266539823093564395732562069160989753788649880894816553934344651270841984595148438965706013329100224870968184696583213090427103065443303401837379182478875836411016631119367958375847678486863995460263308166478654351523392363968175743781301970432728602588567142605661045796569210483111959113497123561296642766827818893719446183464190959876244530211040634987796347254232996982140169057553488667236959767099686017883914988120911272352983502673116504947997229036668865643097352880484529828297064385925618264242038409631539398983911711002550962794884556216506986739875493996860153972190222759185840717536048299591766708795729936621621679136656595676549343391827266059735019476884154719316542541510094442842246403578288896789122950538331864353434342278899847469804836064989267497969112036618982141111927344384087408528860365227338346417956270941731351785963015185172524311394726448758801076)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [84415876746691316183847136778507491890,2129479336930903436314551294611,23193337314888424123860321515641487862043283931954128707249037395428780940995560938152,513810151120622790387407529,27156904261108635736747,365111831775401148487539373,93912765660636739481323151867752143916602267409070,37635321559668350360239,93181256578522912561331215545205315975469534681784,10527204125030692258804531235898814267768314556,308310915688428876219194045,302264663042668083249224382,6958513147102858770824996467109382280234343103,257528946742000473761553088,422942885062189679648526247519385219644086370354512884993069292226,2416677798529620899475105618629,718444620030930916600540600215228595387954017950636744,2456330566888990515666221800141,31436566948994058132176,696981374102753636903678039636835883293394,2297839180797813474023931681491,1355799941747187495303391852679782917348057,6958513141783106814530312307369740347872844506,210376116185319447156628187,3464741531004225896120068955904028460198891063338389518497153020730077,516750301938973870806373122228389244585609308168749500632597207785,1355799941747187495303390843697517413931756,696981374102753636903678039636835883817709,304674839881480786272721646,229721881895335532666100464,297428959638095574791592690,57004139701066618401293831212092886942837085772547,11107110601842649133228726528562133847828732679,37635645818847963880200,85080734133499023252970383310095784714,20284291498607521620078488072297228,1339477687952348573314135263423912822512397,3297028567968914190,89892877894528383753919286097987841314745417079569,1388501610035352451014636272904652467346199,93912007375382378262803672902363992416318231812888,2228560480287986919146734951194,763336834092544123644650671506599266396032464931658566,93180944193837647400105051107657996688430849727313,7761508774907961519291051117933934772839258965,1904778990717465396233743238794841450274683013368959247491331877991017292447488916,45802221944161441944597205726894868380111654000240024435432362,2456294296310046556039926979499,1904778990717465401176885750885351573080465204156295700506480741460821246617721785,38633507698644627139541360259151098719143839484131070566154647411793130026504161805876700437914643614793888308223]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3484620986604240672347212157910919673463305735919160161224199834971373942051695952424465490009404047125220761471819921896373559432496265190634760299970506882501934852354320051315996794933307779550095865747706563213009929014043568606150677983540095461767397041526438684711828193141366955492849795011216454406201042250463772391204007155077833806126463284040536309194145592976530283826340430317197182624869262882423146575592011743747864370848329784529773390855452693024915413187871533994415142341880607876809976688378958080582576290112584606394668405360872939450527062589398655805108882336075829893317912178547443106237389765258833574872458196646569319538268794915796600453414073552716861660130401999891673876458233114163998323376499979561788469809351733138186240467726482540035425018513577636576545131017960741386783972278925276561577424138862171483851695970058261093208655267982690217226504054643108705798785888548232030050553609390893019224684365115335565920256405557170814615351433803043677161842752582567148062162737503221843764837633857297193856905500292902565246492609863137855039664239705403087334832135860259585039993062492374320409150680224211289242271572732898432239846408366846248630985188851930712401130579318548364679157825861107573635287302010667836886676682410457537823138200416468479368587682728866341557875197499448924564407071063185057769573805711583146449874748497372993005564581603894271566057164169681828327928239771527067466171616942908450376388431860745255540014681149753502556368456510016795271827475361796911734986482938325828815417540277790139480024949872938666571287722861197436041468974345996625011836210259041040730577641263451451013515868737166464739717742209577170518309819189146281940405934561306579832242332073486625906963571858465782666634968594346798567006914201747523589918188884055590884859588689799741150050580109091240487184113218291051483771082429346483116936690946929796629670399465786636504107953553877876305810233785150119374856061225586949581863914702962333699539903754174200139670759655797959987380680528753527880445787094900080414499214667845428368331587563713172373335283680107998918178131709390621766806957067599243594679901052648404104057320441449426818526771986070673548378140729319928095470161368428567640011689561944562451559948927305542341843885711815121413208199845833667454291522188640595972180174875447891721568039620452996079603203680989877012908777863952099312818415418896804870284164295865603046444551383655835509962690566059666470551141671759756370314439275305461835459414095111488214961811415498330584706539058136103214836023511561454997116046227227141393100503748965335453168452820041813453213603253949413650045170850606871397066280999762665575587108535161143596829610558811462396670447219310738077020887391236442913735214243170811302839118968907370398664002796286930539299040208113410059085881847074544954698652908666840316523564609349939815727188311989516645932245911127577182727470368257178103767774070488568077539174074139856068037628)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2416730996874286876269943593997,37193103907133142899738,3437801330994144162114164257304824511063458178250910957853700822801477,3763492480381408787072150281373,85080734143412216745436372754590997665,1881890118967272017603240434863,308311210656097713647492346,85080734133499023252970383310096309509,1399410589551454052321699744050274311740708,304685908125993219816987942,304675872592813963555413311,51629137972070318842196368308340060552870004993076647462575424,17282643431280419404746526927560002,91352327634603354250648010550761300794655812492611,69429535443916033800614049841577928895398331424101,90986952208937075152320577257858628452220400442726,11107023490220844523708526930742678531662028137,63582279753378921745929957846011653986478937906540,745365112495612519647810149083292183822349487271845238,36749301304219057397111,307092691520710050530139513,307092691520710045159005562,3343346067949498842775465388833105341964721325256168665803275684027782,31338430794090024477193485965053785360302442292047292324322718,165508034338066060642712258330198154661,11106805689567514056679757966047195855980469670,1355801935913749249982271224376230893460907,422942885160254414966413354645762938632836559839808595587165461980,15603882788477070254485999224938417353909125580215508594890192980381311068755557490153,93912007375382378262803672902363992416318231813610,2466197815886405589766815751660,417994920534334222512422352087396649164155196317522167302649159167]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 42677651652509634951704309101794136661394284908173485284631231522964569357961462511542784109299824501372158953929310541495352569966398465288167812082030862897812924794113802167288177995349794588706037338689386369410635419496189213850633533530629049334801064329434874307826363346293590395838083654323992781695193336339228445684444284419806256195653643903409696825817403674239638105128307002532872062658473691372768102345388681864026023795945429291351951774698768123207651905449780227677811648192446905846201759826660130866177089677611076116088992346618923975502006887940932540114987117956504885874597279241934337125240986207534461656502822768861442004999998422080605430293425979231977240636640919756656052043841430709443587399121203166231035768554663438717402909670677871118280481253174247771719571067830983062333038980236574058911714784701638324988495686344423726338850516821090943700675255887105635749613405176802412988564874052488353651972203118311738048804186960859221866086182501634298019970260282324668762993690244945870697033554451935593929058240423402923970829254616417974303395870683508809106531644736372328776673181495054948895808135754658978129204723964842932969496828093315279121173623064772759224925506990064369113084346749094395988287140107541890008226354799326480104332398633728375269798994378642143605945575235280454030961837686039547525165421448502350324849239628548944755119994800020692180289393421073232180592462751850276413179622650161014713574980989648836658620830939492321312379997123459565845458123713610432754207369696850562302456511309081833942695004195945164603125568309025543800664976067080420385770824547701805409877303937701087273334825980172102834978892353794173094418312710008798621608630015059090269924707691181421604096065696750380001642091171433447142831314875885372000987643802927919219080566113754147965476558267095014219317093933548668817287274481165261748886506408784476009405316502522301214270638087938675395562910280426711579651186909113930751607767885245219795969901441645488379698676912349822816889125642288002805493558450710120506202288694881351144313539498060682615987489986035710651317628254539646270679691251614904544063749923839594947579482498249314605755667574752664098107119963311902699531658119117422246100533963833661729170962928447534015161476649050432968750406212212444804449523788768319125985450190962375584883755030044224350191314161070423515258070783469318926440924191086976798715746169438834715899862992694836755721778244563666428272916466795191349463891736888839123324132570311118208854634960325569550799132685028548094175908052868500626181428558681585514880032250489088768452307915920304412916260755538754687317745111880503509909662752119126149218560825489637171608264658246267528327096406877223925854087580481785507107105896699167300990270775445778714395091306193083862757514728004962569092008650660560356104746611186941592556255644494604739307191943603916881639898914932241029279419041881674601)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [417989495990380429117905330012802837698463936364033134108882116149,303467980349412797192117882,299836627539363550102167168,1328582670035711827268359645636050702704260,307103759260823717947416198,8475285088368656469801519756051993273360588531,20121962888672446874397580663234299,51628770161163869014454755205781608719828681621070382787075850,10304702164991035156720726702825227,10304672454430092307594128318242620,6228816240926253504651557658323853107952294786813553156027,51628770161163869014454755205781559198593986202343223547797438,217629671319180007539875775,1355848464654430051053541569529105785692096,939963325915015088207661197750950611470280885160517569,1355837825961972323916392469684395921252290,1018246480226163542641084596532119343996876,3343339485529216165080793918968415327002005218023570811124167641800675,168279596318816969484461058940849347747940657376691063864929013511242256359422,90988736279442656659436843659346657899200805347327]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 529750724330179995646320632478381474526733990679342246544274883032983318919673554697795356578217212924217241555858068636393985936156055677674667236344086382119825415184024114611411167454861557693073281186628259580689407315820086924605047856796480108160546563666757208949438819496743844554855169801900575485333601156131522314979082029641346956068574047716074352710265643996993413989959921161307435376078795874108996220276704888330796879889332486660654289770146319746540244407543343335423674584183713689578706881632595143112917937769576997745025984684199830361162159476996219938356198715269557558031127498556092034566022267240348746431010674855477615787144059675165945210390120319729023344136344503878927038250975646586729185559010612297469646183329569861875237892876347195298282395037275013077501188052593206177832525413028239792928213582866580523916364372065616344349586864526564282424036706744812445514723424192716830312886376647316399579721158433625346280395244177876058290411226158643168482164408953550064337657896775468772247307729046836265935617416079955951286608393971335581222838942015322434639564291296557579723286883764124857133756247812710957339601733719256432850092081088555886204476966105569380377773641756957659831750897158129353149050152995821147352863590391479862039201050462256312379480965991328148840586125615459651483975725002953435707506873214539783008825390127508974615397894754769769533424256074108321205303227960163315732533320257992497716761235487905054392322934270478236776655969992034110562710716543830812595189538972796244628245412750368679748923162087975719660335154560991773044052597601223223691452678116685916252095215270557374795883322037613784182941107125443207113525058673418556200784953207447027956902095582614741001978327934441656101522441200720288517836727648255208454069797292035085525538535322683054579804890208970570419299182739951071497978425450181613938124452403439949261875451861405581516247936554111353029207800948199125768118659180454185445555946424431824841874152842246866787902628925223772467416899147208241781848322351831423911682104383379897113705135515669421420274212072177281292197867952430769433054230396540236767696389242512466128339060292787562263551637162015024372910809986358935736562478257187752709730789357032831773514407702588120140030529869564423694580753635750249165304866044052154931459559523825026657415904536577069243565581980601621426193023845929295559383600859917644813821690649853437392849419873921507675564843741324922876361767534871805236255361738008810706884632026176341903699909883865413015052891150150518728986916064751386322605791525192373014266437385338114610857294614677775090945565457126932742445785913519171488357461453838755860917302787027003517286769285534303776784703951967808823853360636545790656109239924330679833873659219839736110880)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [996463091831240341315937006445845027889217,6228816235445622364660671715060034987037985605103077171266,31436548934595548848235,162180501713343728914594683305178570860,119643664167198542144688481600547987566,27451998048306876817522,217629671319180007539875955,304675872664741814146572404,2436488466673281339729984233592,6958491358395361057160304187082307336793104505,257528799204083280590971003,11151407181958417266929642121435045386634797182,257528356446190115055902847,20122586814078138540954730405568641,10259567941447345127314406753715629946758373506,302259054529800367040471175,2436495720818981314615835304073,162183666145628870042725544627421126795,769327164419181450036188929821225178974526865947893901,2109697680940103650995024863374,93912765600733750623280133139469174938008258748559,93912765687859328834998228944822112511143724327056,93912765622525114386178043959854187884244227727505,93912765655192221610588136452338150197693976027282,35126762546024131371155,6302295204020796213903881990714616720375087406151218634900,31731696813386354172053,37340155633507915407510,37339507038185021808791,93912765600719128303990485115161714794942371340440,27747164064665387049113,301049538270257989645082779,221258367852090647583957148,308303093242002159461671069,259946060457416992473522334,295004613916182279050862751,154207811066227980487726107126255198368,169496042942964940166221211497315311777,169494825443768609742997591907034341538,10304702149267915897954249730957476,10304662541236600580201619781918885,1285059097293785676123600004382179472580774,1355837828396099185023013541350424353579175,10142403264407387126731452154257576,84415389889574636852173257515528233129,11106805688902332081990128510145298746053632171,83086648671663730686843616574586233004,466979008735581115655954979302716304633681298799665326,736403917659438176521336197250976765619235127888322735,1257893376615147437720800993470,2466261898843615266239899640000,18256159472128042125131809941233859,165506167970094456809701021045717082309,302264220266747311642550470,295005499630151183516180679,221259253493999756571615456,308311063262366074879844580,3464761277058913741612012317312935279052413441026025606950034353299728,1260230946304407103480140920781267906895938368619880721,30994037578915696630050186018562322,11374741340244647663694073355676385730922160403,256315298033210503748821268,1023686345798863789622151651039031749124377,1383072378530066834226577860346759849058587,297428074212398826846363940,51024108397263235976306802980078471398737240410217516400255437,1355806588455182839598899152927387949081039,9343050673605217109264567979403348824337679015213107716569,3464771150086257668848265247128033946468861329055978845203028933222899,626962950462492773579693691499985039325782430664754841797974499831,168832077160111439748478172343781171706,1001912927019666119262644162889987623100925,1140438963307103751849851833845620802924902722597757439]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 817402274425100360757013629636981190475465542532165842884577132005346668773119104840857093623375940339944759920230811767039785983076727746953659065947959991499065579087256249206343029140263636638195383969927856207828524532502223140548832298727569478577551604733310682455475157597152486568347851809440036189532446543991909050198029494087350699453633115240666723094567420173801069689300033230612396646150525714826907551287975587962175124131686566716931537036629647419679888694700029500984359616635213842181625424812568450435986461496353326007644019315231661559210825550437164041138489770364763262669591682193963946531782459407127929385696943582812971809662584669561726196467288643219279500505266306927047669610451796465536217976614577272368083938508514122659261353066778040944178621515702235534415138498486306297642928073241535679545665763551394845875815053405583596792236874878418350908523147888394930170473971670958866721790449212942034682923531446712893739066474219110558506254476386963332881499289742275992154088479986701101522754007410885636068836693289057624753780756322855771588256700079870174045427700128858836378256769417552507181405743980592489597922662884377091715089555018597881611856046419591286357767299216725150731769766996271290699783095865476142443383840148762621958396779540043357423629046614167099264925158357409478178744882826092994771207770552079859216265040514261961629168570793970380024219070522433734549726875794922378914329529509238450408429211778322923531197495778415371956498873020206023156725061781064353774637655054781270657770508025627736334177281217751614438830712326744134676293571926354400196025478980793443889038407735041564209571055301604698129261498071725378292041286724680729894914556696412039385139862081994357266298441192834738935953509682497558806371933120541151319077367114014407568116350361993163438662540239601644025756357204558474950741835972439803175651222843832590574230406426360340370425245963975531144432527040705918792886641480432782838683629100179723043502382455974630817380506215009228337433086785755487455694100874536786353369545377238737321744096786368292241991692814183530641909482314516630233535072608167441506546642878415861360368309624546139562498230120115669869919609206654490445917614582687297507595125054148731288163025111715576134059884705015286965184125047046631812693413138807699514541618614667059673630893170349160205073446476289794122871498331992921740073438193883353275680912579379962868915379941676414869830611978049982808951871189286043387127275951127277694922693807826845983864563066424743439397404875410582586557650186074409900193236955528921185257100607739201087567845123256471044119882447210621127279349468075242037107231514596048245418656345389579333858669265841301879641153564344924251285661697448039188885983241661110988084849522319770223235992380256781365350622497663761042759475962967752566431947459490675386694784534733473140675387473777713711964503658322691483652229334192760360310134832834477665869261362165840230395922642185680134095006901835661990863390022297019867461284913568786329447634696880349001459654501720104283176708)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [93181791823625616380356045878453795623844837204562,301058835699517911549026969,2476177510334555939558418129562,419653683949027423437306860064208443121949304442497573747719807669,1399410589551463972768451295272976413237945,37488251812315718525628,1267801731894731082500184089278,6302295194155258672274157819418761551301395786122323174156,155537363788557409153094618703893242721,51629113407228256297830719457984426962661384461500346702635973,5709671415985387303434368606771769558005457865,6302295194155392531193186977825466936978602752885591516106,28383324381666621371285605268981435547484219307323882073352282657524687868,3033351114922510494447677951329105649045856218483223057311615947777023]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 69101737776227796441865813404851573933496489356925086652603693074224561463797797939244074413756242449976987778119837944882937290178898222414433722773313557526077046343048752575219268194449468308905916258951911349616282780712765037299220373888183467062919280924706160568912349937695662632107738081710441607839875900157891747092104315583015515786645557890205079277337810480558595577561885342974225871231162867127501892652356304567135080310297652708847243805746488350785816832903076501731711485444258815470559233170234666898442410243229535623685213227952542901459471236705542970592929690799543589417110757048421897626105118642413756338890237901143945903500363037490780519768161581614660256771348052134246513522004417345514399150221416304791179719540596065583188107455371117305527694255976818919264179960626704648296416692701209277110801793559092264921204417977099028290494663404380523425587509996273495184436290453210272871179593835563117339340053488025036445987354626513015911954875406233889837299239258727366164578803454340934576754750383267990588582360218910150739531239756322486045246462318513022864198834612500590720634727208952042475657869292346374119713774254443683443144277022732064795526822612496644182564398393746417910998807173870988880167670288780575747019517190584046153276483410949290069247753833451507544944488293638519288072694553804947859903730577798986740974185121210443398928129286907849755689327568934487642434977383596321967847098948483910216247317238014185932277524784591789848782724713918763754569382123606301573322332214661231483674346322607980548563965704648093534574933498680389058075190027304310969250618007220499036978983544847743843980429844887802990401815742745256900630988533339833626342008220281026231237826191054949878059288695331528371464374699381289531442435569906279975902411178432687135272343399732697221108515352916737754395317003972409137479582488446307962841777673333515248659714221742004006782790887032939357193650338679442284334669176511568171693366367873948321826924895588398993055583871904904716012861613272133733977209367338270517744730250608802725789402515405831960664405082345849939700078744949940206047121462559502431072899842379046326838977414984357531489216143710287545129860866926292916216880892845894072808194874095530908379775077798893276642726951831081323178238563733762161224698662368372698402776034487023325326050850048406620366512916988624053829083712842094903316126864267986012935938459529534102232496991610073616307928815787476795289897169637646248852248135917504222422075784146970362543066619165086868669356121002657342622725843584067435472628828828698228797310638091778638158632121349105140740847729393819473655263725986349068605916894612667850984476853792976893240856371421988343033434154980814197354607213843944521454030323987108817257012710175364507031866412541090956568064862790157205719976500974941899325)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2377097571032865093190471787552,276871759891869938404861052,3723878398533872721526152504682,295005056854223827994551660,257528356446190116398081389,11374741344233143026665970424520516869722547568,191033303774046917936162161,32026880723170248697202,31140950614475461436787,34535710009978527065460,3109856503562993133414639052150,84415795567535306352132763886609212808,33751187473852994732888147575350676,139587411930068609250613388788700570530978890491286,257527913670269359289574807,28383014273164137122354358509337720061969436931944147007847846714712139169,304682955638128525574448546,379621450331966111025309094,37488323869908682712489,11463960647280897752214161884303571292309562794,37634745028553745442219,122303256102468868907311967960690468268,11330118039870736900258375333520554983353329071,126291913823769722112944677404126487988,11463808176186391666286799504969051026299430325,11463960651933195737461367439466896003290768822,11463960644619034177165909876495134115436045751,20689919883639926498482009647490488,286549217377104904187684281,228514579497248373164877242,218840516320954349440083387,218839925862963826614216124,19067346923597937600118811339400637,19148456740461411283093137723893182,19148337890964084968898972359730623,286543313914598158865671616,214004812880342056900109761,218839925989115193715467714,204332816153739643618993603,276868955662456549825979844,214005698558268964837664197,284125167019377330106541510,305886127100489819698898375,11463960644620819167876038004862041391645992392,305886127208576210755790281,228513103577578491305928138,286543313806511767808779723,228512217863613990256387532,228512218025776562190558669,226094956790444053603689934,226094366350518506822182351,211587256515142956725708240,11463960651268581739568909503014992473150596561,204332816027588276517742034,2466202654098675638393698657748,489637979093079932081939926,1673894428897408703678932461017,116985045916353089963943431456661841370,2505811899652529348673771808219,2505816735651063798760880350684,103688383868510519934132201665868211677,11463960644619034177165909876333004528850707934,19797483953931865911878680916665824,17282465161870133049766585129903585,103687897070871782296988513330775860707,12657233855728945638843095019824612,103688384304304099831715761307719181797,479966573761269555174188518,478757648013721317204174311,484802277111794463077705192,475130870554877429680055786,1173454295151523350100478523366777042496066814380746220,103689926074487846655026025580007925229,12657273489155673152846862868162030,6958529483311032279276102957062569783102154224,849425214648019788902557897580376987608562,849429868568241241401600926959765841389044,15878980009228205881212019867121577885512050165,20446481443538913166225186149606905,12657273481902561029092044146877946,162184639830034396645680959728705971708,301049538270257990450390525,37488323995253813913087]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 34802029938885838727183784736169097414832584248824468858136533009977983723997263197216386879429763429855611243368982817800003590357764187739598735903302119671298860986673196768129634188941364195785852614092632060060177497025198192147768652519686475613323301581065597678669536251905675909703946771599900718048510771949541713082559138751054543278597028072804386635777906405748057582376428580321884478793106064893580875893606421516365488964907971019338245671389844216754853142644941097895649389142737719639177327986657535983774276428916494483091740670657823082254051082281914857883523907170479281831559475204781207270520025148255300165223537357403762100928753879941323421509221370236264403803718945365118506307124271932087135543207046131046736589415581861682110278992901177205390193029944478959747413725832931160123229288676373216656872689523885272355525697104452682814964285635248878184941528159195814707433632227253546936270628530361912460987990021694927577895196214823540736313063367595983440320421191252571443124547594688550834752662615350233455042230115019748767091640476421887738169104233638797652259126415340915670750847225054325475497920218763809420731324268363594767419580286802955032204776105828609607481419095269857087107513060846007837679220193747405968431688249127445068034232684734947490871903498124959893758742548834805275880843275736345248984507742177125134280599533159908714557376424507543013116134369295232909446942581812972596889010169298278598472183414329383009427728860041245535936215812749902328208820213018227517885151369810056621066468337648773470285846488160979525655008525280771045345108497506023002334667473444433532495999132092041648171740957589019350756918382493585144984840189726022730970210892071222227115982364869087329112389173155126685113235391040533564872213223080943452031928308377198223017567810481206953999304427816945860836822573046954145646041273543236671370842889791865207288265998306812923513331879994447590302093812647841871356419594499723415751772348808959419698776922151015723766823293841238595032394353524070261604049375587175038439809802649852037098104432095315740608816726574218379219447912835973657597036925778709529650642573268197965442798924540925277557266216136009507010471153046401859912539447205595534945744571541769476866732702653987760454006194927591733577011820999434920734757607299505482897813345878821178266575688337927101771675151464293242098684239458095150079178988854931147981535719186837110018702073881676159853619955066553387051140110554755649991882579932268729910375663194355669501018382626148405555552943285753956078182244262161031109625442737590015468112543449227762292709187931533672006549061254468147530412620491294019583431875422160732461902972725271239958064762388064119047418143169714218243226544012044733603062825401989071644795263908174148593832994672428861779620124327972509831419475976446514658479434747971422985569128576126089905373363783330318476943991051614746501618428119978749309101538797983137686697331810383031337865270896613392350705692494246113595469615286618443528819761862569520461652769367855724395972839044833023220530298858140019690511818555774721066853023963871177629343870680340339409545677445700757965880851009859127592658863633959148228989912007459004)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [297422908529495077502526978,276876482852898336198141449,3644649025913053013596536546826,4120018002179320646104241579531,10304662541237634246401288803165708,30505942512520507894598563736069645,20690266502014485256766134229214736,3783299521305122719464814519826,280503998127444381971785238,33945864616753132086810,218840516320954376820499997,36454369571815103014431,20041358140459651105044010973931044,34536232493501968688679,11463960644621873853175427891724086648712865333,419653884963411522546489639272135954269031214025956232716650161730,297428516934256602317956680,33945612318398454048331,8207670698145185939020286373785741442686002767,11151712104870540692479533172918420406547654233,18823750007826574192567411110979164,32470161148235592410723,297423793991242603572078180,301056475146855184633570917,278086146560290297763210858,257525109368818199826409068,11106996252345368966438022740968705328600196724,19797483952722939948142266596337276,10214901092242845073148958357365887084354479745,2297877872327701888645745256067,217629670598522693636236943,93912587194763522396401627063063383342817932617483,249915310332793356762895686434809456399,122303824069362520997886606076418074384,132938216032259356837265275783794796307,2317695794469326098465712645908,1246945478032187793364790638654289114703650,150217936578627575269983819861901322019,2317687330807781092722186528548,165503815141246118280993857024904013613,1257898213499882221279117059886,1001912926776217772014687383444897089333039,1792733045892301342635363018544,2367224277700580852878193600308,310731423965091309408528181,299847992139194518105270070,1388518229523465986450451978499324665276215,288958509042536836466878264,736403550098517699391115895609134915162514868319168313,169495961308245780162544817367583434554,2070082395627236427006391232315,93181880977587138040155740387397711897877657036604,154205863954912074556499510133024237381,1328605932580462032523194436177461393631054,2367219441554580536592465536847,2505809480029768494561612408656,249919852403992775761147759165726041938,1339503610007627072015264815574843013343065,11463808176186391666283166380965508470987958106,67237238359204698679615652163810407594712347060199,422945295297502811940520378991939732500992082730469497117734741992,137388112438588189887121208479361351426794163415017,28383014287976490598677522151286812065602983033024285812556242598402861051,9219960152857744753956815094956164323903311169347226806271]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 862870132243052434253874626843102088974385536541602582888040264152524473226892500855647156190902511238732307972323018576796303323772164900035525970643035093779035348307686085188432857578805956380655963347712063527945900362469510224743157748468209984404767373493273971090554782518684596446970282578122325264374582794493651325345129037215538409988947192340684252057241079676826262329119628681244266488825946396707017706467463038208656977831447166971728350803903404877440240582345752031458430706308877439092284719178655637517444370367081581914172694347523781558875874908878268722775110358530975289010623748306660216727289569277275978236703742821418972668224793806928853580481810479129534454126518111985083249717656201954911665954013237366304055695441614685560038002855966842269433602205250883367716982614105948915246159742087785427495214537321137802392887270037484175013347758681440275445357399763781783774951781937343094440033463688908723087926886525094666457250222065138061766598682894260180671047868024106052369083346181440957259646490056691195969160088641720130698142415570204916646019315013025210633447982558555387956399103154806824145071947566702946018484605859446186724879786990497924767446167524744607061611111698637344490092491662836828305899942038181867367890594963895768437392703988893417056602166007767269365481873477571713714999579721168616750785247420352142668227717310814377348798504455112016880341301709372395260237605751640429683560488160793816177886309547204732543420412160272940320283403080006022992133328965987057016927505570282692563429991745707376805171908154506689724005243961750105789039699734120926778566011494750169006588534643175772328595999937905801386922385311901399643910051939737152525556848538305884070288714446412669292302699924785912465906947578473317517948017214566642587643659644115905212003954645375172060637352771722598524061316136385434299457235452621641647081435016580542763167410440800665038507253206446198966800328715495722776362962921159333649716061709117312696901961624456315908286976301731010045496830111830679334435237779302102264795762806904175417507696488976954810929825933428768485040543687781914748425606075524488476716449588283933402257468142152157733976061486164585874584981987508783595981449485420945134368654612191951763105752279278217601885208216635102462200959645934470106970621466279991995393052663566806327022718397979417892298992011307396264338403445706515368063425788545257328551912342187712973262611720970265155518583943154214056796665107232563825258426170056481706412616173279558815151547783021977521163155277035396176810476792693717366833087648067910494174243171630313133465056461906255747992820181767779536313222477916606313920194564932862190536453810396712996127974466723527103699985003780308103443657840947014774835972223456972046966446312501184251922378565274570902231224109147804143018357464116873875184648497850340441200328362414439372434075158138296612555030891666626745666609708255167184825526774941056802514219506686099452567783220871087430936226641296103751290436628189582000942731984116362414660321099472591333982782241709062196789305318559243536157951793190939602555552156836)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [6302295194155258650487443595751754114650968837956714768481,218839483141150066235811939,163511271291118902776938442394581215332,165508034338066060642712240707947341928,3723869935610359491758892263529,151546839917193826376450023406615537770,232516966667292003647527696439261363541074711450849573840511273422822984001647,10036500589131555714821410424052845663908407518,769334106552062223647256297248373026969139386946300190,6302385000875028954003088322073505538437631360582902753690,769334106552067668165127032263788440962858295237683642,1388507594969293344892457281685301679237564,1361291652891471547693025287542723788548541,769334106551958775149256340385648415280866008849328609,50624630018972833782275558821629814161124038214783419798039016,50624630018972833782275564138541827017399742767262502782642675,21073701212815443460809982493840738223084602977700522043990113946504679444300342294576051958582059926412401149490042973759999]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1030904386578400054734010104717386594400084167940591593620346180588516239043368382006658318991958639599546399619536218365935315494232611310992877686333472534344585771355936967004114591064866960889786924411400919079399733453593774614896801396316928982444357653610517854345266209451718308017781374765322219323073589636275368882295475332048624605928776626357659847230297623652410496951406931514072711937589543034755954183898408958411495141627818137651638143319581504241459773117793209472067936635195250942652117988211653171072629034229125332936176995630739136717085084784549161567787976897629729044595985066011618986814561170442789643541425153295293406861849016841965188957689093908721560473759324172927550231284805463236416326399682024603627461700552233667558091932324239224624676447194070957153323287617425673245379837965604906402040635820404208614337318384342890554374212910468984786410686003510707136894527541493558739634886622160938456018035581151792718807047166874691620056605629969624692294746521766202024555227710698196177143723693592992556907576167912113628339150112023944627530628739302707767879044374507563329647492314283503834698465274463399072976590464217495827461612098573423420988164986030635614277513704740696528699081528406012013992241968131154267167895411800292356215901691126516662524067219055089896804901133423449314312024899287747769370067995620515002309760538297525806799200601448314269895305946773863817989867727496114267775095480100961370887620409450365054087678155006184560403474387788007344630554277134998044785561202315915920740342794751416326948611062702380714393947224552109899661889380547067556237386049260931156841143217156464218652295818858746049348987995180532593189767397809591263989643614885883218290073987703701491035806575513429890805347257771337836617693461561886067940483774699037449710531304670888967405007080256558009581241827310151595740364412585055125784486900659468646328013624287385573827055013720554137784188927621885103598921097470315861570354014727836900628904027542998070337014544121263814523494513320207281305785801408268489768341114972553960001982853333416020547073408734507894635658382951288254266777968832035934373698778608711923620812771081126168396711063907129642604309948404713647758824127129383885883233277995652532744091973092395438742446026042591791384708802776446760128539732810213645501556337822978494042103298757314943051353046939376454334777879807290021131852439163565556362419103430218493356632042066315152483043384068776347104753879382789940441787670565995656635606968945447415437050278845389462128850207991371455522703862123034731251596328142613867519268660328039017492403298122386356177298893413632128698586483581777985669374461677129487286970868465813520713749667698328139196802053293688708236021751929159130242061707676346221760060808703504503699141415229442576637625470274670485516345807607581121)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [93911516579321580122127004386007973905581449554591,11463808176186391666283166380965528265955355455,15254184585004086114337955953650518,6302376021407586497720623900693842563862433577128675912591,33797822252425529306001,310731128745005373267159959,526613086745016453368454931558281752445380152389457399551340882910,6302376021407586497728600323393465530243850646738336361439,11463808176186391666283166380965550256187911136,11463808176186391666283166380965541460094888931,51628402230521706544813667917423839983960444677989957861518308,1230585336452235944899074875407810211752933,34461264760790438845551585813383420362145711058039711868608358078157353780585507888083002531415412694291464372730197128915967]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 166704759171789935948436342955517783860347128087630011803255848839215016766989496149467709615865726848276973535625675500297261516996740556025366750941114173506294704979681804661686333367960474687669627226664111397909292330345883073538623671265775129659232955382476964864472270256278348388612256224288855045446814203427835813741453447353955161418873814509951051899484108842551430471197707889279424145986375321678307255539465156001720679573412818256973874751828978424150197292956328616132677541743562487066145010147798643832606187597241087147883010486170021853276320608634273796368382968764077144960045929257045857673773776184389199428873212789313953984433079455634122527267890841470244375393026847900241678785302012200601477510712796745821261872842863997215805471970292546277264789400474400178991368670138470879702687689317875367629631496299014064292483065636605625285142341402376180022987502743328270606101380123547855886013534204145720769191211705001523403588648542260123185542836784214772626955844626730217638212241005067155722065671037182217831791770713929279583983853842149004581372290653336755478337512912760051025648776771266710892466461891251655292467004677728985247360682161502526561590305462032931304312762561933216076750273862144775099888156039606710720644510994731220931518489038781450882739211770162157593056325258565793721761307646219136576712063905882669267786537473585894858867898006275069377831847218600198361280508515800576921256301195973849575979562655449297251231652877149207157311762819719001981911402241499448512288840767060037752983016450931396569442677023442918615701107215133005597691552372754367544129661373952930893037696809393646241811412754218244400726003867015907886344827121096275620434100241055241939896468482624672823484601718868270702024927759593576207608943548909965311815540464680073691812488827229391743370356054544761264379551884468249672367895626799519648913735312585622278812705242356506805193157060870545542955909440849030589583842487884555499252103942356400484527489379592636250374778879598711598647041428407765057999368419862883802220269389629869722361417663004666698681268389939838911077524576100052484237161614790374137730958904287041151733437916924418307684701366883189793101874655042577625619842869176520226551626554123940422043554620295270210835254397281663014284748691414848024156263164522695876240340281106177812756623856551064995627454652125089187178150501297960807715823193901546731708185690099601260916460112386918711246294565047166007333849332315154762653759440562853353942462551446848233760600463376090657473328954763183262129864426168496959724406033447237331354758884753409653670366141162347973436824126631729321024502678616769850055770660905765838554310020670490522579560306792705793429350534283530677211158355259000386760077435054678620418892304054079670091617546366893162975381263428034026479448355223500704293469463206690114124451012844785987743808159988662412031174337612489997745576547609206725513860786082)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1399390646507127888950581833613953670720583]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 72 s14 11264 (Replay.Compact.unpack 72 11264 3774527189392616252005122208354832216804158335345827080982105128245214853081282794515081383477818822764412636748203543605365222698956024827178366228273643601453435157823117914456930753311856363377794560471667866227845968218144460896418100329659177428212491088345342804539019489105509769978905430378402484348425650778970801670600557337777301245114524855869795004779618387081470268033393492973)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284187732612054803635921037372815248367536041442654773472919552 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))) 11335
  rw [show get s15 11335 = 231584178528552284187732612054803635921037372815248367536041442654773472919552 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have bit2 : assign z 112 = true := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (231584178528552284187732612054803635921037372815248367536041442654773472919552 : Nat).testBit i → i=28 ∨ i=44 ∨ i=65 ∨ i=113 ∨ i=156 ∨ i=169 ∨ i=183 ∨ i=192 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284187732612054803635921037372815248367536041442654773472919552 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284187732612054803635921037372815248367536041442654773472919552 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284187732612054803635921037372815248367536041442654773472919552 : Nat).testBit i.val → i.val=28 ∨ i.val=44 ∨ i.val=65 ∨ i.val=113 ∨ i.val=156 ∨ i.val=169 ∨ i.val=183 ∨ i.val=192 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
