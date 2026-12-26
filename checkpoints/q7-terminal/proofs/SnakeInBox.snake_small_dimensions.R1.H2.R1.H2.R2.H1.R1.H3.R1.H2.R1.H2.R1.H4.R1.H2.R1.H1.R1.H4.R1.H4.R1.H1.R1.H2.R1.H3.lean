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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (leaf 1089541))))) (.fork (.fork (.fork (leaf 20341569134595) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (.fork (leaf 37935634227203) (leaf 81922811273347)) (.fork (leaf 108311090339971) (leaf 108311895646339)))) (.fork (.fork (.fork (leaf 7231862348606289805445) (leaf 39033266823171)) (.fork (leaf 39035280089091) (leaf 109410601984131))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 79791760605869319544422404))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 84122371432581) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (leaf 110512261177481)))) (.fork (.fork (leaf 110512261243017) (.fork (leaf 7379382255801213173892) (leaf 41232558546947))) (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610027925635))))) (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 1155085))) (.fork (.fork (leaf 81000834017446539126980612) (leaf 95117487743109)) (.fork (leaf 112711552868493) (leaf 112711552835717)))) (.fork (.fork (.fork (leaf 7526974222789667537028) (leaf 1171471)) (.fork (leaf 25840603766799) (leaf 96217938927759))) (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (leaf 82208726765350394861289480))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 79724190736521) (.fork (leaf 6493974569610265067656) (leaf 7674638256168252850312))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 116008477155459) (leaf 85222285795459))) (.fork (.fork (leaf 116008611373187) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (leaf 1220629))))) (.fork (.fork (.fork (leaf 29138736029715) (.fork (leaf 29139004465171) (leaf 46731190509587))) (.fork (.fork (leaf 46732801122323) (leaf 29139004497941)) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46731190509573) (leaf 46732801187861))) (.fork (.fork (leaf 46732801122309) (leaf 99516071190675)) (.fork (leaf 117108257235091) (leaf 117110136283283))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (.fork (leaf 117110136283269) (leaf 6641530511650192507012)) (.fork (leaf 7822122132367603810436) (leaf 7822230220957885309074)))) (.fork (.fork (leaf 7822230220957885309060) (.fork (leaf 1237015) (leaf 47830836387863))) (.fork (.fork (leaf 100615582834835) (leaf 118207768879251)) (.fork (leaf 100615985504407) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 118209782161559) (.fork (leaf 100615985488019) (leaf 118208171532435))) (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401)))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107194376) (leaf 101715094462613))) (.fork (.fork (leaf 101715631349911) (leaf 101715094462601)) (.fork (leaf 119309428007063) (leaf 6789122479188201341064))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))) (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 17044376608787) (leaf 32437673631771)))) (.fork (.fork (leaf 50029859676187) (.fork (leaf 32437539397651) (leaf 50029725442067))) (.fork (.fork (leaf 50031738724379) (leaf 32437673615379)) (.fork (leaf 102815008776339) (leaf 120407194820755))))) (.fork (.fork (.fork (leaf 120409073901723) (.fork (leaf 120409073868947) (leaf 6862900449933387776138))) (.fork (.fork (leaf 8043492070650799079562) (leaf 8043618172539944263818)) (.fork (leaf 8043618171440365453450) (leaf 51131384569883)))) (.fork (.fork (.fork (leaf 51131384602653) (leaf 51131384569869)) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084))) (.fork (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)) (.fork (leaf 1302559) (leaf 52229017165847))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52231030431771) (.fork (leaf 52228882882575) (leaf 52231030431767))) (.fork (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615255) (leaf 87421577519247)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843072142))) (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 18144022470681) (leaf 18144022470673))))) (.fork (.fork (.fork (leaf 18143888220177) (.fork (leaf 53328528777241) (leaf 88521357598865))) (.fork (.fork (leaf 123705863954585) (leaf 123705863905425)) (.fork (leaf 23641983311875) (leaf 28040029822979)))) (.fork (.fork (.fork (leaf 23642117529603) (leaf 87650737709102135901454371)) (.fork (leaf 94019318472835) (leaf 94019452690563))) (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 29139809902627))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55528894275619) (.fork (leaf 29139809902597) (leaf 55528088969221))) (.fork (.fork (leaf 55528894275589) (leaf 88253503491431971867082756)) (.fork (leaf 88255274378863047984037892) (leaf 95119098552483)))) (.fork (.fork (leaf 99517145063587) (.fork (leaf 125905424130211) (leaf 99517413499043))) (.fork (.fork (leaf 125905692565667) (leaf 125906229436579)) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (leaf 125905692565637)))) (.fork (.fork (.fork (leaf 125906229436549) (leaf 1368103)) (.fork (leaf 56628003266595) (leaf 88859811120685952419553286))) (.fork (.fork (leaf 96218610196643) (leaf 100616656707747)) (.fork (leaf 100617059377319) (leaf 127005875314855))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 100617059360931) (.fork (leaf 127005875298467) (leaf 127005875364007))) (.fork (.fork (leaf 1384489) (leaf 97318121824421)) (.fork (leaf 101716168335525) (leaf 92919941079177)))) (.fork (.fork (leaf 128104447402149) (.fork (leaf 101716705222823) (leaf 97318121824393))) (.fork (.fork (leaf 128104984289447) (leaf 101716168335497)) (.fork (leaf 128105521160359) (leaf 128104447402121))))) (.fork (.fork (.fork (leaf 128105521225897) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428))) (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)))) (.fork (.fork (.fork (leaf 1400875) (leaf 32438747488291)) (.fork (leaf 58827831894059) (leaf 90068884478223274941366282))) (.fork (.fork (leaf 90068884532266470469812234) (leaf 96218878664867)) (.fork (leaf 102816082665643) (leaf 129204361732267))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 102815948431523) (.fork (leaf 129204227498147) (leaf 129205167038635))) (.fork (.fork (leaf 8633859947400709554314) (leaf 8633913991695749628042)) (.fork (leaf 103915728511147) (leaf 97318390292621)))) (.fork (.fork (leaf 130304007577771) (.fork (leaf 103915460059301) (leaf 130303739125925))) (.fork (.fork (leaf 103915460059277) (leaf 130304812884139)) (.fork (leaf 103915728511117) (leaf 130304812916909))))) (.fork (.fork (.fork (leaf 130304812884133) (.fork (leaf 130304812884109) (leaf 8707709976289488486564))) (.fork (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)))) (.fork (.fork (.fork (leaf 1433647) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (.fork (leaf 91277957943849737030778894) (leaf 131403384971431)) (.fork (leaf 7010555477762724118670) (leaf 8781442908838841073806))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1450033) (.fork (leaf 62125695688745) (leaf 62125695688721))) (.fork (.fork (leaf 97318524526761) (leaf 132503030849705)) (.fork (leaf 97318390276241) (leaf 132503030833321)))) (.fork (.fork (leaf 132503030800529) (.fork (leaf 1466419) (leaf 63225878454323))) (.fork (.fork (leaf 63225475784739) (leaf 63225475784723)) (.fork (leaf 63225878470707) (leaf 63225878437923))))) (.fork (.fork (.fork (leaf 63225878437907) (.fork (leaf 133602945179827) (leaf 133603213615283))) (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133603213631667) (leaf 133602945163427)))) (.fork (.fork (.fork (leaf 133602945163411) (leaf 133603213598883)) (.fork (leaf 133603213598867) (leaf 1482805))) (.fork (.fork (leaf 33538930286643) (leaf 31339638579237)) (.fork (leaf 31339638579221) (leaf 33538661834789))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 33538930286629) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 103916265447573) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))) (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268))))) (.fork (.fork (.fork (leaf 1499191) (.fork (leaf 105015642742935) (leaf 7010591510958326464662))) (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)))) (.fork (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 66524279119897) (leaf 66524279021593))) (.fork (.fork (leaf 94298575369917379513745432) (leaf 94300641436780481776779288)) (.fork (leaf 101717107974313) (leaf 101717107974297))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136901614297269) (.fork (leaf 101717107875993) (leaf 136901614297257))) (.fork (.fork (leaf 136901614297241) (leaf 101716973658265)) (.fork (leaf 136901614280873) (leaf 136901614182553)))) (.fork (.fork (leaf 1531963) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (leaf 7010609527555859234970))))) (.fork (.fork (.fork (leaf 9224227824150620029098) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))) (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 1548349) (leaf 33539064504349)))) (.fork (.fork (.fork (leaf 68723570860085) (leaf 68723570860061)) (.fork (leaf 68723570810909) (leaf 103916399665325))) (.fork (.fork (leaf 139100906021037) (leaf 139100905971885)) (.fork (leaf 9298023808194401697948) (leaf 1564735))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 34638576148511) (.fork (leaf 34638576082975) (leaf 69823216705583))) (.fork (.fork (leaf 69823216705567) (leaf 69823216672799)) (.fork (leaf 69823216607263) (leaf 105015911309487)))) (.fork (.fork (leaf 105015911309471) (.fork (leaf 140200551866551) (leaf 140200551866543))) (.fork (.fork (leaf 140200551866527) (leaf 105015642808479)) (.fork (leaf 140200551833775) (leaf 140200551833759))))) (.fork (.fork (.fork (leaf 140200551768223) (.fork (leaf 9371810785588751483038) (leaf 1613893))) (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 55531042086981) (leaf 46734412128261)))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 97926681079912863791333380)) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125907571875973))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125908377182341))) (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 70) (leaf 198)))) (.fork (.fork (leaf 807167736395659413314345648134) (.fork (leaf 15503794375) (leaf 15503909063))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 44535120453701) (leaf 48933166964805))))) (.fork (.fork (.fork (leaf 57729259987013) (.fork (leaf 48933703852103) (leaf 57730333745223))) (.fork (.fork (leaf 57729259986953) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973)))) (.fork (.fork (.fork (leaf 110514274869385) (leaf 128107668906183)) (.fork (leaf 119310502125705) (leaf 128106595147913))) (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (leaf 817072465783336024931681452042))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14698520779) (.fork (leaf 13758980235) (leaf 15772377291))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 44535388921925)))) (.fork (.fork (leaf 44535388921869) (.fork (leaf 51132458688581) (leaf 59928551710789))) (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 114912724082885) (leaf 130306155323595))))) (.fork (.fork (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397))) (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 44535523139655) (leaf 52232104534087)))) (.fork (.fork (.fork (leaf 1712209) (leaf 62127843418185)) (.fork (leaf 62127843418129) (leaf 62127843385361))) (.fork (.fork (leaf 101553310987325458780586000) (leaf 132506252353741)) (.fork (leaf 132506252353737) (leaf 123709085524113))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506252353681) (.fork (leaf 8855378520966094717072) (leaf 63227757764691))) (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 133605092925651) (leaf 133605361361107)))) (.fork (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605092909203) (leaf 133605361344659))) (.fork (.fork (leaf 8043744303020015894674) (leaf 51133264076869)) (.fork (leaf 48933972254741) (leaf 102762974726248130400632900))))) (.fork (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 117112149942421) (leaf 119311307415701)))) (.fork (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))) (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (leaf 52232775721031))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119311441649815) (.fork (leaf 122609976631495) (leaf 118211661586583))) (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 135804116066455) (leaf 9076798002144061571222)))) (.fork (.fork (leaf 1777753) (.fork (leaf 66526426882133) (leaf 48934106603545))) (.fork (.fork (leaf 66526426882073) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 66526426865689))))) (.fork (.fork (.fork (leaf 66526426767385) (.fork (leaf 103972048137830297584074776) (leaf 123709622509781))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136904298930377))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (.fork (leaf 9150562459341049888920) (leaf 1794139)) (.fork (leaf 51133398212635) (leaf 52232909840411)))) (.fork (.fork (leaf 104576584825608357357961242) (.fork (leaf 121510733439179) (leaf 121510733373595))) (.fork (.fork (leaf 122610245066955) (leaf 122610245001371)) (.fork (leaf 120410684874907) (leaf 9224371956933029675162))))) (.fork (.fork (.fork (leaf 1810525) (.fork (leaf 68725718605909) (leaf 51133398294557))) (.fork (.fork (leaf 68725718605853) (leaf 68725987057693)) (.fork (leaf 68725718556749) (leaf 51132995575837)))) (.fork (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 123709890978005) (leaf 139103322218715))) (.fork (.fork (leaf 139103053766869) (leaf 123709890928845)) (.fork (leaf 139103322218709) (leaf 139103322218701))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103053717709) (.fork (leaf 1826911) (leaf 52232909938719))) (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (leaf 123710025195735)))) (.fork (.fork (leaf 140202833862875) (.fork (leaf 123710025195679) (leaf 140202833862871))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 122610245099679) (leaf 140202699612319))))) (.fork (.fork (.fork (leaf 140202699579551) (.fork (leaf 1843297) (leaf 141302345490653))) (.fork (.fork (leaf 123710025212065) (leaf 141302345490649)) (.fork (leaf 141302345490641) (leaf 141302345490593)))) (.fork (.fork (.fork (leaf 141302345474257) (leaf 141302345474209)) (.fork (leaf 141302345441489) (leaf 141302345441441))) (.fork (.fork (leaf 141302345375905) (leaf 8302034753247350751392)) (.fork (leaf 1859683) (leaf 63228831637603))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63229100073059) (.fork (leaf 63228697403427) (leaf 133606166798563))) (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606166782115) (leaf 133606435217571)))) (.fork (.fork (leaf 8634112179769926238370) (.fork (leaf 59930430971973) (leaf 57731139018789))) (.fork (.fork (leaf 59930162274341) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756))))) (.fork (.fork (.fork (leaf 107598678058756990325784612) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))) (.fork (.fork (leaf 128108474425541) (leaf 130307497681093)) (.fork (leaf 130307497435301) (leaf 9003074085041039229124)))) (.fork (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))) (.fork (.fork (leaf 9003074085041038983332) (leaf 61029942616135)) (.fork (leaf 61029808365639) (leaf 108203214782563847118798886))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407277777095) (.fork (leaf 135805324288199) (leaf 131407143526599))) (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (leaf 1908841)))) (.fork (.fork (leaf 66527500755045) (.fork (leaf 66528037642343) (leaf 66527500754985))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66527500738633) (leaf 66527500738601))))) (.fork (.fork (.fork (leaf 66528037642313) (.fork (leaf 66527500509225) (leaf 136904835916005))) (.fork (.fork (leaf 128108608659625) (leaf 132506789404841)) (.fork (leaf 136904835915945) (leaf 132506789388457)))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 132506789159081))) (.fork (.fork (leaf 136904835670185) (leaf 9150666052579048063176)) (.fork (leaf 59930564976683) (leaf 61030076604459))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407546245323) (.fork (leaf 131407411962059) (leaf 131407411765419))) (.fork (.fork (leaf 129207851638955) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 62129722712165)))) (.fork (.fork (leaf 68727060930667) (.fork (leaf 68726792478821) (leaf 68727060930661))) (.fork (.fork (leaf 62129722662989) (leaf 68727060930637)) (.fork (leaf 68726792429645) (leaf 110016824868412175078228012))))) (.fork (.fork (.fork (leaf 132507057873069) (.fork (leaf 139104127639781) (leaf 130307900350637))) (.fork (.fork (leaf 139104127639725) (leaf 139104396091621)) (.fork (leaf 132507057823917) (leaf 139104396091565)))) (.fork (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 1957999)) (.fork (leaf 69826572574827) (leaf 69826572574823))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129856897071) (.fork (leaf 69826572574767) (leaf 69826438324327))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 140203773452463) (leaf 8855513644349823500462)))) (.fork (.fork (leaf 9372026984762365821102) (.fork (leaf 9372026984762097385646) (leaf 1974385))) (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 141303419363565) (leaf 8892402629997261095088))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851)))) (.fork (.fork (.fork (leaf 7852679267) (leaf 7852679251)) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330451))) (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 16577896691) (leaf 16846332147)))) (.fork (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))))) (.fork (.fork (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 2007157)))) (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (leaf 64329148571733))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 64329148571701) (.fork (leaf 64329148440629) (leaf 139104933028083))) (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104664576229)))) (.fork (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483732693))) (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 9298276040562678857908) (leaf 69827109511283))))) (.fork (.fork (.fork (leaf 66528440377447) (.fork (leaf 66528440377431) (leaf 69826975260775))) (.fork (.fork (leaf 69826975260759) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391)))) (.fork (.fork (.fork (leaf 136905775538359) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 140204310421687))) (.fork (.fork (leaf 135805995376823) (leaf 135805995245751)) (.fork (leaf 2039929) (leaf 66527500640313))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 141303956300009) (leaf 9187586568371679461560)))) (.fork (.fork (leaf 69827377979507) (.fork (leaf 68727732068459) (leaf 68727732068443))) (.fork (.fork (leaf 68727732068411) (leaf 69827243696235)) (.fork (leaf 69827243696219) (leaf 69827243696187))))) (.fork (.fork (.fork (leaf 67627683373115) (.fork (leaf 139105067229419) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 140204578857147)))) (.fork (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 2072701) (leaf 114852675792889672658419804))) (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224653501) (leaf 9335178535360133824700))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)))) (.fork (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 141304358985919))) (.fork (.fork (leaf 141304358953199) (leaf 141304358953151)) (.fork (leaf 9408965512754617893054) (leaf 2105473))))) (.fork (.fork (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023808625))) (.fork (.fork (leaf 70926889590897) (leaf 70926889525345)) (.fork (leaf 141304359002337) (leaf 141304358969569)))) (.fork (.fork (.fork (leaf 141304358904033) (leaf 141304224751841)) (.fork (leaf 141304224686305) (leaf 141303956250849))) (.fork (.fork (leaf 9482770506747171700928) (leaf 3162371)) (.fork (leaf 3187075) (leaf 3195139))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3219847) (.fork (leaf 3227907) (leaf 3252619))) (.fork (.fork (leaf 3293443) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479)))) (.fork (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795))) (.fork (.fork (leaf 3547567) (leaf 3326217)) (.fork (leaf 3244301) (leaf 3457297))))) (.fork (.fork (.fork (leaf 3358995) (.fork (leaf 3473683) (leaf 3490067))) (.fork (.fork (leaf 3522835) (leaf 3408153)) (.fork (leaf 3490073) (leaf 3522841)))) (.fork (.fork (.fork (leaf 3375389) (leaf 3391773)) (.fork (leaf 3440925) (leaf 3490077))) (.fork (.fork (leaf 3522845) (leaf 3359007)) (.fork (leaf 3408159) (leaf 3490079))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3522847) (.fork (leaf 3359011) (leaf 3178789))) (.fork (.fork (leaf 3309861) (leaf 3309863)) (.fork (leaf 3244331) (leaf 3309867)))) (.fork (.fork (leaf 3326251) (.fork (leaf 3359023) (leaf 3408175))) (.fork (.fork (leaf 3440943) (leaf 3457327)) (.fork (leaf 3506479) (leaf 3375413))))) (.fork (.fork (.fork (leaf 3391797) (.fork (leaf 3424565) (leaf 3506485))) (.fork (.fork (leaf 3522869) (leaf 3178809)) (.fork (leaf 3326265) (leaf 3359035)))) (.fork (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3506491) (leaf 3522875))) (.fork (.fork (leaf 3350935) (leaf 3547567)) (.fork (leaf 3195205) (leaf 3162439))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3260743))) (.fork (.fork (leaf 3293511) (leaf 3342663)) (.fork (leaf 3195211) (leaf 3244363)))) (.fork (.fork (leaf 3293515) (.fork (leaf 3342667) (leaf 3211601))) (.fork (.fork (leaf 3342673) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3490133))))) (.fork (.fork (.fork (leaf 3539285) (.fork (leaf 3277145) (leaf 3359067))) (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3318163) (leaf 3514795)))) (.fork (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3359079) (leaf 3408231))) (.fork (.fork (leaf 3424615) (leaf 3309933)) (.fork (leaf 3285391) (leaf 3375473))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408241) (.fork (leaf 3441009) (leaf 3457393))) (.fork (.fork (leaf 3482023) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249)))) (.fork (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785))) (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485))))) (.fork (.fork (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021))) (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103)))) (.fork (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (leaf 3473791))) (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (leaf 12885426183))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 12886007872) (.fork (leaf 16912539772) (leaf 17046757502))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 16912572540) (leaf 105562780467216)))) (.fork (.fork (.fork (leaf 105563317338136) (leaf 116558433779736)) (.fork (leaf 105563719991326) (leaf 105564659515436))) (.fork (.fork (leaf 138550008840236) (leaf 105564793733166)) (.fork (leaf 116559910174766) (leaf 102266661453876))))) (.fork (.fork (.fork (leaf 105565196386356) (.fork (leaf 125356405981236) (leaf 105565599039546))) (.fork (.fork (leaf 138550948364346) (leaf 139650460008506)) (.fork (leaf 12885549120) (leaf 13893107776)))) (.fork (.fork (.fork (leaf 116561118134336) (leaf 125357211287616)) (.fork (leaf 136352327729216) (leaf 138551351017536))) (.fork (.fork (leaf 139650862661696) (leaf 136354743648356)) (.fork (leaf 138553766936676) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)),⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩,⟨⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 7 1 [6, 5, 3] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 27] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 15, 27] (by decide)),(m.upC 11 1 [10, 3, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 8] (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 44] (by decide)),⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 8, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 13 0 [15, 29, 45] (by decide)),(m.upC 13 0 [5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 10, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 14 0 [12, 30, 46] (by decide)),⟨(m.upC 14 0 [10, 6, 46] (by decide)),(m.upC 14 0 [10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 10] (by decide)),(m.upC 14 1 [12, 10, 6] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)),⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [17, 24, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))⟩,⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [16, 22, 50] (by decide)),(m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.sepC 19 (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)),⟨(m.upC 19 1 [18, 23, 27] (by decide)),(m.upC 19 1 [18, 23, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 23, 51] (by decide)),(m.upC 19 1 [18, 27, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [23, 27, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 29] (by decide)),(m.upC 21 1 [20, 23, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [20, 23, 53] (by decide)),⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 29, 5] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 29, 5] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)),⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 22 (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.sepC 23 (by decide)),⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩,⟨⟨(m.upC 25 0 [24, 27, 29] (by decide)),(m.upC 25 0 [24, 27, 17] (by decide))⟩,⟨(m.upC 25 0 [24, 27, 9] (by decide)),(m.upC 25 0 [24, 29, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 25 0 [27, 29, 17] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.upC 25 1 [27, 29, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 26 (by decide)),⟨(m.upC 26 1 [30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩⟩,⟨⟨(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide)),(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.sepC 28 (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩,⟨(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 30 0 [28, 26, 14] (by decide)),⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)),⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.sepC 33 (by decide))⟩⟩,⟨⟨(m.upC 33 0 [35, 37, 1] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩,⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩,⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 58] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩,⟨⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [44, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),⟨(m.sepC 47 (by decide)),(m.upC 47 1 [46, 45, 63] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 45, 15] (by decide)),(m.upC 47 1 [46, 43, 63] (by decide))⟩,⟨(m.upC 47 1 [46, 39, 63] (by decide)),(m.upC 47 1 [46, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [45, 39, 63] (by decide)),(m.upC 47 1 [45, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [43, 39, 63] (by decide)),(m.upC 47 1 [43, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [39, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩⟩,⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),⟨(m.upC 49 0 [51, 53, 33] (by decide)),(m.upC 49 0 [51, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 0 [53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 53] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 51, 33] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩,⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [48, 54, 34] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 54 0 [55, 50, 22] (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),(m.upC 59 0 [51, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [58, 63, 51] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 60, 30] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [63, 58, 54] (by decide)),(m.upC 62 1 [63, 58, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 47] (by decide)),(m.upC 63 1 [62, 59, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 55, 47] (by decide)),(m.upC 63 1 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 1 [61, 55, 47] (by decide)),(m.upC 63 1 [59, 55, 47] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.conC 1 (by decide)),⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 3 5 (by decide))⟩,⟨(m.bitC 5 2 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 8 0 (by decide)),⟨(m.bitC 8 3 (by decide)),(m.bitC 8 4 (by decide))⟩⟩,⟨⟨(m.bitC 8 5 (by decide)),(m.bitC 11 1 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩⟩,⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 1 (by decide)),(m.bitC 14 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 14 5 (by decide)),⟨(m.bitC 16 0 (by decide)),(m.bitC 17 0 (by decide))⟩⟩,⟨⟨(m.bitC 17 4 (by decide)),(m.bitC 18 4 (by decide))⟩,⟨(m.bitC 20 2 (by decide)),(m.bitC 20 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 20 5 (by decide)),⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩⟩,⟨⟨(m.bitC 22 2 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 22 4 (by decide)),(m.bitC 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 25 1 (by decide)),⟨(m.bitC 25 2 (by decide)),(m.bitC 25 4 (by decide))⟩⟩,⟨⟨(m.bitC 25 5 (by decide)),(m.bitC 27 0 (by decide))⟩,⟨(m.bitC 27 5 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 1 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩⟩,⟨⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 4 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 39 1 (by decide))⟩⟩,⟨⟨(m.bitC 39 5 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 41 5 (by decide)),⟨(m.bitC 43 3 (by decide)),(m.bitC 44 0 (by decide))⟩⟩,⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 50 0 (by decide)),(m.bitC 50 1 (by decide))⟩⟩,⟨⟨(m.bitC 50 2 (by decide)),(m.bitC 53 4 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.bitC 55 1 (by decide)),⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩,⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩⟩,⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 2 1 31 0 (by decide)),⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 21 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 25 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 31 0 (by decide)),⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 28 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩,⟨(m.pairC 31 0 38 0 (by decide)),(m.pairC 31 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 41 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩,⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,39464439812,43759407109,39464570886,43759538183,43759800328,81366276542474,151736094461963,81369497767948,151742536912909,327691245096974,433244361363471,433247582588944,59379265671186,332092513292307,340888606314516,464033908625429,340889143185430,464034445496343,464035519238168,94567933251609,112160119296026,94568470122523,376077273894940,376077810765853,499224186818590,62015180832,62015639585,62013018146,178140481753124,195732667797541,230917039886374,195734815412263,230921334984744,230917037920297,459649822396458,477242008440875,442056560644141,512430675628078,477242006474799,512426378563632,398961164933269543421546546,58794086451,55033827380,63089512501,63086891062,34536232497912903700536,178141555494969,178141553659962,204529834561595,239714206650428,169343313154109,239718501879870,459650896138303,521224621297728,486039175204929,521223547293762,450852653797443,521227842523204,486039173369925,21745864775,25503961161,32174977212080062009418,208931102888011,477245765029964,490439906529357,472846644777038,543218612277327,490439904563280,543216462696529,204533591281746,208931637792851,486042933760084,486042931925077,490440980271190,490440978436183,481642737930328,34536448719079703908441,244119770468442,244119233466459,525629111111772,543221297156189,525628574109790,543222907768927,525628572143712,239722258862177,244120305373282,525630184984675,525629647851620,525629646016613,516831405510758,31947657319,33021399144,31410196585,31409672298,33021464684,31947067501,31946543214,31945494639,33020809328,33020285041,33019236466,26577834099,26576785524,22281818229,66311590006,67385331831,65774129272,65773604985,65772556410,67385397371,66311000188,66310475901,66309427326,67384742015,67384217728,67383169153,60941766786,60940718211,56645750916,302267762492004626020765829,274910391472262,266113224183943,266113223659656,266113222611081,274909317206154,274909316681867,274909315633292,257312835670157,257312834621582,257308539654287,556419732115600,547622564827281,547622564302994,547622563254419,556418657849492,556418657325205,556418656276630,538822176313495,538822175264920,538817880297625,279308438048922,266113761120411,266113760596124,279307900653725,279307900129438,560817778692255,547623101763744,547623101239457,547623100190882,560817240772772,560817239724197,543220758712486,543216463745191,279309511921832,274910928015529,274910927491242,274910926442667,279308974526636,279308974002349,279308972953774,270504289996975,556420268658864,556420268134577,556420267086002,560818315169971,560818314645684,560818313597109,552017925607606,552013630640311,379611858025047785011482809,2416744297419774144177620947130,2416744296976998188237481873595,295012731564574974149791933,2525699939344351588941450088639,295005647204103767823323330,311907879299243541086212292,23909610725211147210949,2416152775,10469216456,36780085450,38390698188,40538181838,44833149136,3490025682,7248122068,11543089366,37853958360,38390829274,41612054748,45907022046,129756600832223,116561923903712,116561923379425,129757137703138,129756063437027,129756062912740,402469848453349,411265941475558,398071264547047,398071264022760,411266478346473,402469311058154,402469310533867,411265404080364,411265403556077,391706724319651455163306222,31289353326164871090415,33650536567599693697264,394124871286943072905269489,33945864629959086248178,191337842970867,200133935993076,186939257491701,472847183614198,481643276636407,468448598135032,481643813507321,472846644646138,481642737668347,226526510551292,235322603573501,222127925072126,508035851194623,516831944216832,503637265715457,508035312226562,516831405248771,2525699939344351588937154498820,110874169607,2476177510334501902959958921481,37635807919851809476875,257527913381994995692802317,111947714830,111947911440,110876397841,20203726429766389912307142815322391,295012141304800008190693656,473913975381508598435877148,2476177510334555939557612818717,494455678061052546466844959,2297839181240535331792960917792,2416735834053376898483818205473,295012731600610359648588067,2476152119350389026202514690340,2139382855178826834701491671333,113021456678,116241895719,301056917940763964056211754,24989077512599129068293972283920683,3793203039553154290014651683116,461828554846805749273661744,295010370147117758516138290,85080409585223917500413821525277937971,278084965896596592349352245,31288614639056880046391,102823137593,102286266683,113023684924,2436495720376259463441191375166,297423793991242605182685503,28042366043830084112705,229723062631056051436032322,2466273990020326973536880857414,478750269027835068952154439,3819501137640591689,295004909280271238586569036,308304126367774272855937358,2525627403204806843238224007503,113022505296,102285087057,27747218134252147839315,3783299521305122794240196153684,308303240906006947791933783,3367337156862788469287586763097,470277161668759962972721498,67797605706495997883648211980384342366,301055294375075096216506721,27009186215327559356770,105505788259,102823268708,461828407236833154376339814,3763492480381354750471275680105,10304702164991478401066422056653164,111948763501,301056475002715806500065648,25475914766627096899847914416869745,3050424501049752422387882791282,102286004596,111950074229,4129922732009881355041239863670,3793203041324257920268678074743,102284038520,3773381483992414502928971338105,3525797111177821447951515521402,37634727005355653271931,114095001980,284125610047548079492993406,3723878399419406515654096589183,101211345280,308304126367774272855413121,2079960525695456527984223687042,302259054529800367040696709,297430878405763610013012358,2436495720376259463441191571847,36749283289814641971595,302259202175839138057359757,308303240906033336071000462,37634654943360616010128,295011697718145550341771665,3763492480381408740881655828882,101212262803,29856974740725743986936139547644308,2060145021258005580073207796117,3109780340941191454815375233430,308312391481982579375968663,301058836456188620449812889,24989077542822864908519858592584090,70456386216624323759461067773664432542,111946928543,372358007887384040822149537,2436495720376259463445487063458,297423351269384840449135012,461828554846790351815905702,3050356800613450062417428124071,30992789678531565876414272769593769,30992789678531565930457468298039722,1938453072505124126963317885601132298506668,479948568225676996370370990,301058541254246842370396593,70452816175774495827795735522111001012,297423793991242607867564470,479958604479581744309408184,70457359891139638563532955323616924091,110873776572,115168022973,116242682302,3773381483992360453135567294911,23204007592447390939370031166296512,308312981777792938081489345,461828407164757958756635078,302259497341767518455140807,24502240263406274219370601326875080,3783299521304960605267365433802,2416735828444972180940004954571,295005647204108173386584524,114097164749,115168154062,3119720129029576518541408604624,253228318989209752806616308309103350231,2545513032866859723422497837529,195868859424670205243167194,27585315141253940271372237661835740,276871759909884336914338270,3723878398533908688737902825953,116242878946,29856974740725743914825768682164708,3763492480676610742045980365286,84566512104,102283252201,3773352469772257303686535320042,2436495720376259463445486866923,115169989100,3773381488715303467134850044398,84567298544,3119749143249625618192473395697,379621450313938518376616434,696981374102783336583550534367036677165555,85080734083956028483959120700346536437,3367345621852282965716307153398,301050571432061101766021623,2436488466673677724694029636088,36749283285420354081277,3783299521305122770042350047742,3763492480381408725488492253695]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 56967201779468439963601357044071068296016004930698091480712272000944737121027964392811935618715221107268027959216700324201484735503075456891473828631846129662466900901512573603121014933771736037007711374502316555319205244561829838185071830291919222791642339236512992967434145401721522479439321771752007308808157168814986046125113514554807865756761374743979977721293406985199129399874731701584275725226484880559721615411400998089868185149860189228934453548477405622648912992176023740480626097810359394219380909734397919249897602344861463046610925638326525182610325193071677539103611454711650952337367857160708657912278680964693802162272621099221526556053048278940427320083885546717284108861840111624047242499404528844775539833088488148736225083796035768783047115871506772254482622855890238022097748915724803160109871375089214836850784687913167185084603457510361094750141441034370345518484837068425960500459434114025947125810089614098485135409067517137521543633970809970376269578853434690417202240946524107475432235560263647901085255705030625393448426558506723263865890611566877668202151537417543451041260510690500896348854288846424393135073724915424625836141754568964275617852353545073469232703562957899368058854029374251693381663485101707764616757030701722480217326000542653582283050622980263021772210441417737283258272614260252522582873464389859489411912737121771288458937857265722823342986969442106210930063626838121248759226337672024090818750829803637971243207587976491663974545333711878198757682989474478628571168873962280163932032130661835293332041072463208478223551439605182671717773361317971339275533254785268078204680855937099376542187134707975336704628257129530114064230306849367115695822495245769901323558361078247250250633671817807007708939641849379069451224284881264393164812185022521238387343854402856759628260269963974595922070473927478461629433539834284900325260528719420599185160701512861095479572054367741127668946584198699790002627544788101717934349554841067315182763676563096743045809661836901115019302002639552066300740445835712674769083525890391254766570590565304142039803803158046170029934399404207322586070755361015110174808284291032790588144113496809861066767048313428189999782436719757936543821241626657097078837098424449129609457189868162982893627113527676556127630921787259232087965027712063666845681745811227892838744298344260282083561865547484620790029715645114979464608060803089744390344130820140309597797046220967165854421813491395204985321269865166652196116024745011259354401433584811101473216832080420404781280225180000184535109542404587322156349563033112277274841828353510701246470725288664783380834908848021840201976325136711737830512789611912314730251161607125618903668047079220020538092965184467502945398653967801250677141558183816403077098721553816423656735073917412082092451127283195256746151230801556359306126542632661934141710417687667303497603534730231348649174386796065926679423940581541478923693536100605739205318578283903416917122619829978954246137525553092635693005352682280074855025391047588239635974913309112242275184689829793224605879415953438314276816585310120373657299408575960331073197191080394698695530390956065218205088002279485377706810404488266141683497937436296242130668989533254850851920769317275769904755840164858659521198780642279105437739127325671816822575158326077795806775194892494513044222034343917332567517414502121184293739727185290687560030293142439639179345933329293207785331407706639778157790775531147962740626073329670446137589358715357270943087773790116547051718750822450809155892035681847578586957199847447231086977169874750402372535235756026998751367130313736374606441560122162652311409569151386187414402236903317636821117013743210980691749879298523976792495716133201574796229652790124657490294027376426340089478554531951032882282613144243577224915785072683400242445906841300982913599348917073973972417224351371136086748522922262562469710690184145123494528170091262001611263197553654177917094791975157000402658980237599057956740474964630401458477307379489059016986451767431873766649302859480896832182226731580210490669148828804827261086585377179125779719457896187400645701441772464877949679912538500921846999087344442849856847985682031417253663667003184598759315160242518640501639874990075893479613804336916416089902361710384167503060239365418280899984935866379067998313387748201733163602412546)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [32027223089113253712386,3763492480381300654490599133699,3763492480381408776077034000900,257527470516024240295744006,114094019080,110873252361,295005647186089369313841674,302259497341767517918794251,2476107384224474260752938897932,305885979634683029876969998,461828554846790343225610767,2416716485041508486718147039760,305885979562621037255627283,116241764886,36749283289818937463321,85080896313544063617944993504364597786,305895129976429694563029532,34831632655246777520670,1328621887211119427156409920999575716368930,3050424501049698372594478256676,111949287973,297428516934256594264887851,301057360662648111433388591,23204334447303388507430738125689393,489630011036498777707057715,3723878399124258614864468775478,9317956058027188911068416241286539404453251273538647953982,32470161148251430588992,2228553225847625515833628430914,454574999821002989960434245,379620269776376397172642374,1383071049788908313019821153672947607474759,696981374102783361978372380764608531010121,116241961546,2436495720376259463439580762699,2436495720228595412469614744140,297423793991242611088888397,28337117550869238256207,302267467254038449236808273,295011108088938300936131154,23041728536384761322409794609123928,3793203041324257920268679123545,32321614270791040504412,3783299521305050712447506158173,696981373615698460698393135481845781008991,2436525943521749829172438078048,2436488466673677744489534001761,37191554706249824997987,34240472037204135481957,32026394321216353145447,470287197922664710911758953,459410703171527897864082027,3723878398533872701722326569582,30506011840789780536690616122511983,232141208409159846461411954,2466254643221995685269370573427,2377097571032919215550838608501,2515784337298990690040006316662,2515784337298918632445968388727,2377133843235266664079709704824,278084522940520851268702842,2466258271770738362762127217275,2278072040624667082946726859388,2387030107042468368978693591679,2466254643222374073399976661633,32174472690159777059458,32173968282603196322435,27451601799733551108741,34535655966782998516358,34535439789602838221447,31583672463447323906696,29517529023204852634249,36750039967126250623627,31436639013189729227404,308303831273912288226480783,360275538129065881879253648,360275537912893099765469841,319167042423477278177628818,355439244482743809678217875,423138205676134613663027860,20203726411630141056451534640910998,308303831273901293110203031,406213243949297436000260760,324003336069786156507730585,295005647186089374683271834,297422908529495076428681883,308303240906033340366492316,279289906697023172663087773,1257898213499540007081870234270,30911660032861337989466484223644319,35049271596843900279592537636475552,4199191752552384344279103410849,493256788495342665231176354,493257378863210619048628899,4120007120223468589941995541156,4090253029095270880087980479142,4090272371908672979719595070120,4090301392622498481251604566698,4090296559280619463344416559788,115168219821,4248709354123799555275068379823,113023029936,4169524721794883800937960510130,4288323435380931724071840354996,475112864947218479671546550,475123491568991181428036280,484794307758040261008233146,489619974782594029768020668,489630601404366731524510398,109798789823,109800362688,282920816586847326348251841,282920816586847324200768194,282920816586847320442671811,282920816586847328495735492,282920816586847322590155461,282920816586847323127026374,282920816586847330643219143,34536232493511633539784,30255578934535570723529,34682797512225863111370,28337333750042583896781,28337045488880106607312,28337333719256258319059,32470161148247404024533,2416677798529620899475105157847,295012731564541987458781912,19797969280834683930549271726265049,18661797771563159662425473600721626,2297839182273679111708331840221,285340734711818994744169185,308303093296032159240262381,2416735833167861145145346495215,91354736381896747768182635488310853066138060854003,2525695107773648276458404778740,2416739461273719756116578145014,4576066273292423928,3733781919733761615448401384185,162184964378319168934655794120283394813,34240472021809630515967,2317670402747001198388252250880,308312981777792936201655041,34240327906621554660099,30831778316589461103425851427263238,302267467019816075650634540,2416735833167915194939288752941,664272391165903886098524722651838063973167,3723878398533872701730917552944,2416739461273719753907621892915,27156778182317086839605,2476164203885642158507327034183,2525624985795799388758018593616,51628966326580873528271524741052907308340216998745975914107786,3464761279671095426609973908919960755616256511031936077659955655611308,169496610900009478621999877383841125293,308312391481982578569745329,3464772798202996675059942858592906323563545616224013948495801176036291,28383418772753784181103152895098951569488426367127300789017436413459698637,419651474311112922814629578424039493194522549821893638751512564704,388385280612314274728578638450954879662814103113872925728266261482,93180944313636980112086528955867755655707895010289,137396319700898302540392126361774445203866478318583,232515420487370948028299395290466138372070401348882965724360874825030943380479]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 111322518663087792771766885474226474364854208916923482796072103852645842221299639762861065477774555399915238883609630594028003202028935909943966973802158953003232641065199519045622611031673756691110774698897362927347450307747464086944050822719163310091832633575170234078797458014073277847860574332177341434060102746930909801328963715225286175109840127989961924690984460046437017342849570276673901682207073623252359718789319314726436855181407778283677812863757774848964927987102841985852671822489869613195996367109842516398546829618541168887413582534403635292546829989395840726201443717493578865052738931713803736978795986722171670060295780192611030901934238198169939810060054666707423219368585310509627292436009695863125427328698705276686054496428849929907203297468729512133925774618050585732985393268633678729864832901603038579418386194853403958494550530812706675540594791245417729569714885458984589404005777355442466969167329789578351577274803186871583962078315674492900786864057611163295209929459879629200750959826920401576440406952567398649273625897561364811722937431985668853414451813943615544911856026613082101254458349215893152060973368785411385328663246569381975699792131030234087496317925445898051188494234165600463183968391735465795720078780326480244819487255577639904217918585691599319647370109570735278925661487517690286779986406945135945736706767591637521963080190319315663512283111394601823709750783035994699324374289309835472627794534639677736917529530164478497370562296768781431555061645217063733318634026743645052343874521500010882794805271211467620173695001295803188104247679983032783535226926137672510067438157845842662577265704758614134440586000544777425148409683001962577390313985850132414319358437039546641294864379074877153317701696886600092575356410963387598347668637173411190651557059747551500022860709148972480649223054038972898892071231811820290540427947828308883407991690600252749791737048375353339629841141144026457484553853514595931753755993756200840645998560063789767828850672152057048189933582911628471101399695627621674520845928318966043106681134475708521905541962858107911381011652685074316274049866158342799716923188222616577508684194333946027023229995279462380440372797432137109612082093398360215268355269868484175934962004558662527052313495257380996675769704976742940188857092205850948030824881026620372942247669781746285958995236787817636918677036008645113138956359261835086268604159338167454988265219187723253766185903879873721479864150091903749712070504756282262633332241294318371014855275855648757435834120853374003171025491119959734575294917194430583708883199174765726716043773036452497521146263955274863158319527484383088704415820888586784943513030392781315133457838109102083562099607274584927185843931503386461877603192979670461479554925540221597535880409391293827624288277795046954101093729073582147757949530683333661144223487716587021461452995544493215706196703242702847599457244470234005737448894683630473024403813827059060212591495306837868866935534359407074214603471124320147712594044092797982899044414203897737002849225068163999104160025620991459973550948392668855705611111395220785338313227964351057516791002458367582669645180546256298677158047957949366524817621843439117590182145571947212305066364616312333700392664268605003158529005591341853871282123823695260470560998634126251208278372476729136323130326894941083593811634371136546360722828640807368039802110540985984776979413374749729722180309295975546031690858623319398027722995546863739162389188915424980751489686330589592509220691520363326850051732149805604322017766)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3733896767834234999804323107913,264782796933714012697236555,308303831273901288814613580,2416739461273719729718365951053,2238410805652363463629657445454,295012731564508993519981647,2436488466673677744489534297170,2466254644403037751711425893461,411048357058066173695497313,11107099725437737976175302757412215103877551205,6302334118695614481596126564968346836886921775403754230910,297428516934256593191146624,277154422952952319775224271699651990663,91546621066,3060342538067312729345789695115,3367337156862788462685952021644,3060335275214119078536250463373,84415389364680805606876328701983331471,279811905220486822755186768686405522577,3763492480676610673863373526162,3525891407391679324835229602963,84416120135610193865603353880189965460,2416730997464582686614689027221,28337567983399742739609,37191933081186291553435,17769470778161000238398614088029342,32173968282603196486815,3060299007143878265346250642593,36306615475246240863395,286549955535177423356171429,232136190786740387894531238,27451601799733551273127,3109858921414632362678089487528,2337514919485481402737951380649,3050424501049698372588841571499,22717170333585195676965467746669740,4040787420632753455921579234478,2287986436843855914930518725807,2069121502376488532258625379062502541661363,2307797108824925572868450817205,2436553755900015493231129433270,1822468997229237788991648175288,295011108088942715088803003,85080896432399607344587011642351162557,45677323562231731524274072920384882694458347558078,17363723556929452935472018985325759,2238416850724183394544560215232,37045314008291889779906,1901697158710340292683254207683,28337495925805704811717,291386101481450518387627207,2297896001934901052658784933064,256320609110236663533704393,295012731672674566862410954,32911838036754411623627,25475914766627096899847911732516044,2436538037945628872629344212173,2337507670653596706381431477455,696981374102783328122250460749541778822359,295010370201160965587342552,696981374102783328121069797064632454517978,1328615238961551985241418645183443440243931,286549217611371284277499101,276876482852898336196400350,164178806342241250217923298087833441504,15578742729772703643040896451089636,1361285005047542413680355517571448445080807,1285060426603059688528929517060357298853097,298634195694498312483771627,34831632655242214118637,2436495720228595419067758449903,1339506269842911637459223167849955852293366,3377240671421038765167847544055,297428959638095568348845306,286547741313379242513241345,295010370201167567220512002,34978918342278345528580,19797899952564673418709661704131846,2476144860924882312057794303243,10527198655919913101539439535556332710306780436,19554590224376052361844830953805077,286549217611371255017379094,3109856503562993133419739550999,10225193418219527299371861103900852836386578946086748230955,28042438110221288936749,2476166622032429292946103637295,1361289658887129440048280389664088835233075,31879811277092125316405,696981373615926269470915442552304879703353,1285060426603059688532029074533869735122234,11151418072988325298710315240017896426721776955,10385811996363685016678019982038333,85080734113695610434880810926968804672,85080734133492979066594167933251491142,19230042004891513066336222298772807,2416720116099134423836301366600,259947093583189105867265354,2476177510334664067738701993291,2436561009897618968197820126540,276876482852898333780481357,30992789678531565876414268742538574,3050424501049752422387882267983,380830377250577804051322193,10348711026563363692348696702363771761456059732,301058541308287839143499094,229723062631075845329589592,301050571432054504695731545,2436487257009826217531498337627,3892234614885201898028365321565,4143813095423579486,11463938871865193535575097148796308482527597924,4050661917871631396599383659878,3050424501049698372587767829863,18243686561005654557808087485114705637470836076,37634727000958949561710,3423140386208716144,305892768649057679571948914,305892768721132865795921268,257529537037775644066321782,85080571794990405781694210867874370939,2278081712621519810338830161283,261155133526676654541411717,20203587747835531791125457663956358,31288920883831541241224,23203690676168195185877944975693194,769327895348585752147964668575236913063164608867374475,493260478438632557954405773,67798741600669224645452894423341995407,295012141268764580006499728,34535439789602838320529,30506011840789780536712614946051474,232139437269527187453941139,24989127097901136677734560738088340,301058836456188616423282069,3773352469772257303688146195862,83086161844304760256977487909752542618,1901671769201714720458137408924,308303093296051953671116189,10304682343441378528099473394308514,44214974365898902536844484252674918008472383722916,2416735833167915194939288622501,297423351251352848142472614,1355848464654430051048671358871071753246120,3050387024349290319090063021481,3050387024349290319090063152555,37635789863667294770607,3367345621852282959114673984944,549962108707949380422198944963818795701687,297423794045288006176937401,302264220284781517201020346,238184952586128548187149755,305893211515041631793321405,31288416254140858668478,2466258269556732706572237542848,20203389670175691212593698755843524,2436525943521749829172438275525,165508034338026164024539543124255446473,25533338594227804313035,2228552016921805903403476587981,30830500685096632955841576960923086,295005647204103770776638927,295010370201167567222085072,17688162846152130068757161623688658,696981373615926269470767868599715203159509,284125314881608709078586838,257528356446190115056555479,33797732162838648165852,3723878398533872664338930374110,34805427028982903952681496392340959,67797524626382444011397843746247808481,3367337155682124784364033807843,2436545286334863663240038782436,1355848464654271575380829986612979884365285,2525695103493445145635467236838,33832327020619486815331351280915945,1355847134777367443422545915224913008924138,1260165177169609706096111527340017896493736958324053484,2545513031981398008878019089904,6032620893468080219985759675545633476001966761892590392820,2377133843234582070754981975542,2060175245436675758910058468855,11374741344232818468497021371759804547459978746,4090256657200949340478120760829,243021246520722781740602879]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 562985161438042607618611105450503442820999058478365701293398966820526505253641322194457467207879045659615459231935297841416473843133690788098221814767828030798957641751871610563195424075808162740548873370900816015850435333720248789088359081858724577347511469576063436047573124196105581379374940740910411123661483935162485790458349599999114272494680701319998143563536541848048819510195702734886480892832919313275386682957024386864491088346954380834263347008010870675954889162915439394833073237253638706183920520056827783915705275530813156192559941774738151628487356648537242525611147706365376036321880851381913480821479178090574959660532374295149687871578072809511792683114469672731301502376657764710319959477725717137326790151335345465950643423862158273089828530894421474900777696535337560978111257506911669717538735880681345649212840609787041321621484191537774850979176399280606221453520382584282276530238867517759336596058352611841937114567559447988862727673969013305292417873247941653355614345070617560385888936048936737181971393979431268526691528508694201153515387963965590455097075142374000390410898910469182760838166824952022206723505798304650545431188428567383096250843549686040265780137068229051229369676239530503178252023731206166297522005190778119361018292973394438068251525678680694991949858214916582121320827369040134042166194114915102198963900679466757246247290458278784491210388198440394939326487557147743288181106815362305638486660344608523496425143728347898385807401886967856706407001922682279591502717465691604315192350228513250846090691756566108443421050592572635711767019108488309709188378798034891320837602420355946806645222785992694194441329396194837940374647575198471339622569609957321773690514413848411017531949325746937307062328127068967708671729115605829337602178766074926636643575166529847643544836651318840186076975457454481359522239422734058151697405211940099238460780359134413563675710741212365534324237856691847565311396117064108013213319077797925793706790776965446397248677914406456283334599043765144436870863572170727953362490239729087152470244980716078541650184597712091881336660802961473415927169379122614059089609879202541021167424733550755109521131733045047994397398470117753251161528765561817647096053143508780264542830345906776728147753426718722656703754181924701381314054268446591320270480188415063522544304608390178253583039174901520184980882740284940737154602536992574583665059772323545468537408524325823721555727397319182694810242306273688597087268269107157294216873196286138836534310355688919341582353294672540109634080030624973206902801191836026102389386213076405433782232854241517473952401786664279093989667042689146020693918519904180311184832372500652793571142074676059741929210665993639392672729769689241899569185040212728116820351788519783699418176267377691661725248579937797947407165562534321906260742660305917452689077011233775281080524500899696412350100351566749961631350333669202288629459979593677579145391302529148049622689152771657544000615072758502034421338182183273256578123537157605682994982473144940002555732004665727549829241032048448573620805836831560295563496946266285223736001315307432888237670819315609469553765921130633438172061427129424058116104758575841334495042739188182805404792098740744047565138794186042407079601352067298441874600015131224192300549997344973328345904291385733805468376165464712267315511253855490523918281952556776313688215227726422123460969217143230763842244911119871336905046265037188362625775232182271201702517457528224234635125569601717727465342927847267254440)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [308312391481989175639512576,4090301392622498481252409873921,34156845574283226997105035301393929,10385831803404314033131170755810834,411053226980487224038823449,34156845574283226654767691946825253,85080734133492976262689068722957358632,460614315662265969858451001,20284826335851861729320266833139275,37634654943364911502924,307095494705136548119057997,27585225980556892053241351174395470,3882326258719940343936451810896,305893211316826068484101714,32616690140372225660500,290177470341320526220236376,2436495720228595432264582239833,307104351286161486278301276,4594082886394811998,3927605124642084447,31436639006588096058978,308303831273890294772242021,276876482798848542256010854,295004614078322860752016999,20041358196074371364461795717682792,297430878387744801109087849,264782354121762259545855594,459410703171527889005483629,259946208121428378947196529,279289021235282238562309746,499298908349725261288806003,454574999820965605759784564,411053227052551430178739831,2169124850849731419436969727608,2268179400643084937144448980601,3050430545678742395942117086842,3367348035571725408464978876027,4129922732009214690340228732540,3783298311641415384663353431677,165508034338067274143738734399155345022,3723878398533908750318340183679,3763488853161210071018967537280,10304612958345950833597208045688449,10304702164991035805239073043879554,1355839158841326767592127601925615356221059,10304702164991478743359784409110148,1263270388984785606976159265425265105311365,10385831800987052239343518724265606,1399406600569481631549640049123359782344327,34156845569442210263649387090318984,1388518230010332960713868485348841427572361,25070296340730316931745904729921162,10385831803401509677656611004126859,85080734143368688774363780433075672716,85080734083947566003203784101304637069,85080734004719403193737504735049455246,1017785366616355736772187849979763398216596598760806034,305890702577699229794440852,127621060551248802435290570665981122199,37045548195469024040601,91354067310515537374056448914438680367500294624926,2139417916241367092773257385632,2228535090779325331316591236770,276876482852902735050086055,308312981777799533271422634,1743228743095197694121862141612,2416730997464690779602815686317,2228535090779487476296339363502,212796772756690750714386095,430393531643407235837728433,305894243703966059134752434,305894244640800547561445044,19797890041790804217986280237176503,158193710132211755781249296707784545976,232139437828081297414198970,232136190786685404796589756,1822460533715320677875035838141,296213834703536110908839615,372367009952535204732901057,1328615239042711351141929650579851876243140,2525695107773648283055474546373,3783299521305050719057461843655,37340209683300512241353,30911541116865416832086569659438794,478745840980458690870122187,696981374102545613409348063619647491839693,276871169560024181851690702,1377619888536661486943304438776711018976978,150218342226820857967099706199779579604,301050276284162520556803797,165508034357877941549763662685065451222,3367308141019678070733075486425,37634727007558166058714,4107678716832421596,299841940706251253621757662,20284846164660830155138099798447839,2052668318163444066229437635533237417285348,307095495515865831752832743,24502408684908899884795727566804712,308312981777786339131889385,13387648225734119319495557042018029,165507790582669788243555286333932967663,165506898364632036568592535139112720116,297422760703314519340652278,2466199027616472814692344633079,165508845664166816709109368794273289977,279289021235262444668557051,3050424501049698372592063321853,276871759909884336914470654,2416716485631804297076852037375,1388511583788808407550309123528258266076930,2228553225847373301059550746371,6032620893468080056648893757542394759811081316034114754312,77050320649,11106936363313404809832642146229663786092992266,83086161844296297776240185505529599755,276871169560024183193868044,162184639830051325739460424228714714893,473913089847716669783807758,2347411190672353560825658611471,2080055731869835063319260601358853244458769,302259202175839142352951058,1377607923699847395715645959524531767875349,1045417885457652033969117699810419135354647,1328619227943643260345179929275338797881114,3109815400085126236027799639836,3050387024349236269293706843934,285341177433676756256200479,1101584942323214181523537684550316764228653585261008675,3525789855851890215112350799654,488421675008216574398109479,3050356800613450073412544403240,2436534410725430145571917633321,19148912316906225125729595191334700,37339579100177643247405,3109849250008075445639591139119,28883349732136901950712539292800817,84415795567535306647334745246839346996,696978715322154330954464206320450073663285,24502240263406274219361805233854262,1045415228786829455761797949068030960080695,3892315606715947087957032310584,3852701525458814919160260335417,4011157850487343594347348236090,3922026173857911161597739407164,4011157856686458541390476351293,3892315612915062035000160425790,4050771931744475763144120211263,3931929687973079256753804285760,10225384981258663176892236027413526785121436222618910005057,70157654437044745314441456207798624113733402826563,33102794100192273748222809993123652,1260188561508044655911585185355918483312165798616962886,31885849523972140216861078991050567,1045417887567339584087673761923824240170824,33183923709585428626567723789522761,18243686611517535748265115081422649414880794443,127616192277695365177293577265677211470,3892315612915062041595351144271,1045417888541014099398050326985730058032976,1045415228705749342203498732358870035994450,8564166801397063399298435805408245472586569556,8564177683784798918624673400602329491743905622,295005647258153567938287447,3367337155829698736953710188377,2337458097758224101335254603611,308303093241988962637879132,2337514919485463383940321646429,1388479678179248478311899987806571508799326,89890915183919692248498888394847221343171152713568,19959772942531243344146863953221473,19878663117201894164443839388981095,308312980876996044913448810,631625222361400860412625312357990850500459,1901697158710196192870086940524,8564041564191484886412073676820866642938566509,285334240503053924632270702,11285462122904647062242449844965344086901921650,8564145010695967387958122796378375657061816179,156864482255269084122517870610877519735,310731275904626796955441016,3464769506792049426895045154688892059831081567889042276490199029421957,533215819753032602762424603929528605574719571146051985176168683253296934021273722386845095962674184056252605170653089,126335037738213551108942058391238182277935119965560653106070565765440359674851047638603735,1882538761767946945264674796186279051559703404436539851935703542921943719269537781,1556421323877208901866168997784363527013851306766766903346289321321124181092612246489825515519]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2405819621963941369147644873241263473415147134989283804274975827671517203603024190692637889497362963204234278895862531579028173515890210463017657585576654482192074702110902049831557395666899498245471241862472805915561251452693244280486110244303628635330993306073178639921034029650537558981383137093738543776656431353183987445345800233872262019581666138814202735592678731854768244168868491864985244587170465663624158524737200585274164828302023365996852514542619599457481001623177651946889243026193622354154642040990436471579739676080784163344853591486955752572652394357872431200923740159029430363891954130453087369060345001451749575476935115413159831182080392834660580563305919871987932319260385703886311081114698874057220400107136314017644237298772356779462259242165297703639545407416404713793999528498853925032605797823979555583861678759765258821991670826927453240330268407731814100556375414342100159298846237057222232070926903751005017240936496779038302251287957394024451942682101209213053537401516626097707274507642369852124629959015411056160538403892178351232996428935267759721066916863412611008914611112165950683918853507376050234013400874893287251603128130959213076051050576359945483089132571122491243563263982992398061954131811361639325322346012461841329525419605104756280200137617479624574274658081221058890878801558737107958802243935941791705483458316714694569181215363221527173602774129631161063404487460388828787410563847028359745357117374825858680551597153386998495613004155461880023606061137476607596442088267749104217951820584960813343737909364824226812808976956112276961197184110068453179956153859041575834492642496342995350067701972161542410859285324950835076463879212444162651125495692679766037688735243992211577485070972417807402159931729201989932925684067096791873161992237612260068242737066873250529081114122436827603046003678142230707118181664886358181465428775890156603214080938850898651071628578691708320465468095622728892168159037137327819039962772921946388096379983795403620076096626279239422311913707502759454985968632378803450504012235305844663887534594978701737367090223652161866479185898571403877714075995988838715397501310156394043648912357069523031664714971755996540209399796650700768380177619005939673193902664570227840559014046881365469805469375851590547214432063481686479336587009660973389190583927477969278901201139139652927105789820899505843964847381402056804849935540449001276711507268175440426633224687247468550069837032617551763406476988725269539631103939925736865719182770772387320296718463362247010996326751182393565033427840179255324620042514061582294518512751124857511239580035151562846899003732342700140097400701238777656936679904678068112312027235650115894227845949600511767755835996548324305237606763664711293598368636295201171572490590074082867533339256767404708441711427531508152293304058280255295446846838567066491857964897055463245820876953211768371523613940753193347863275522783168458894369196744092964064523261673285052628795048380896726547105105321363339012202652679496530963728433637378761035132333831823737421094251344721907432146504114333099873263519812769328824275054783194130342879823255028326217216749952417266202859849707878413280879716538705715303006949990178338459829854579414285754600991690762040324988898770150702512537265079255085627296175556953973488501878442742531513467871241095073242318894420838234619462972293527841444590757465578532783496927955454355454669124816310607631168165852044862212712499487871947357897549167335505827103963213111593183408527056553680520846262209899243509564077890550020927445068964306345384479488192517061999835468967071430)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1377619889266828232674764574038812065273945,422945496434576335825834172233985867867011311537268419284507203747,5082265909347024365172429729487232281520630113186123781334235967854768,11329824031917870952883591243566512075377219767,3424283503824602845035035876359644641052517771368776525213565316929737,706453361795629493976918197292561159539853017052256464,297423351251339651318585553,620393787762087935201578825331140052308163030108382303725187176672,229802868531155122940537582602754450882133651430073619314411670511579187550518,28383391799640468905124209907791299382459730903134690777558026239559506259,11676250146406300793739129563944480618294041867297577486936641810412612105572172547254642195514361147835065603236786194846134706867739058,130194354196855294130081689841209095501752043956331114152028898660006607131898587410551630394657315672944342943719292551662541061921745477284178698576946031061182522022651775621599,15892865502545812120697853994678848567401075967443180055139668760193652931435827891058178371482617801754295677979275379617931618680503652486485027340072995488551886363981715967]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 992701119383189112490316031393467730859301186286230919078157065388747809619844663390716564297722561861677009883331610780098965303382212654376415400790157030473621142799720819052221984635108148307091776757421883189542611616495791091358290037410698365947695500605991041800803162709354658396559764253969255385702110697468769401657353737611777770891812916659987745899045636427736647057550563937444410598216729105392111762358380455260973024638912911999205334510231312468703825315631121933263160234101038232410124030453070455441991998589620562840783729428500594756340206191892679082973944846362507797592623841751391047728341639940227154490078908508187907794947637151428811306271901832676631228017317485019261224761209443733160433585057357827395862601775911885108185207949570387056144164510743732241201654389587451496738257391924020723745572753467131820244970063894630073535722098398625183913094237564183791925391928005342262555656160068676120039597836783654941880876586755853462801491533316713431855928710309826428707980935267419303120781268511474195127733079093220772720611971198983715433149857965416867749131915441378444578087947962080638567091730952831847735850080707098789354647954211841365052933377359254699478741844347732531623528581689311660490990284134738065255333177629600248964847918879608873466589640280538110425501195991842175976349500789258426380751595373593782758197463026750528573931973505863627541066770638884910338864230861538329430534443017051196866866644029009194195876347950301161618757011825229005666029559582803198977725401179211975646976439169992165610536091695269970831290208802245174707119161992759795143108463947211952699055473833705377880203394516014956166944729374878344269982359609525567699787751434272141396453405200440483199631456829014407751395420473175250834730393264657270954997855953769934159396253457124342798556195068954670424843141915101363511715813120387467409566268708184328460734193058139875358253421136104709581185006735890792747811113649472565632832002532211566665343479017310133744119686836665924736228143416437389458072925613294658528737982926964248510818540694403961989670949040781126261368204008202924803204826275277344546863881040676343254406860504133555428239716269862070309768847926734240494164448418547944703693126956806713124269083910904684565049684633623947182528332241773648807392783416474970398157758388928242893312670893582411523262917648440375952038569360199185738723452558044994199500704994281067638295024286779199759539899003974275684973249061954481329642293507291976318972967953459361380729619414934848489285837437411079888278669783264878300793995363861517836952027752809959602061337890896364410792359160166846334204238950702520604637055154942541544301354923566586797225346624764160183892422297235280850095492120561242577439752)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [93912587298209361940287691794744048136858479106706,2466273990020326920764349258387,1822460534305670535827316447892,140914070745162288867055418536844499612,1361257088825573407281082610975824429456030,411052931922660649335397024,664292329748109851069134687923989281118881,2416724952245188803124070226594,1822439979614915722181572041390,1045413897773644867344281700130785151031984,4040782583748739252703300098749,84044908667263852819730422567269238912854515522239,1388493635397683148625697843810362191780545,1312271049821390833731057080786521673439946,149555756559036164061946588572608895691,15578703131409548453466089887636268,2129479336930903436314551294847,20203181662396659634396659433085841,1822452069758609631604950997906,27156904261108635736980,18243686611516318437253807616320365604525775766,1355812571035928406527611609853674123172776,1017742977359174497359061725482584700300035361186454444,769333376291936175813336577146696697180750881217223597,1851221156783989188807646457891859437591473,156867484299498984165461861715700358066,276870284008211258962713526,10527204125030692338042366189827826607179439034,302264663042668083249224635,8564166801397063637015568182740064318328609724,85080734133488140559410610212701117382,257528946742000473761553351,3464748114429457855680727019678803719324355545944169553907208346835913,10385831803401509659648809564412876,3763492480381300654490329717709,1328619227943653189255740617620301629365198,2416677798529620899475105618896,2337507670653596743769121790929,31436566948994058132436,275663423323081002278984661,10385831759876343176705040727317464,1355812569737715529309254400771922470116338,748379827317544813368771576523119140099019395892780021,33102794100193749559848082237037558,3464762925577558910366019815273811229134669422770790648864500945427450,20689959498928633422456391489887227,4708200487250915346026288688089349791658480952006737599484,91352416853921690805227147281723126789499250547711]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1895123589509540144995158056164273171976580524478667824328601766679439229098522149485897918823112216488706225595162163989471933949246206190579129961969631049620959481138791962511834793500747569911173696299474246194885539771081978233930486378424597202510879268368922644839331736501107722278352209554290456322552262678779908270075859115041499384913652167600133603125499483922822224536160902548593783771834781833217073472011085619491254444448938665917696869954372770386655935055897072211890163691615327676628629196413384891193594077877955021474708054670319656059417545531244641324880515041075653511546830248920524862394320691764919845386527457034040697966074468002702245769670103864411333234586188390098648854883126546412381226796685094218102108955402094405238141547124551396633826590769254843401666771430291032379838568497466372823019623423721577062958138673215872049210264746182053430108724719434103291875291164730783311482125331609954054225740221042896865463259868284381367367405214617991779045444745824023860524149080505570842932003165571551396291932335919507210054842420133300260865771314963416977622658298785666329092992015687940402973455502254970297955573991065442078173575909799576932024409336968445122132249989790164445344375106000042335908040818147203232415455249134276912980953291362824414700901652494266753481548875767574636837343716226736548970966444458984145248186787158601495396862484477867407870585198078814140104457878348680082832618218215384106063256859843627800447319709983414775778503965808814917912149220316421177963571509985096548154808605572104617068285786227730222054434167716346377523528692897331844321975401191845199248240064387560192313958623337115770689092596678579710636287643832672402928955705118619220795671870713541085924220968390739550281204009555404192565750429445545884017506767965616747706535950185702798710840411428211082650770611197668362086675007669725034503805622145320580335370193167149370365400260412614685525144777291066744018532989395742135922435444836166086465570263296173581160147041782621224799420151547727674566126226238745759007901868642838006202242309485208121971549929860268157137274166665931124806566590249771844742657462326277385770408151929508263719636247193607419852778614076179796166571118824330856741030505577269801132637255458168587683330202212130112882829499616509056838480996708142178949743287753948764667061969943751915391639917196626294185214596736188648223503186924634036103342786494978166546924885970734394880319929519627977628903116340808227763269171766237816875962211169067034476560658123661672000473818661916959055418587694477160196487857598836867089873153003532823371326343347681075296200155099523652939761408572388648995977717506409926411530656415489604789865161127409127106174977314092756751781404276821551433829427572969544074164221969786861491290815856196610343880977418553409793280329183491763958079387753138239967558082550527229526290889651728386949854779858450032539732874769404774169167626345740587181027059939110494335214840881084322862116596696772909731772)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1822452069758609631605758139399,297428959638095574791592976,17282514680680630446739420717521958,6253156559432424948307146595056537824711682351456444128301,90989450142867072354082700096340389210655893232691,11107110601842811461836243899350617855316991030,6032608917191039675075230539645760905004874849990960225338,37635645818847963880507,85080734133499023252970383310095785021,46773628212513748399704158986458145880950144900180,20284291498607521620078488072297579,1388501610765657858120197288761602993036411,2228560480287986919146734951549,2416730996874286876269943594110,3763492480381408787072150281350,257527913670236370182446216,3931929687973529689284308769930,10225384981258663411031096485055040515461745436156066208922,7552712757988553242054139269704901299230664407067864013992,4708209471102550558317183157802375693465045580829874658488,17530454770452222522262677401504685756263603389,261208879300383400614846670472936856766,308311210656097713647492287,49820670490514476902762321203498994885804412669788167785585882,163510622254010374931683968393425198321,4169533181028651826599611374847,51629137972070318842196368308340060552870004993074448439352576,17282643431280419404746526927559938,29856974723800339790466972788235524,307104350277216626987244806,5122794708290010620505163457882468884077687992977980061092854396525832,21203890422931499627331124237013466800486859384738343733155862468224032089,139584468580188770025276184602791540187253245255007,769311086027804758282727273431760012631151036285689223,11196019563385062026443356060421063380442291593,91352416853920361252712808707423496199282949627381,51628770161163869014481984441599830792745114250692178608037366,213516513406617744017269033794887383756314687233016161053526821425342822915581,1245301705384117280466786992010625229500001268915183103]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 903689657611138190159612912044427675266859697510211497871969426409757642717995613219871790040087896921657139380741427253255257138429372488177294181219453159962575317707032268458271798498931218384978093300326129294448430377967993881107246515901696030929160746499114633547053573583935860898617160890531836292159187944069562743933558741365812134319628816115087437598742199534670232567281012177248736402515900968625167238393390620454451412180368392950096825287001898460601210733532587988651016154633379344305768478303135568727008917016988646697910748571849897910710774531050214899072687374980968645784881348470651394942831373179936589721818197673616380857361717299974977692628281356094695249069044348315740022718835444628595394336489324591850352006340196110660455514650391035182659364664605675733068679913004552468477178751228537625133056114879328653917646386195784869878522772794427958002970183281208624592252726288190264278010196566360157907381486375553790719728046059092266034099445637024718081476032391599001255566691438701880360434646883649991770470560400206611632682923683043134865462358101162302187361171949249369222597894722123671977074462439051329006668320936365432437958400410669581606299981272638784959338247784540953786950080438558471081420659853300513125086588476802812244767216228905235983648466314705547162552012645247455687160910353632664243350397370627470558644619863587961498005310700339794772071643260766358608367732850135327002019037761000075316918563246162718179003004386104303135227229201244500150064192753757299703734816469153782482020625748243286390814603638300593042068617371867299632308925490245162353202919735501872089761681746403219008644399740131360386503735632586047726284136121971512703094580827229158934564172894528875796653740272659623744125319452000362300350500171083133419448869137828922740280138574227262299268766145227873460175525347278047074479018227885419336254985751509242381690383213222567169864066158673502229373335030144647832840304950208420103815324844226008757871106345795366370893826032327452938592934150812795212491247672236460432683375758848838305162025322200032758383568582009083067720634651976915147013071035747767399221659639755983951027621565935184917055514040743143084860485125390795934479916826351771648261184588117071314399545660210273052720552417502324345119630991756825078219540069986031736196067839971845489611596813008770270955179517583811032250753235670627630023016077850999071227361767257375563598549244621318069655139662199304984265402713131280224509943519907389935924819744885446598064360353294826342138139383386303870596605568511973181704861933315044735862376585342555624136692961369207991452667355135375979860334078018277022947784395195161784983459501457643272379271853975386785293348516747413273146781005400439177110085466425635238046464864417062301176556353786624229788582091535079237146700768193504477647845231576090553463177774754754042494377883048649983271017526157662941054417503000)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [8564488063180522646210619222912511678871019044,315973638152046974027280577233327864091758038505182299644247318090,1355848464654430051053541713705866513882838,2773168244062731485534551809751,31436548934595548847833,85080734143368687593267697176254226140,279288873571240062810693341,3783299521305122723869572931295,8564145012689565923378682229689880355033718496,257528799204083280590970594,11151418072988325348231544622017760805120909028,302259054529800367040470757,2436495720818981314615835303654,162183666145628870042725544627421126376,769327164419181450036188929821225178974524666924670711,2109697680940103650995024862969,31436512846421143691002,769333375801210891088248167724602615308108762257989372,769333376514943627798642808562053879907234496277028605,769333375979725743033907853165196641363673820133498622,769333376247334685416275330863625260635454158205263615,6302295204020796213903881990714616720375087403952195411713,31731696813386354171650,37340155633507915407107,769333375801281669820567722925002997226454570045972228,37339507038185021808389,34831578539479455080200,264782354121709476276444937,301049538270257989645082378,19148862829528684590510480895778571,259946060457416992473521932,295004613916182279050862349,285340291827831633759870734,1257898213499882300444222693135,6302343096698700728927060066364742416611500019033662463760,154207811155368126830118547035684609809,162184477422205975481192584299027635986,3367308141019678125708656025363,1267801733813660833923711409940,169496042942969776017127668005491187477,3525799527848742913905338261270,169494825532917219008813145600510926615,10385831804610435641393031767039769,10385831759876785952599403114962714,10385831787685473950608843332296475,10385831803404314033122381105372956,1285059097293785685796187279031717112848157,1355837828396178422857967470362763764703006,85080734143377149040987331453011140383,124236203214690940100156617822187967494631274520352,70157788263299990480607509934066420204546237341473,736403917659449070209781340338796135266901747587620642,620393787762087935201043542103521454606099839816690817199146999587,2466261898843615327814699458341,27585344862694772468870785960681255,70157788263299324487405764427816379472603009720105,295005499630151183516180266,308311063262366074879844144,3464761277058913741612012317312935279052413441026025588935635843850040,2545513032424336043826134097721,3783299521305032704646066970454,232140322929415510848020311,297428074212398826846363482,760352081392434189457475747509924844389518520165965684,1904778086202250091142949814010099259013045114644053781652844313461676909693673393,42188434711539887360230788111185588524628239272308647182228201022518206401,3464771150086257668848265247128033946468861329055978827188630423773151,28383405299359856481713633559671512553054296267221638833240198340815003633,625341753246244557273477414324663949686396387465202357698414157816,745379363831629158275520556125981948525897798465363966,20203181662396364414411870307819519]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 3886844121737391482155424507225593989312528063778321734043911065606616562626406196748589014785478502442652350570709064386454539463474213300881866910738638519059396095699139717474143043208849034573615400474226539332036062564989936151822527017145426922878148921932475978684190907207313620213203870502602425736742045771555021905472598125831509825343308529683351936616187894400514193022040251368235539453783714848432373690538772832520730029913020165496850072021836615249436676080263500723801394353571344660722996578645070360926410420529687520297470580156853153464739062435555219818013041013165505602417297687493954347917965881208188539971514155272191504139960176154862110890345842987387799050552125011931807512374072287363154636502703425832861031935385929071401123116344924974696412677906783828571237403118997751287869078918464742938086027304317372708556940625669677009176432333634320733645347394852743884352519571891225757792714482470391539441245931975274797355646577953030579379123339168829083330392965838760493882138532466453241071928733969523898948932246135818146883158359542677532871212607929166816377202924184499811049402910875210248347818260530293475095807178702552254346787996784000648755231385187206233273166946272699046227576894846980117586739277085716903945448892843967712851280063390964912345765986055610647310707596631021764080530726932863991773305418165761728999635994199068443831886258409160566897778997040639897143503366873725553343616699099317328930713646460731784085835374458641777383154346889532766660187785760954342565702366875025396789418152696859354915234588933814082903933805205528556651570242939232329771364307164352440531867739490615114104648010584712751661840131036373015688242715500669711063625957088367504917400972258567725835395995815090905479931295519803741222958435621695061323680323454348149990331954717028983454325597806856844242731456133439167336202771181634794934649897142928648178236084181467949653523160365215957646048101322860467608272265308882780037565948646234327467493786952156067344781013205311769847687541423733286061123053965412885260829234267703936033134414441088455904362682507083450520269000364523096649315182776406531759066636162462928710558403959755582228872378218051639609225887380074091486379785025341933015052861363607978444349128669599791467808903546634886190596391004336797699111702925003721283724084602734757637948193090536044083993274697514626665514777484907670879233010455606702846898182845896545492219410590950626214445886264799761415341460549153126976249343489648180853311740775637188597515257763650219189242851154618903418555109274915665978517953242781350956114381530274236418167622738672331478548531276157986667459586675780205386132679214573515802134180086968612384668002574412765463335937086678678963258972730745875065846975610621315464259262748038475195635455977322762780428465331564856727962911400658692741213401328808827924955680462840721400048778932953008261652696083294883226718558765140247977093146421808510471953955878500085835542145577628635067425665575305883690528894354981615556189465226592200265405086123391401869776)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [301058835699517911549026370,2476177510334555939558418128963,2377097571032865172355310166274,29856974723800044570508589658513751,93911516579318920854839054039400026752949630706126,3723878398533872721526152503760,295005647204103772118819281,295005056854223827994550739,3367348036162021218834153349588,3367308141019678094922330579413,257528946796050267701944791,2416730996874286876269943759320,1017785366616355736772189087924638386875330014583857625,2416739461273719729719708131802,3783299521305122776650426032604,2268149173217211279009762255325,299841939787457569163846110,2139403409131369572242070610399,3723878398533872699523302990304,11374741344233143026665970424520516869722546659,297423793973223811311673829,276877220794718876200477158,297423793991242609478181351,18499736590530773621099648954540521,3723878398533656460770491015658,140913745711578420823971671433716474347,32026880723170248696300,31140950614475461435885,34535710009978527064558,20284846164661863190820631143326191,2466271569954772120498770584048,3109856503562993133414639051250,30830530399284500837738257286865396,84372976992929266717160771943705797258397661361919700787995135]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 8939253975289900149314817264266833800922269195616470387162683447563836546330460418443954774492607097785878507161717281400927287050037031691183156609536812169959945092076473615003277067296418397971943600066426597082389882642005571622427829133372381505384275681020162973892025812390574366686507470346769935401477588925144243134078325706358190292251840733702938154081317335466131807327189857937352336897832529323992555570289058167964364737622895099941255508987311780826701884419526300798842125978560325988307424084368236188472949858482447903787275015006482874376460598118817407494870971677961037157881321750179632883009556203502670806515737115439712850047969601660203704124866284196263550043763907698741439358695108937212441777503794674725055117182673538787839851767483197161626171964392891745085475475379146877639887174374646309527419861596699169383443028777639625231173310784714143320749062601435795678518596183065207614297535907161324745795424684026489378338993393302766578198547357614948584539768957364390760466190142135733981870466855524922341131209696985261748708895347442004634606725379763954061016771155723673547705850280138225109145708475696370863566045451204029144231137366028417076074394393420291735787761850532981220901734023376541404468001501393286733494796065789393430376146563325477014900859378677146126707041116044110678538140666388518950568037549752402122332247535256742009531606718019657020220864408149781243140032206165339706630355862438858578997358561656371774175269420723723558454625892964249048838855308350695169576311209487664709296758978678189229080200749463767641184295796058796057528998323216419412261872246617197597434448069582222926776878305661253848181422957692306557384534883262183874721051891020733047018317226449788472468201714651653982599761800523362463394564806065326277421899739887375334367097500196925035693129226369716338618254499850280307549548344935079581025242352520495672965570816856604915373696114378189321995895723676722715905758667537295183046879686752460770029755598629119677283743066675109632840976001587143663396816585279090721044050967920638586515146516656429277956922350229652777197300634673179304328194326503351366767856366283401612526475493053178703223662132370217474984990552699722164807323808164638860770847698843428925293101613611880409249556028378576941396875016277484260813529126485031515478191533396828112644639326264159016578299649700165030059160349011924022618373169007970975386438271214781958524176438364351399862426733030592635012845461472854645534929818591222866999301801133858056188081710249642398135460847751778418125800461605697482190908850847077006025349226899428434942183521069295148251351966640008005689591132983252792625392548480997396316050229192227281941188508750674275332537655151357144206970823805331796855482345474200780908514832910167088325855493386411752895293368678381179525277731997946712668010699772385479405683781027953261030822013871971675971270336471726813547843638043120156614957294804442471766353160555930137035114711375700809781779132538707166)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [664311603554048732349734839238906694377989,1257893368645937763517066945030,257527913670269359289573919,1267801728500530170732697526818,226096285172231957805474339,33832327020622881016240913838121510,2337507670653596796545680417321,93912765622525115116443824894457153566138180739626,3109858921119466405711731139115,37634745028553745441324,127620817192044119705560427697861435949,11463808176186391666286799504969048827276206638,2525629821499131894841713500719,19797533476369436059726740266033712,93912765660636740211588932802355109598496220422705,20689959498930699890232769186767410,286549217377184074394116659,276872350151616285113721396,232141652212138812049334837,232140471296223737095266870,232140471224095774313161271,19067366733056565541563028217406008,19148496369051549282183754154385977,162184964348604982543017844058986259002,286543756852674894866293307,232139881000369397924504124,232140471224161745010827837,232138700336730668893872702,276872349935443502999937599,232139881108508565539529280,284125905177403645358383681,286550103253245176680161858,305886569966517757754614339,93912765600733751353545914074072140619902211760708,305886569966530951894147653,232141652031972836721959494,286543756852661700726760007,232141651923820474967401032,232141651923873251525534281,232141356848038860350169674,232141356775963674126197323,232139585888532598009242188,276872349863381510915498574,284125904889155677020627535,2466208699613433628452416004689,475136182460442759760323158,489643292295818309856797271,479971885738901276459147865,2268138292737368874524654051933,127620167996461131911213189365128110686,2505822780280269986890482328159,18580588900150483408262286074585696,2505822780870601839240346477153,20284311306857666481753824161047138,127614487970904789302870812965138997859,19148862829528684230178511718326886,127614001193071883220737512222996177511,2227012525819863090485083937539107129467496,18580588888059896830336919777190505,479971885738956260898906730,19797533475160657814053705651462764,17282514684307703107542651931861614,15577900838654786720336648629002869,473927257325489637652701814,479971886423562783526232695,470300479866645750128583288,489643292980479816923882105,478762960676014545556218492,127616029998616332367294552665055306365,15577940457572337426774320805454464,15577940472081513693895267054527107,15577900837447484358381668963328645,127614163808926223946007111551636611719,1851263690213724078240344193877598519566985,9244587835104583728328996034019015050939442744123271553675,127615705321573701272928588130626445969,4040868419843187223391062991506,15879176011871552341766974770895520158800487059,4708209471833479859177442830055421983101210354337576526485,301049538270257990450389657,4576211425201857180,33797732176031713469090,302267762221753456221332131,276876482852898336198140580,3763492480381408760679576806056,2505867515848834523959157990057,10142403264407387126731452153733802,34156647478486546852598143961932459,8564183137609780791461230123354799455544844984,301058836456188620181381817,93911516579318920530191698999363726203765159535292,281713514368987754022609597,1065633463011266194614028154058272086824464637372146381,3783299521305122719464814518995,2109681968446872131483138532056,280504588423245939216589530,33945864616762796942045,36750364191117461693154,232140471296223759107629795,36454369591613561250533,2109681968446854117084629050086,34536232493511633543935,2416730997464690779610332046081,232140471224124361615483651,305893211515041631793324807,93912765600742391335518516027246015365794034000652,1101551327785593688363608201790915076227874109570949906,20203558051784798244775939197117205,9318494850471194658385096193285543123522896423430248112920,3437804625620267192701574187973661216312913839551768185084575007908634,763345969637606760871998533799676388697112413095338782,1938474340558784110688535874320283033805602,574732601542172836363573206123508304773011748571194148,1901697160481371889523371287337,1355848463680844658961300106156012340257581,17708838953968984527710757901307392011696644910,406213244093423620266140465,20203528323086868904244343497302837,301056917940763960295826231,1238070616261937829774353146680,1045430516531611470137142120123205565817658,301056917670499597967958845,304685908342177009932182334,32470161148235592409920,297423793991242603572077377,301056475146855194298426178,142243623378374543142021697936866419524,19148892559436278196900187464540999,164178238395183655484486822256654558024,278086146560290307428066121,85080734143406167983456963770077586250,257529536695482281176867660,10884048715313270903460415713681415851571422030,11106996253010550881711366752464679293551649624,28337495925805704815450,30586745259802043801457001245647708,152212184260128029954776365501509542752,153831611512212483059931071643704397849992991777646,1125538957013644744832531775038627776122556255750988656,281713514260855172467008370,127614001193071883220737512222996341619,2317695794469416295812518912884,1246945478032118443336181805386779072668540,696981371668339543485387276937086462894974,141578360254232202386764744876591817599,249917580774117165003100735619352634240,168165922333020803450406572100442661764,275667556979220712499291013,19797533475160510240076926719239048,301058836402145420894839689,23042055352555132662802367977923466,83083646369913287366921568327295607694,10214901110852686051245097431472752240321635221,2139948092096218569611110345890239391638424,127616030018433044992785455034931356569,162184477570773288781391506868415767451,1230588659846763778770063463897518984012700,2270613857345540795815612733941257085952936,10385831768342660890769587916546988,2297877872327701888645745255341,2297896008576269410524477957039,20041140299284644023675157152277426,17850659869133548515177047356351412,10973213573183211160505448235529470361869493183,2268172147087842946219788739522,304677643984516255467873220,257529537037775644066325445,301055736844671911948755914,304677644092602646524765132,1236237474771980884148270402580591660220813736856462297,2638439478039238067010497639731152498156734940255710302288706953276837195183727612,23192937115704856517569948123043779633292777020024953369960130331069876386963668116479]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 26228258787827075188062367842681735331415526820609479367687790653034190605724390416013855666365273670141791126637258888471638724491264350554468463799535664753496568241311951692048713979539630878582294398227607790721737563625122388900988451106404521396164751081217454323974300692253845709911737948503675140314776353293382329140069408840934581705634227526936130271822097950997514907398922309766550352887464920663546665956726241456575499808599399717157970314807796940654049329075653089162027961127107152634847097051184923620096469549736426983748212958222568972050835431791780567759917641935677235937899723488600807642340230962066530720187716046143368990780484324915302770124925642501385944175540886614456914769432284072882052816975411947429573006974785014943051334793944154889097504525609631389518484695828769915871107942957829435285001210507448669909685473526013116969834046962703245012241745408873670781669988847136214231414457772940717528742414389658965435760953129192586759534881391858383476870692082647303868301996834520058771636352848377725486550469694070898984396229190294927446020378178459305861467616925339092426639519226742267298237474749511332442188494932889806015158219686795125430517162233506219331553435494054369576543208121063284647131180950360970945785743146977352984967302184913409528681160849334116913485077755140962851843314454646808144482920117522638146376333722246354482097021571106685403678132290684065182157226834071031777879002047039117424280401034818088930843093912413452182466058790147650317392605838194236839772347623410856894299144762539676326427883405560156168821901451185724955907681662141974038418598501304109187658741535477938560584539991594081637354911270221881199837441780459314301301178498211180773245125433322516235835753410773704859101259327766320527612518871054978366546307117566366208535624321407194228436919348428634699646740516596455067199932224229619737858629124001781538043043549370114053783070126487602966143154515782414703530625969503339208684855161943869268254749391873517597940958274937437653498711165905613616638471087532267670610554706046813434214418316787727145077296489677476266286309472391797511199198097981374252844522812397908141790180299250901868704604905362496063844862558503853479611855702651653921701233952571109305534909127022137434733214017832120989386894389757134348980270950561361663086623811020390927649236574879630851211529717734901494373611639796642452547543557594715133975502691485171181665626305865667906995715411370532317709498275635328510181886064990933326014017054496226960481726611722897244253484119229897914184840690852140690617738077738429351694347444929798909247780020439882053015161632135909594343988886250272350394958557931226408732473797007452236658931991162264445018962251470992350683204137456583503868937669709145366812910103235641007323174687009784086893538390941121486223009780875405020746185498210405141379799222520967872317813108034735766050879154621999814239034079764243407278623449986327399184564947030221454285513269006362418908321088779812390838354861230085769347020790112807507654310740525057296969052050774351759170225953828696151726398899301575295496139867825654253086962290401829519363070137448988875896005386643372272619446065489786699656777939747662712637951111307665099853292104194636633596618971588122638065615869223949452612317541125828091837858609938970457831768563755229682326989515260041016346161865348255100592269703633368438401694522250990514957664732859725386144020511148111972270626497826572624535549240198657695794359658753502668168993737912752007923457744885561344595195935572641887522015035048831049474012470043977177596190174792099922886777190108373477526814708803882173473017092181888940268231164714264)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [93912587194763522396401627063063383340618909394001,1267801728500530117955602392146,628656664754946093489219223586450998534108181473647518851435078740,20284846146524433545214508183233621,10884048715315299421755620849402289780759602263,152370109874884239084774085699173937800769054876762,153836785633552338595481368313203176173589721556060,165507466361258010414559547928082392163,2317695794469326177630551024740,10214977356039682403258874383018677429946295410,150218342266450655259886865157568472179,2317687330807781092731851383924,127621141819554637985848484439170360438,165504464188266627740965285293586785407,17708838953968984527710759524620870498137187456,1045469735005192322280484626613069413753985,236630168525242201011784164345737684102,299847992139194518105269384,1388518229523465986450747414674462589592713,288961608167623002966467722,169495961347861070788236532334697915532,763345968968404734495819355586603571118095470071653518,3060299011276903786747347772559,11151712112845908795969853706225105007651333265,305894244352561382026781842,19148862829529275228655988227712147,154206026283515965592424922625614029980,295011108070923909943043229,166173459632335415518696378212869481631,2367219441554904835348055991456,168166571459259801213874041765312341153,10973213573183211160505449563749071470517560488,4799387233753317582904988334612264564833928386161147047506119425074349,70160286262581485178596160990421112574509640459446,165507709819497896434567885480722310339,36750094003724708783300,939920938442209291912350044526231836372641509143618759,19959792755616648672322384505611464,151547570222619072023298559683883050185,10385851615278137120480061341607115,499305107032317927720133839,422939871072418847660385402312517714865014652693360089956776584418,2505894113692605580498150892777,232140471170096582067496170,10884010601031585976279825414829134669454255340,163511271310933197108482555917449045229,81092725043218839398160949336588723439,232516966667292003647527696439261363541074711450849573840511273420623960777972,769334106552062223647256297248373026969137187923076488,1154365404869250423395879088706357092590985,6302385000874538337610050200957958489449528022240592831971,736403550187758795133728071025411068901519824976356837,3464772795591305415569437089028790927293408386130981108394286501504511]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 72282425114887771227543768131130272132290015731640008180798898049291352266919641771355996955576534651868678136994066142026294127325380718190735114799545030704611089207775086790713507056309114176068224104403137507900972126007506221907105153160964403910810530229156380008108778839861923637836891327556583500520179816216903104250722737140255746945945261904456494349329798809810672473782015107155744783107385813146789156784563001747551709959303430466797502983982808019202216324056373076313145098262283878251914495058167200319132883240779260944319518776627344611760997106511943289603613674514790810355925157840830867996890897078129748155216064539023528808783440814903214964473458077172632570037395492772041447367870294825971990193829772468132321331052831602646286386006934648126552877941367387275401221189867643448445674927006045025268357006557241274049761927790201046683900412893549188491497657216044697046019181014397916606216630129506825233154662543681838772737496938932596033371797525208203914373443848382627109642789509543049111596553057728574001572656619770816163807332206496323798693008324549611169233710038480640218000387392728462517141682945442049332476232446317632963650152033908538914215204885358958512152250794725510271212033957059144873665358692049689235253684678178924185422100503795860576647937516651151047948551305979912847020256663636081985941318828629705166441078875249676682701169492113669443126494542987709791815416097773876694622831244194632192942108485663541482116299305545739707269182349651808769634196251915485503241878474169278106571536865518613490080473396910751245727287143095165436257563567419119916662575873962502891780850146690639158969328539929324571955827842975457469985738737260664407180909022391685218288899766750450320290970732971112918434797106655223607838468673503711661007382589018965759167255706262228650607064756276622141375943883272064574912480659024626176422891082332960777125596865515189748597966985407988306784194052085415790772072352489385615560042917143591962193136394408740613591253437754072007646461696542403360781199562379323940201519342708918523573544843060271788591704175911238808090717215305190525950900023504643047863314779515649006502006380063958030210788310099538408680027069583378903823123840398543663419121278336276341463155146347965448104335994410347500583428539506482757112513601849619302128698215744387302039732002321097196124907734285704667063257546000444055429450223491156281133937502850642270578019383861138060561118990317746398665547133706408067641972431377020338253971053109059267934337768136550396007182491276640133948659178025853789747648028618422179573298455031629080421484364674982825792812431922287328124540196644702974164042610214236204849976847280542431864188044971056189070635030567299302357625352825710258303540439850270395467240884927141664189434068057082229637564375837729113088798324339781862381143851586176039024408239109050515782424839934242386579449450437834476833502041768992187278921623579223212422270363510004636)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [18337199983697589753401932745418325,6302379014564010350530154286421798406760748521256079238812,93911516579321580122127004386007973903382426330782,93911516579318920530191714715989010458364146001567,163510622254010375817307827898324231843,21203890422931499725410845795589139577529958489226507821741099445822039739,769331914299502775470348444490253816256840541687162566,2545505776507424259959041304265,20203548139802003224431331486213834,1377626535569432921160978983993820818974416,310731275904626796955444945,15578703138663398518964477161907922,2292269639852828987608914107501561836250842,18499459255689032938206455062210302,295011698492808666714121983,93911516579318920530191707462434092757394958231297,1361283676712061783007394327969698007754503,1938375978011664104218568106518141158893324,1901701996184650253465426470669,93911516579318920935968688825310788221185318364944,769323143817796939842593684949825627814799144974722833,11463808176186391666283166380947494072478508818,11151712102876374249615460263122444918536021786,2228535091959916952034807555869,2446427047164985207846250489642,36750039964923468752683,20203181662396659562303855521048364,20203548128918571632734888906860333,2179035628555854973919549990702,10385831804610435425213651778185007,28885518618802798897955009057826608,1328614575321238522494210215934316895020851,1361292981308161048572098779606948107003700,297423351251352848142378805,85080734143377150074437397927974020918,85080733846228018282989938826931906359,18599866928086454966403086633127879384866137912,236630168445999530354504638092465022777,37045295905904797951802,36454225456618975274811,37045007675528646240060,232141947287973219868354365,310730685608816438249793342,34093708813911246153537,34092880057020468799298,127616273427155327669698433426777745220,51628500409011910076108186181287241101392288507697857165174608,769323143817780596983330536856902288048039876801505105,769323143817780596983330398148380375278322074824648530,769323143817780596983330536856902288048057468987549523,93911516579318920530191698992722141688507831002964,769323143817780596983330536856906863345010698431145813,7700026920454043404989318794940010240788521345327320442710,93911516579318920530191698992721871448340932634455,93911516579318920530191698992721871448340932896600,769323143817780596983330398185857223332379161858385754,769323143817780596983330398185857222990081400922416988,769323143817780596983330398185861208261488631840941917,93911516579318920530191698996706728480421641561950,93911516579318920530191698992721871439544302806879,769323143817780596983330398176185816433155570358003552,76737593908560940915779177353129714360919829399984178727921505,769323143817796939842593684915970834042446342773450595,422939871072418847660385402311187513036244805002936876472271284068,628634369298931227982063020876838620133815946724318451301882963813,705973083493027911963346572447061232491402610694258311467331331942,516740059401089217115525116460943807411902843662511136324213909351,63078620532359523573672499567499526785223156255346644914972522,628634369298931227982063020876838620133809898258297643809771530091,51628402230519878864793139265626365490927683750690643145172845,51628402230519878864793139930564881962432227119133881413707630,3464723423825255200033877081879776256638753114511428466706311803447151,3464723423825255200033876948102527651238757466328563178522844725028720,10127499857185611356628940485946099991625569233337911781233,422939871072418847660385385974975444839628727015148092428670248823,286549217611371255017383806,1285058432355328686190332349889365841160063,127612054081768068171110572416739452800,6302295201828543752463010391711177745519942020215493011375,6302295194155258650487443839200104994550187341569906878404,232513653047103410984366261464072493709608800634773687073006317876380414420973,6302295194155258650487443757931743543689722814742942984174,34130867906267726531012653000625858490609392864484236889136657775648694468231876796945685624791433324960234333244965950105599]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 10972776538065122048244372101474800649454757423918835253604516346528253045916179978898164051462508641401972822443839377206910342060236684958297689490135262490014231978687033631310569481959324694482539054206804053881241450711256649081363808599436451080430827705715450448790176504684289964631630153800774683933378482096953688419842839858515442823345080068392596178907088351416659744261659312407826020896167209070845680991406299036806814042480961685900184364484275207474157429857670077164230995564289784721096036989345421439402700978715316976487591472664099143517825988242637883552235425247804318664820807762188737162302591012191531298100623690652779269015132792886471022339027676214577264044425475381590965915421449019693904492764469123800751122148668675227901439165134113160822626391288366606680488167768911447167720676206572379991101530040711736327753263095774721705710750646787545600719702514399148276407969580324851518920107349582026730862131021842214678158093599893915989482053061918752828339193793915754161934531786122786948842610624277437720275094997750821375498110291737844002631786886435408324493344124730692589865313737606883051363169161892999349610796607946730872755014624596591632023061869612292654820688920108517500645267074319392186167093165865425677610192984889970353634253299445476137964765023003001311443125639620306257883431279227484929870829130573784969026255077200033484565689794393692787313282081410749118141553191272415383324843061709794132562449409280876233286299619816945589419425663568237577543518730709917932201051305528658626695085232092028466952401110655745974022510061216447883918959494718857271474241676984179613201511812338697342993061198634174305981633266363144721688626850094642248808101939584859596653624342968566646762463924403185016752241219095819328426329145593823360208127557398566286748406494396561439434182813578658220559278240485638052806185812671499296935944072931125797200493743975430230745964969478279809228800483901024272436188069378100223799929347005985356179835344644478364697995195044302970916702521458427637831572288218364727441588804421290188482246165458109801958406501880452728924592870789602223074722777579903919416158068146477082907579595041368849225065285493504320373683404948709261408828938013789880749093491351007471082668019853355462904041382396654812141486388824505811734509515782785206990888645176126110989389053745923591837015106173615064299870811094750223303602043067035314037714513630592130143109004532978094945728883697060300372569703275436663247942571789826136971938000080530547085073579189116957433662374301973080608028270569625491825113938075876338767285243666240681367136956630876121939645198245066512941061579831964474325035685942060500636745021654696541144836036551303984259087370307456019175361165946530557170155248974451291130381054841292024185714842947771856804203933875507724670168952498966420723085873806744811701314297861226391592752355371670289380776926409344297567239248296835121644344462142273142885776231841549732754199192666863643715271766551225268034026633794806749588019907789781208510218641001453670362186461899056354205506224653602577614980113274909989908531003833033771232543456524268152267013812034609122904114396677028)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3828735366606463269690376527677411034984618362364760356716035835570244,422939871072418847660385402312517714944276668229662672546459199622,1267801728500692302524211701900,1045470395156564867883372594896748256602291,51629064367370948589392693849239160651184096789396459921123519,769323143817780596983330536871416629025117714667972800,84415795537821118631878829999964825805,19797899936848342291484760625653971,3723877189608053106897246234929,63078620532359523573737842424932175673861291284738833495533932,3083081097507353490368138271132770931045365212672482720607933616618127612405787046,1901697160481371889523371289000,6302352076164760468215188474221171142366117034863602084322,422945295763480232682660485014912186387934804321690516460961442303]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1149584661920103279318394322721799278371773227849625911810865073272810829828531130685757837184862493724660198694767879506754157271250116621538944245452384799416825627323987059363579386372095137698849575102630729635110564374782556590580347293175628487630093760018967070682335657122385324012241146712640148122948369649121193825656196624143899182477767763977191205338770228595709242017929574548984082626019790523792050462061086081820284265865282820478820434920189269042598366194054950685191659313872655922749155678086657075557380290104559077797715741542577958931843853981693803578626454103503881036058298529702102381523720180560673685079533370540638655931048503211794095017157075350770431721722005493194526941181351034827329822926840872514171635821955023381130433106172201749187242015226063440300654457053860204256235136772978541987574027697694318823431732069177693732481858132137855973090546992486686289145669630719832401899860095473206524898624823126702215350692032025558966110180456217491678455170748634650405090618816821314824119843909763044744790768216851506281488339895221488773629839373434781849372437765133497573215975961085025608765723229293500753658961901925267080013639384175089367870148898611368883454260211574937101851610185830644064161732468137793295712912414476703703143460230390271449254582609563528122696291266631561367287561267778051292414077007964306045564142828185964857535542889037575791270649330311090942327612335235147221562866395961280839449856282369166844873712574759970626456159713078898941510829484779762494373257952721931434592935266430911573779076958436984881548617317552139909474769682225302839426313574557531337204358835866316292219306779311092929253154258284723488821417689179318315624302868256675721634550344512150655835716407601259518318974998528831578281523552792926072939118843557684400989095125821885375372839628820024046844139490008629578381686205713198773749401217389050386616491628201641705037253944288113637913376922498607364807238533755163795034781962828719994062672225344125423322595699707610278289774373949895909627585624949603016767676608869016874959154268595801222582650762217562551760583450068759319685811120759121914523743818585572893881269626009737281886772542288849089397321892412346997132169841108198310408879677433640525110056008359597308566724401128365820012600381436341256980401928612185469994020307853375799908059611021423376107333887948918955514736373870688871717821126163553529771277037390076326844580879011003934235153057767658258644936749464882425587713268643747990818560835742844167828010455614899726462521240250883378166704674628331306658798403796636003047876141128182552235565353680287374055684247126811620403034128781603521787657609952117826544746794179533686872250384877412374734728285309955148439925326207944712215235634758785010162200728042722425379191779460290768949396128333563288181619602180277180249630504748041548878213)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [11463808176186391785141132534561701509339196089,11463808176186635193863416983172873274740616091,68302419764418047686179894188078219913636633962568038572764067,769323143817780596983330398148380375260307676315167652,769333011496346234865483440997800207462125712870124501,769333010425866892576967397358581521079011413022649331,232513653384117557481037910138138380127978716551553846017009482517289638996991]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 39490838089015553174085899389371110810706821363064283712352882579950914966410330312455012394498915353127972851507622608636703502625391723547143018326767482011977021255879191413975018813818957636828241961645854407950927621188709314995705645459408788327713105167889292811321993235512731256446056808960812493475110496087030993477714573196036587431622943229420732294069086905675878100021486123632932282388970298799215098332769952624356295244344064038586293999459980291160714001294982142122134899203313618118270901176536698793446660168901938914275188714053342883361457180765978819938546368419864066530113019948465761820879727968251491103581271156658759202452555578753704943403493263137497897025714497414374212882293004670446097697984704253532916777554139030897308241514972863519748924296433851843034369327575945992890485675328463784996804837738599111296044414981024219086248907015853228811660003596650813810836387837045226013075269391688509647069255070391256327534456814349023189471108950987063632363777477607653842414195053915911402534072452440025109877250539852930604613507683470335573385237661272121885802645722903531578322415664001267041059932332329290238039331279651190353281360430406651618567606646949244864555461668278648916560340642765856512341878416634262877374020869798040055340385040830278014502951089989328586235841997648163631956210350503816911701640771571728369826739280169586753545860770060105070429934683338962721435856238814377237696819845427606005701383761047603032236302893197829408103279749562617324041786483257774557340575826201212679298125906578281653813732074298623829046214872955481990186050768553842032872835990035339967863079309456190334045793448578159417036298588072766837438838804068178340158748290721989237212594392032419165518398692425030295289849563165097292581616381585820979613556499829723753803691319151874171100869433098057007940672378686084829821982381339017998359924531212964541972092048784140567981215488088626771704111134323463160498878705098389602459558587473355043653640249748677356877498323356042221038770008351243913042019169437439146001295584564229214629073213685485804102775117253408941425925167791570177133092780794827015546510714116367895069122595597227498064226819988687470757942815424763374305142028880804623993993850164482672971409290256686180870328947494046739853540504227282797263381704470748061539104844317249880646422566552562348345913177069397253571270829085626552281254931456410114877493773957073676617306778045020988227402387902228661100267191253966051199507419789021632477169421437136633229268373265452862765713314847812309365713747432546987418132561214682016571896343767943746766506760872951760083680214393575910809003959950460872534931704403582955032544153602978226324094202069133610600214338980104115924629458376)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [5068892913295392700245059221761999095944494088580832640467916827831415,11463955200101893747561232704006275027264515571,11463829976190866842206678182150740136562699764,12750672056194190125059305240511371032047855912169544237430718987299682403457061872315812878921215]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 156736473645736615401985873937927000738098187570412900746650573537190105869364467181419405553750141078556935108048454566695419640043362770924390618085280887928106822270864986355243356293328635132532909102117855385290827651202146577996760608097625340160125700266097674289111094025412724521473874713881012118781836684722533911031848239665266017504591591410751168904898950549710022683096170116491968170827038904302825039619189198431063432868546010443319962577985294284550648709761141924958342738957948095590917165990207697651215137460159672571113514802458776893362130271301509951780953806321882885074887935951389493921031254510975377390399284114284377415106441730215943836452253254427901405883725589815830178219936616018570101718233573287414003531495389206260755994597063590955751539945237602688236197001538741412961030055932835893347207481967053166983495672245936026170845701880938369368447310297852007016955951352811143638390257554018159504616641172788681076155094248343791189880887566872923225448543190737084285875103260900568218252349968308776179432851027335784891272514912789494806032353181033427975376400561993385606638888389786688798324851376992489481972255671412784239367266133468343477264084301126452319350178031643958771140950583789141978423700244705587857382407795361946173619717757967920044510108830568756994015459624808183512414944092695871240756036219881218695498018352366767369178383099864820439433849390731893163506996044120992099886290765465529012505593135535941928153106221053808446062938882827243018971797230532231347945386166095357671322576208524066712350928479430893088709686944677092766983943937638115789770125803768633835701692858863471608232772363339672737839461256078914350953193108886324430800001067607259981347206128742072051654984435919051875853002721826536052251115255922417209486536706292524618112346070357307900832786779112508214191630957183362082740501768999254254049364958269311604003771005759083706562616159418992736997672432317122326873196927461442959870980603806356139111123362740534045949763249046214698633814917399075163115518319659065941292791640332495220818967327718797428625170579975047204476180254923439223586557014482602116401097022026345864937167599708311638729448972329184464033205874919136399898582096438704035746739408694697198083237724220890170122941155223010069423430794913600220823931837592538211959011569228947152944443052855625581042269548251393739901927390548936250228151385132354462675103361415648548445688515538134018823225116358736147811509594350635994827006696117028566419642475266208125864890560165936273131112140400429153412579433852332647628656120057492550001964313076447735230258371649815574179518818697849112448611690545909382995215836084095776681734850309154625500953219966163791821)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1399390646507127888950581833611754647498334]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 95 s15 11776 (Replay.Compact.unpack 95 11776 18402226365498370332539308103768716097015880713506202582973316533033619924617052526158993009504440343619563436299832265666106893807591497208243784218358388260747786247346303189789753331442616123927082274271151025478550205749901338269386516430404449603880332301179296350440608188409538716704087221554384363926349704565725233443239365608719437802489694725829579417838392842043088045838429518653382894183560781532096952132484294562306359298740683160409977349527280437031817603668196178810722723523365252)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284187732612054803635921037372815248367536022995910700031803392 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))) 11870
  rw [show get s16 11870 = 231584178528552284187732612054803635921037372815248367536022995910700031803392 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have bit8 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 32 = false := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178528552284187732612054803635921037372815248367536022995910700031803392 : Nat).testBit i → i=29 ∨ i=44 ∨ i=64 ∨ i=113 ∨ i=156 ∨ i=169 ∨ i=183 ∨ i=192 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284187732612054803635921037372815248367536022995910700031803392 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284187732612054803635921037372815248367536022995910700031803392 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284187732612054803635921037372815248367536022995910700031803392 : Nat).testBit i.val → i.val=29 ∨ i.val=44 ∨ i.val=64 ∨ i.val=113 ∨ i.val=156 ∨ i.val=169 ∨ i.val=183 ∨ i.val=192 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
