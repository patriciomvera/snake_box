import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 2348851203))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 2348965891) (leaf 638797008801739530532833755139)))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 108312969388163) (leaf 1105927)) (.fork (leaf 39033266823171) (leaf 39033669476355))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 22541666230281)))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 79791760533807327459983364)) (.fork (leaf 79791760605864921497911300) (leaf 84122371432581))) (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (leaf 110511187370117))))) (.fork (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (.fork (leaf 110512261243017) (leaf 6198790635083801870468)) (.fork (leaf 7379382255801213173892) (leaf 7379454313395251101828)))) (.fork (.fork (.fork (leaf 1138699) (leaf 41232558546947)) (.fork (leaf 41233498071043) (leaf 41234571812867))) (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 1155085)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 24740957921293) (leaf 24740957888517)) (.fork (leaf 42334217805837) (leaf 112709673787525))) (.fork (.fork (leaf 7527046286980775231620) (leaf 25840603766799)) (.fork (leaf 96217938927759) (leaf 7600770206283894702214)))) (.fork (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 1187857) (leaf 82208726765350394861289480))) (.fork (.fork (leaf 114908697059465) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (leaf 82814444134824463330082835))) (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 116008477155459) (leaf 85222285795459)))) (.fork (.fork (.fork (leaf 116008611373187) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (.fork (leaf 15944596496403) (leaf 15944596496389)) (.fork (leaf 46731190542357) (leaf 99516071190675))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117108257235091) (leaf 117110136283283)) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 6641530511650192507012) (leaf 7822122132367603810436)))) (.fork (.fork (.fork (leaf 7822230220957683957892) (leaf 1237015)) (.fork (leaf 17044108140563) (leaf 47830836387863))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301523)) (.fork (leaf 100615582834835) (leaf 118207768879251))))) (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 118209782161559) (leaf 100615985488019))) (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401)))) (.fork (.fork (.fork (leaf 48932092911641) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 17044376608787))) (.fork (.fork (leaf 50029859676187) (leaf 102815008776339)) (.fork (leaf 120407194820755) (leaf 120409073901723)))) (.fork (.fork (.fork (leaf 8043492070650799079562) (leaf 8043618171440365453450)) (.fork (leaf 51129237069837) (leaf 51131384569869))) (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (.fork (leaf 52229017165851) (leaf 86440483642843358226989070)) (.fork (leaf 88521357615255) (leaf 105014166282395))) (.fork (.fork (leaf 88521357582479) (leaf 87421577519247)) (.fork (leaf 122606218076311) (leaf 122606218043535)))) (.fork (.fork (.fork (leaf 122608365592727) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918))) (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 1318945) (leaf 18144022470681))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 18144022470673) (leaf 53328528793629)) (.fork (leaf 18143888220177) (leaf 53328528777241))) (.fork (.fork (leaf 88521357598865) (leaf 106113677910169)) (.fork (leaf 123705863954585) (leaf 106113677910161)))) (.fork (.fork (.fork (leaf 123705863954577) (leaf 123708011454623)) (.fork (leaf 106113677861009) (leaf 123705863905425))) (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (leaf 23641983311875))))) (.fork (.fork (.fork (.fork (leaf 23642117529603) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 94019452690563))) (.fork (.fork (leaf 98417499201667) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (leaf 1351717)))) (.fork (.fork (.fork (leaf 55528088969251) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 88255274414891845003001860))) (.fork (.fork (leaf 99517145063587) (leaf 125905424130211)) (.fork (leaf 125906229436579) (.fork (leaf 99517413531813) (leaf 99517145063557)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 125906229436549) (leaf 6641602578041397330052))) (.fork (.fork (leaf 8412490009117514285188) (leaf 8412526040113556504708)) (.fork (leaf 1368103) (leaf 25841275035683)))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (leaf 96218610196643))) (.fork (.fork (leaf 100616656707747) (leaf 100617059377319)) (.fork (leaf 127005338443943) (leaf 127005875314855))))) (.fork (.fork (.fork (.fork (leaf 100617059360931) (leaf 127005875298467)) (.fork (leaf 127005875364007) (leaf 8486285992611741450374))) (.fork (.fork (leaf 1384489) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088)))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 97318121824421) (leaf 92919941079177))) (.fork (.fork (leaf 128104447402149) (leaf 101716168335497)) (.fork (leaf 128105521160359) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (leaf 1400875))) (.fork (.fork (leaf 25841543503907) (leaf 58827026571307)) (.fork (leaf 90068884532267569981440010) (leaf 102816082649251)))) (.fork (.fork (.fork (leaf 129205167055019) (leaf 129205167022243)) (.fork (leaf 8633859947400709554314) (leaf 8633913991695816810634))) (.fork (.fork (leaf 8633913990596238000266) (leaf 1417261)) (.fork (leaf 33538393350181) (leaf 59926672416805))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 1433647)) (.fork (leaf 34637770743823) (leaf 91277957943850287122169870)))) (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 97318524510375)) (.fork (leaf 96218744414351) (leaf 131403384971431))) (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 26941189365801)) (.fork (leaf 62125695688749) (leaf 62125695688745))) (.fork (.fork (leaf 62125695688721) (leaf 26941055115281)) (.fork (leaf 62125695672361) (leaf 62125695672337)))) (.fork (.fork (.fork (leaf 97318524526737) (leaf 106114751783081)) (.fork (leaf 97318524493969) (leaf 132503030849705))) (.fork (.fork (leaf 106114751783057) (leaf 132503030849681)) (.fork (leaf 106114751766697) (leaf 106114751733905))))) (.fork (.fork (.fork (.fork (leaf 132504104607913) (leaf 132503030800529)) (.fork (leaf 8855301943827497320616) (leaf 8855301943827363070096))) (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 133602810945699) (leaf 133602810945683)))) (.fork (.fork (.fork (leaf 133603213631667) (leaf 133602945163427)) (.fork (leaf 133602945163411) (leaf 133603213598883))) (.fork (.fork (leaf 133603213598867) (leaf 103916265447589)) (.fork (leaf 103916265447573) (leaf 101716973625493))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103915996881045) (leaf 134702859460757)) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))) (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)))) (.fork (.fork (.fork (leaf 1499191) (leaf 101717107957911)) (.fork (leaf 101717107859607) (leaf 7010591510958326464662))) (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))))) (.fork (.fork (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 66524279136281) (leaf 66524279021593))) (.fork (.fork (leaf 94298575369917379513745432) (leaf 106115288719541)) (.fork (leaf 101717107974313) (leaf 101717107974297)))) (.fork (.fork (.fork (leaf 136901614297269) (leaf 106115288719529)) (.fork (leaf 106115288719513) (leaf 101717107875993))) (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (leaf 106115288604825))) (.fork (.fork (leaf 136901614182553) (leaf 9150449853405299277976)) (.fork (leaf 105016045559963) (leaf 138001528627387)))) (.fork (.fork (.fork (leaf 105015911211163) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))) (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (leaf 1548349))))) (.fork (.fork (.fork (.fork (leaf 68723570745373) (leaf 106115557187765)) (.fork (leaf 139101174472891) (leaf 139100906021045))) (.fork (.fork (leaf 139101174472885) (leaf 9298023808194401632412)) (.fork (leaf 9298010295745849426076) (leaf 9298023808193998979228)))) (.fork (.fork (.fork (leaf 1564735) (leaf 69823216607263)) (.fork (leaf 106115691405495) (leaf 106115691405487))) (.fork (.fork (leaf 106115691405471) (leaf 140200686117051)) (.fork (leaf 106115691372719) (leaf 106115691372703))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (leaf 105015911309487))) (.fork (.fork (leaf 105015911309471) (leaf 140200551866551)) (.fork (leaf 105015911243935) (leaf 140200551866527)))) (.fork (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 9371810785588751483038))) (.fork (.fork (leaf 141300197744829) (leaf 141300197728441)) (.fork (leaf 141300197728433) (leaf 141300197728417))))) (.fork (.fork (.fork (.fork (leaf 7121298999747529801888) (leaf 1613893)) (.fork (leaf 55531042054213) (leaf 55531042086981))) (.fork (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125908377182341) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8412670170696942895236) (leaf 70)) (.fork (leaf 198) (leaf 4899528711))) (.fork (.fork (leaf 5839052807) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)))) (.fork (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 15503843527) (leaf 15503909063))) (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665))))) (.fork (.fork (.fork (.fork (leaf 44535120453701) (leaf 48933166964805)) (.fork (leaf 57729259987013) (leaf 48933703852103))) (.fork (.fork (leaf 57729796874311) (leaf 48933166964745)) (.fork (leaf 114912455614661) (leaf 119310502125765)))) (.fork (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 128107132035271) (leaf 128107668906183))) (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (leaf 74))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 202) (leaf 817072465783336024931681452042)) (.fork (leaf 14698520779) (leaf 15772262603))) (.fork (.fork (leaf 13758980235) (leaf 14698537163)) (.fork (leaf 15772278987) (leaf 15772377291)))) (.fork (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 1679437))) (.fork (.fork (leaf 44535388921925) (leaf 51132458688581)) (.fork (leaf 114912724082885) (leaf 130306155323595))))) (.fork (.fork (.fork (.fork (leaf 114912724082829) (leaf 121509793849541)) (.fork (leaf 130305886871749) (leaf 112713566560397))) (.fork (.fork (leaf 130306960629963) (leaf 130305886871693)) (.fork (leaf 8707854109071898083468) (leaf 44535523139655)))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 1712209) (leaf 101553310987325458780586000))) (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132506252353681)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8855378520966094717072) (leaf 63227757764691)) (.fork (leaf 63228026200147) (leaf 63227623530515))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605361377491)))) (.fork (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (leaf 1744981))) (.fork (.fork (leaf 51133264076869) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)) (.fork (leaf 121510330785941) (leaf 117112149942421))) (.fork (.fork (leaf 119311307415701) (leaf 121510330671253)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)))) (.fork (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (.fork (leaf 1761367) (leaf 119311441748167)) (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 122609976631495)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 118211661586583) (leaf 122609976533143)) (.fork (leaf 135804116066455) (leaf 9076798002144061571222))) (.fork (.fork (leaf 1777753) (leaf 66526426882133)) (.fork (leaf 48934106603545) (leaf 66526426882073)))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 123709622509781) (leaf 136903762043093))))) (.fork (.fork (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043033))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (leaf 136903762026697)))) (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 104576584825608357357961242) (.fork (leaf 122610245066955) (leaf 122610245001371)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 120410684874907) (leaf 138003407790235)) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (.fork (leaf 68725718605909) (leaf 51133398294557)) (.fork (leaf 53332555767837) (leaf 51132995575837)))) (.fork (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 123709890978005) (leaf 139103322218715))) (.fork (.fork (leaf 139103053766869) (leaf 123709890928845)) (.fork (leaf 139103322218709) (leaf 139103322218701))))) (.fork (.fork (.fork (.fork (leaf 139103053717709) (leaf 69825498701855)) (.fork (leaf 69825364451359) (leaf 69825364418591))) (.fork (.fork (leaf 105784551419033653416149022) (leaf 140202833862875)) (.fork (leaf 123710025195679) (leaf 123710025162911)))) (.fork (.fork (.fork (leaf 140202833862815) (leaf 1843297)) (.fork (leaf 106390194929471084095471648) (leaf 141302345490653))) (.fork (.fork (leaf 123710025212065) (leaf 141302345490649)) (.fork (leaf 141302345490641) (leaf 141302345490593))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141302345474265) (leaf 141302345474257)) (.fork (leaf 141302345474209) (leaf 141302345441489))) (.fork (.fork (leaf 141302345441441) (leaf 141302345375905)) (.fork (leaf 8302034753247350751392) (leaf 1859683)))) (.fork (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 63228697403427) (leaf 63229100089443))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403))))) (.fork (.fork (.fork (.fork (leaf 133606166782115) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (leaf 57731139018789))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678076773038304034852) (leaf 128108474425541)))) (.fork (.fork (.fork (leaf 125909316706469) (leaf 130307766132933)) (.fork (leaf 134705812644005) (leaf 128108474179749))) (.fork (.fork (leaf 130307497435301) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (leaf 61029942616135))) (.fork (.fork (leaf 57731273252903) (leaf 131407277777095)) (.fork (leaf 135805324288199) (leaf 128108608413863)))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 127008828350631)) (.fork (leaf 135805726941383) (leaf 131407143297191))) (.fork (.fork (leaf 135805189808295) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 62129454243941))))) (.fork (.fork (.fork (.fork (leaf 66528037642343) (leaf 66528037642341)) (.fork (leaf 62129454227497) (leaf 66527500738633))) (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66528037642313) (leaf 66528037642281)))) (.fork (.fork (.fork (leaf 66527500509225) (leaf 136904835916005)) (.fork (leaf 128108608659625) (leaf 132506789404841))) (.fork (.fork (leaf 136904835915945) (leaf 132506789388457)) (.fork (leaf 136904835899593) (leaf 136904835899561))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 9150666052579048063176))) (.fork (.fork (leaf 9150666052579048063144) (leaf 9150666052579047833768)) (.fork (leaf 9150666052578913616040) (leaf 59930564976683)))) (.fork (.fork (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 138004616011979))) (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 138004750229707) (leaf 131407411765419))))) (.fork (.fork (.fork (.fork (leaf 129207851638955) (leaf 138004481532075)) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (.fork (leaf 62129722712109) (leaf 68726792478765)) (.fork (leaf 68727060930661) (leaf 62129722662957)))) (.fork (.fork (.fork (leaf 68727060930605) (leaf 68726792429613)) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (.fork (leaf 132507057873125) (leaf 139104127639781)) (.fork (leaf 132507057823949) (.fork (leaf 139104127590605) (leaf 9298240007368016167084)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)) (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292))) (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 62129856929839) (leaf 69826572574823)))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 69826438291503) (leaf 140203907735787))) (.fork (.fork (leaf 140203773485287) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 9372026984762366017742))))) (.fork (.fork (.fork (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)) (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710))) (.fork (.fork (leaf 1974385) (leaf 62129856913457)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 141303419347177)) (.fork (leaf 141303419347153) (leaf 141303419347121))) (.fork (.fork (leaf 8892402629997261095088) (leaf 114)) (.fork (leaf 242) (leaf 7986913395))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679251) (leaf 7852679219))) (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 8255332451)))) (.fork (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (leaf 7718330419))) (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547))))) (.fork (.fork (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699)))) (.fork (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 68727329415269)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727329415253) (leaf 64329148571733)) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181)))) (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 69827109511283))) (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 69826975260759) (leaf 136905775538407))))) (.fork (.fork (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204310421735) (leaf 140204310421719))) (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 2039929)))) (.fork (.fork (.fork (leaf 70926621024313) (leaf 66527500640313)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 141303956300009)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141303956185305) (leaf 141303956185273)) (.fork (leaf 9187586568371679461560) (leaf 2056315))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 69827243696235)))) (.fork (.fork (.fork (leaf 69827243696219) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 140204578857195))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (leaf 138005018534075))))) (.fork (.fork (.fork (.fork (leaf 9372081034554964132026) (leaf 2072701)) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))) (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)))) (.fork (.fork (.fork (leaf 141304224768237) (leaf 141304224768189)) (.fork (leaf 141304224719037) (leaf 141304224653533))) (.fork (.fork (leaf 141304224653501) (leaf 9335178535360133824700)) (.fork (leaf 2089087) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 141304358985967))) (.fork (.fork (leaf 141304358887647) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (leaf 70927023841401)))) (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023808625)) (.fork (leaf 70926889590897) (leaf 141304359002337))) (.fork (.fork (leaf 141304359002305) (leaf 141304358969569)) (.fork (leaf 141304358969537) (leaf 141304358904033))))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141304224751841) (leaf 141304224686305))) (.fork (.fork (leaf 141304224555201) (leaf 141303956250849)) (.fork (leaf 141303956250817) (leaf 141303956119745)))) (.fork (.fork (.fork (leaf 141303419248833) (leaf 9482770506747171700928)) (.fork (leaf 3187075) (leaf 3195139))) (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3416479))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3178761) (leaf 3227913)) (.fork (leaf 3457297) (leaf 3522835)))) (.fork (.fork (.fork (leaf 3326231) (leaf 3375385)) (.fork (leaf 3424537) (leaf 3490073))) (.fork (.fork (leaf 3522841) (leaf 3440925)) (.fork (leaf 3473693) (leaf 3490077))))) (.fork (.fork (.fork (.fork (leaf 3522845) (leaf 3359007)) (.fork (leaf 3326245) (leaf 3227943))) (.fork (.fork (leaf 3309863) (leaf 3326247)) (.fork (leaf 3408169) (leaf 3424553)))) (.fork (.fork (.fork (leaf 3457321) (leaf 3244331)) (.fork (leaf 3309867) (leaf 3326251))) (.fork (.fork (leaf 3375405) (leaf 3391789)) (.fork (leaf 3440941) (.fork (leaf 3457325) (leaf 3522861)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457327) (leaf 3326265)) (.fork (leaf 3350935) (leaf 3547567))) (.fork (.fork (leaf 3178821) (leaf 3195205)) (.fork (leaf 3342661) (leaf 3162439)))) (.fork (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3260743) (leaf 3342663))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3342667))))) (.fork (.fork (.fork (.fork (leaf 3178833) (leaf 3211601)) (.fork (leaf 3244369) (leaf 3293521))) (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3178841) (leaf 3359067)))) (.fork (.fork (.fork (leaf 3162463) (leaf 3277151)) (.fork (leaf 3318163) (leaf 3490145))) (.fork (.fork (leaf 3514795) (leaf 3391845)) (.fork (leaf 3424613) (.fork (leaf 3457381) (leaf 3539301)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457387) (leaf 3285391)) (.fork (leaf 3375473) (leaf 3408241))) (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3252619)))) (.fork (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251))) (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (leaf 3187075))))) (.fork (.fork (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479))) (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (leaf 3539325)))) (.fork (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3441023) (leaf 67))) (.fork (.fork (leaf 195) (leaf 1138695)) (.fork (leaf 1105931) (.fork (leaf 10200743943) (leaf 10201653272)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11274616839) (leaf 11275395112))) (.fork (.fork (leaf 11677319175) (leaf 12080021511)) (.fork (leaf 12080701492) (leaf 12482723847)))) (.fork (.fork (.fork (leaf 12483354682) (leaf 12885426183)) (.fork (leaf 12886007872) (leaf 1695879))) (.fork (.fork (leaf 14227767303) (leaf 14228185172)) (.fork (leaf 15301640199) (leaf 15301927012))))) (.fork (.fork (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912449543) (leaf 16912539772))) (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (.fork (leaf 10604339230) (leaf 11274616843)) (.fork (leaf 11275427880) (leaf 11677319179))) (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12482723851) (leaf 12483387450))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 1695883) (leaf 14227767307))) (.fork (.fork (leaf 14228217940) (leaf 15301640203)) (.fork (leaf 15301959780) (leaf 16643981323)))) (.fork (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 17046683659))) (.fork (.fork (leaf 17046790270) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 102264245534736))))) (.fork (.fork (.fork (.fork (leaf 105562780467216) (leaf 9664323600)) (.fork (leaf 136349106503696) (leaf 138548129792016))) (.fork (.fork (leaf 86871619387416) (leaf 92369177608216)) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (.fork (leaf 102264782405656) (leaf 105563317338136)) (.fork (leaf 10201194520) (leaf 116558433779736))) (.fork (.fork (leaf 125354526933016) (leaf 136349643374616)) (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 92369580261406)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 98966650126366) (leaf 102265185058846)) (.fork (leaf 105563719991326) (leaf 10603847710))) (.fork (.fork (leaf 116558836432926) (leaf 125354929586206)) (.fork (leaf 136350046027806) (leaf 138549069316126)))) (.fork (.fork (.fork (leaf 139648580960286) (leaf 95668786282536)) (.fork (leaf 98967321215016) (leaf 102265856147496))) (.fork (.fork (leaf 105564391079976) (leaf 11274936360)) (.fork (leaf 13892911144) (leaf 116559507521576))))) (.fork (.fork (.fork (.fork (leaf 125355600674856) (leaf 136350717116456)) (.fork (leaf 138549740404776) (leaf 98967723868206))) (.fork (.fork (leaf 102266258800686) (leaf 105564793733166)) (.fork (leaf 11677589550) (leaf 116559910174766)))) (.fork (.fork (.fork (leaf 125356003328046) (leaf 136351119769646)) (.fork (leaf 138550143057966) (leaf 139649654702126))) (.fork (.fork (leaf 102266661453876) (leaf 105565196386356)) (.fork (leaf 12080242740) (.fork (leaf 13893009460) (leaf 116560312827956)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125356405981236) (leaf 136351522422836)) (.fork (leaf 138550545711156) (leaf 139650057355316))) (.fork (.fork (leaf 105565599039546) (leaf 12482895930)) (.fork (leaf 13893058618) (leaf 116560715481146)))) (.fork (.fork (.fork (leaf 125356808634426) (leaf 136351925076026)) (.fork (leaf 138550948364346) (leaf 139650460008506))) (.fork (.fork (leaf 12885549120) (leaf 13893107776)) (.fork (leaf 116561118134336) (leaf 125357211287616))))) (.fork (.fork (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 139650862661696) (leaf 14227767375))) (.fork (.fork (leaf 15301640271) (leaf 16643981391)) (.fork (leaf 16912449615) (leaf 17046683727)))) (.fork (.fork (.fork (leaf 125358553464916) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 139652204838996))) (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.upC 0 0 [8, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [6, 3, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 13] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 0 [15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 13 0 [12, 5, 45] (by decide)),(m.upC 13 0 [5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 10] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 10, 6] (by decide)),(m.upC 14 1 [12, 10, 6] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)),(m.upC 15 1 [7, 31, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩,⟨⟨(m.sepC 19 (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 23] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 27, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 27, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩,⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [23, 17, 29] (by decide)),(m.upC 21 0 [23, 17, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [20, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 19, 31] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 31] (by decide)),(m.upC 23 1 [19, 31, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.upC 25 1 [29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 26 (by decide)),(m.upC 26 1 [27, 24, 10] (by decide))⟩,⟨(m.upC 26 1 [27, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩⟩,⟨⟨(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide)),(m.upC 27 1 [26, 25, 31] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 31, 19] (by decide))⟩,⟨(m.upC 27 1 [26, 31, 11] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 31, 19] (by decide)),⟨(m.upC 27 1 [25, 31, 11] (by decide)),(m.upC 27 1 [25, 31, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [31, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩,⟨(m.upC 28 1 [29, 30, 12] (by decide)),(m.upC 28 1 [29, 30, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 31, 25] (by decide))⟩,⟨(m.upC 29 1 [28, 31, 61] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [31, 25, 61] (by decide)),(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩,⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)),(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 26] (by decide)),(m.upC 30 1 [31, 28, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 28, 14] (by decide)),(m.upC 30 1 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 22] (by decide)),(m.upC 30 1 [31, 26, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 31 1 [30, 29, 63] (by decide)),(m.upC 31 1 [29, 27, 63] (by decide))⟩,⟨(m.upC 31 1 [29, 23, 63] (by decide)),(m.upC 31 1 [29, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 44] (by decide))⟩,⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩,⟨⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [40, 45, 9] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.sepC 42 (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 63] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 45, 15] (by decide)),(m.upC 47 1 [46, 43, 63] (by decide))⟩,⟨(m.upC 47 1 [46, 39, 63] (by decide)),(m.upC 47 1 [46, 63, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 47 1 [45, 43, 63] (by decide)),(m.upC 47 1 [45, 39, 63] (by decide))⟩,⟨(m.upC 47 1 [45, 63, 15] (by decide)),(m.upC 47 1 [43, 39, 63] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [43, 63, 15] (by decide)),(m.upC 47 1 [39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.sepC 48 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 0 [50, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.upC 49 0 [51, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [51, 53, 33] (by decide))⟩,⟨(m.upC 49 1 [51, 57, 17] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩,⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.upC 55 1 [53, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 59 0 [63, 51, 27] (by decide)),(m.upC 59 0 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 63, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 61 1 [60, 63, 53] (by decide)),(m.upC 61 1 [60, 63, 29] (by decide))⟩,⟨(m.upC 61 1 [63, 57, 29] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 60, 54] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 1 [62, 61, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 61, 31] (by decide)),(m.upC 63 1 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 31] (by decide)),(m.upC 63 1 [62, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 1 [62, 55, 31] (by decide)),(m.upC 63 1 [62, 47, 31] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 47] (by decide)),(m.upC 63 1 [61, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [61, 47, 31] (by decide)),(m.upC 63 1 [59, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [59, 55, 31] (by decide)),(m.upC 63 1 [59, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [55, 47, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 3 0 (by decide)),(m.bitC 3 2 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 8 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 10 5 (by decide)),(m.bitC 11 0 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩⟩,⟨⟨(m.bitC 11 5 (by decide)),(m.bitC 13 2 (by decide))⟩,⟨(m.bitC 13 3 (by decide)),(m.bitC 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 17 5 (by decide)),(m.bitC 18 2 (by decide))⟩⟩,⟨⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 19 3 (by decide)),(m.bitC 20 2 (by decide))⟩,⟨(m.bitC 20 4 (by decide)),(m.bitC 20 5 (by decide))⟩⟩,⟨⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 21 2 (by decide)),⟨(m.bitC 21 3 (by decide)),(m.bitC 21 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 27 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩,⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 3 (by decide)),(m.bitC 34 5 (by decide))⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 39 0 (by decide)),(m.bitC 39 1 (by decide))⟩,⟨(m.bitC 39 2 (by decide)),(m.bitC 39 4 (by decide))⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 43 0 (by decide)),(m.bitC 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 46 0 (by decide)),(m.bitC 46 3 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 52 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩,⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩,⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩,⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩,⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩,⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩,⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩,⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩,⟨(m.pairC 19 0 25 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 31 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩,⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩,⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 31 0 (by decide))⟩,⟨(m.pairC 25 0 38 0 (by decide)),⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩,⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 31 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩,⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩,⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 38 0 (by decide)),(m.pairC 31 0 38 1 (by decide))⟩,⟨(m.pairC 31 0 41 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩,⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,9395408897,5100507138,9395474435,9395867652,36243148805,37316890630,39464374279,43759341576,39464439817,43759407114,39464570891,43759538188,43759800333,151738241945615,151742536912912,327691245096977,362875617185810,433244361363475,327692318838804,362876690927637,433245435105302,362878838411287,433247582588952,433251877556249,332092513292316,340888606314525,464033908625438,340889143185439,464034445496352,464035519238177,94567933251618,94568470122531,367281180872740,376077273894949,376077810765862,393669996810279,499224186818600,19596021801,23354118186,27649085483,57720213549,62015180846,53959954479,62015377456,62015639601,57718050866,62013018163,178140481753141,195732667797558,230917039886391,195734815412280,230919187501113,195732665831482,459649822396475,477242008440892,512426380529725,442056560644158,512428528144447,512430675628096,477242006474817,512426378563650,398961164933269543421546564,58794086469,63089053766,55033827399,58794152008,63089119305,63089512522,63086891083,34536232497912903700557,178141555494990,204529834561615,459650896138320,521224621297745,459650894303314,486039175204947,521223547293780,450852653797461,521227842523222,521223545458775,21745864793,25503961179,29798928477,32174977212080062009438,477245766996063,543217001664608,477245765029985,490439906529378,472846644777059,490439904563300,543216462696549,490440980271206,490440978436199,481642737930344,552013629591657,34536448719079703908458,244119770468459,230925091967084,525629111111789,543221297156206,512434432610415,525628574109808,508035312357489,543222907768946,525628572143731,543220758188148,239722258862197,244120305373302,525630184984695,552018464051320,521231599505529,525629647851642,552019000922235,525629646016636,516831405510781,552017925083262,31947657343,33021399168,31410196609,31409672322,31408623747,33021464708,31947067525,31946543238,33020809351,33020285064,33019236489,26577834122,26576785547,66311590028,67385331853,65774129294,65773605007,65772556432,67385397393,66311000210,66310475923,66309427348,67384742037,67384217750,67383169175,60941766808,60940718233,56645750938,302267762492004626020765851,274910391472284,266113224183965,266113223659678,274909317206175,274909316681888,257312835670177,547622564827298,547622564303011,547622563254436,556418657849509,556418657325222,556418656276647,538822176313512,538822175264937,538817880297642,279308438048939,266113761120428,266113760596141,279307900129454,547623101763759,547623101239472,547623100190897,560817241297074,560817240772787,560817239724212,543220758712501,543216463745206,279309511921847,274910928015544,274910927491257,279308974526650,279308974002363,556420268134588,556420267086013,560818315169982,560818314645695,560818313597120,552017925607617,552013630640322,33649887875507965694148,275657520292919820109484229,295012731564574974149791943,27451673835331179581642,295005647204103767823323341,251482546378130106297258191,23909610725211147210962,2416152788,4026765526,6174249175,10469216472,36780085466,38390698204,40538181854,44833149152,3490025698,7248122084,11543089382,37853958376,38390829290,41612054764,45907022062,402469848453359,411265941475568,398071264547057,398071264022770,411266478346483,402469311058164,402469310533877,411265404080374,411265403556087,391704363136410020340699384,391706724319651455163306233,31289353326164871090426,33650536567599693697275,33650680682787769553148,394124871286943072905269501,33945864629959086248190,191337842970879,200133935993088,186939257491713,472847183614210,481643276636419,468448598135044,481643813507333,472846644646150,481642737668359,226526510551304,235322603573513,222127925072138,235323140444427,508035851194636,516831944216845,503637265715470,516832481087759,508035312226576,2476177510334501902959958921491,37635807919851809476887,93181881081063554290827707446968378520659747344666,257527913381994995692802332,2079965361398734984301899256094,276870726549865660946780448,110876397857,20203726429766389912307142815322407,295012141304800008190693672,114094936361,4209126706414113260082641113386,473913975381508598435877163,2476177510334555939557612818732,295012731600610359648588078,2060145022143449308805405741359,2476152119350389026202514690352,2476152119350389026210031046961,2139382855178826834701491671346,2476177510334592010144664064307,116241895732,1911609144309427916660282003766,102822875447,696982703006230876627884922821027457634619,301056917940763964056211773,2416744296976998214624686018879,36750364204313750999361,461828554846805749273661763,278084965896596592349352261,31288614639056880046407,3268312835528038054057002471753,102286266699,113023684940,2436495720376259463441191375181,297423793991242605182685518,28042366043830084112720,229723062631056051436032337,3819501137640591701,295004909280271238586569048,301050571450086497807700313,308304126367774272855937370,2525627403204806843238224007515,2198811231504886504404969623900,113022505309,102285087070,27747218134252147839328,470287788290532664729211236,67797605706495997883648211980384342377,680645826161727554313344698854611398824300,1881890119114936044387171766637,233350725533615477018628463,27009186215327559356784,105505788273,461828407236833154376339828,10304702164991478401066422056653177,111948763514,301056475002715806500065661,10304702166201142054406405964435841,102286004611,111950074244,37634727005355653271942,114095001993,37339687195366940021131,295012731672674566863458700,3723878399419406515654096589197,2357267556681259363553881133454,1881880445346907620353327534479,101211345296,308304126367774272855413137,2079960525695456527984223687058,302259054529800367040696725,34536232493505190302103,297430878405763610013012376,2357267557714277038278685790619,2436495720376259463441191571868,2466273982050450724810612576669,36749283289814641971616,302259202175839138057359778,308303240906033336071000483,37634654943360616010149,1822452069906183584195434549670,114094805415,295011697718145550341771689,36602664210315653419435,101212262828,3654553756333927461526159757741,29856974740725743986936139547644334,696982703330798953933988280747377105998259,308312391481982579375968692,301058836456188620449812918,70456386216624323759461067773664432570,115170382268,2436495720376259463445487063485,297423351269384840449135039,30992789678531565876414272769593794,116242420163,479948568225676996370371013,301058541254246842370396616,297423793991242607867564490,479958604479581744309408204,400169500385016218778800589,70457359891139638563532955323616924112,115168022993,308312981777792938081489362,30506011848043778176258150432543187,302259497341767518455140820,3733752895034952956850416652757,22716853402797709424417319644860887,3783299521304960605267365433817,295005647204108173386584538,114097164763,29856974740725743986936139279012317,115168154078,201914964208226052352381407,2047375332365407694500056957029573159162336,253228318989209752806616308309103350246,4129908222390964493305439719912,2436488466673677722497690833385,2416716485631858346873209000426,195868859424670205243167211,162182611202807725444885243874862666236,673539614930436828907921447873947809667929902986629631]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 147762992739511774940242411675682672418518924743384791585741098252194505450906861070477023171941857749768444499651535346397080352715523676118862186230455097101215672126138642221367358684572418908597473400097581701254941596708759356723696907425829816303429450794059861346360485458513027335710652017759762622346329390545732766294672488693416690627493178966909405346151514365726987606432119177319147598018605346736845762819635942484407861618634337521599825403741825246480030235602498392544638821857840416741910022038508944385155995653622634210807790890106520652733195322835478312841532516771081305813059136603235009069559500359606006971343659564272425729905539851212710621031411744760613212188778324927318551870564706755868646509455930329477816481114094009843352319033194210205300364468146528477284814988226215120570681072753195279079037893732629304059438443092964666534552023466204382761392211971221464572122855784145899184372617781222614979063781017120304316644699758271342061570918046864899376457507445034055054877282116808989232489789924790440957130281097233550755767265836011893327447875089479567080844548589050403528566253874699158187925612581654618253532753981956792946408625862402378957360968166290125917400722999546948697772414024972626487529383628884268412687873240308338676485014710462992867120072501584089282409673729855716801915131353577273429334978219393399277715447431040847031085375600187304007151749794257964472705979816866862017972533958600735181324927522602936224556398336650774434683794460518479866923453951229665796029315574965012326487617343649264668004372165970909554018192386482225334859228917801340689134825929305398058821203762063768156646116639982830159015696910175838507294952613640523969934886892451653901269631339054149047117427488569607136982721006255860475413799325802213833363461938599189833614016560275936399874338335844732642133165450117281012899737379593915576588826430789420338436411917087880948394521947749926965057916172244263693925078070279417663683094228664905275112996679267386905993938598915010256462147454600452607677106811307870925121808643074486885179034459684039497017884334190500115764650036182041848832586154315336411185832456317665311223488878483441168457817653672839935586503799838750938170261693575484341110089429084321801995347012812927227338212752377435330273540238302624573157692116168198635208584002593856948277779745124387807512642938115664910894868793721915541583817030759581768295194718154118689752100758485035228737999859226210752260582043928981308209259709899502975303725702369709139598331800691917386548164017078177933828741436160085268162516374430604387478466081445481385493587575645861973535052689858737205691985190958742739504613650131209177326278882211761465732772119367685016403600131970038372104871814786223879836855679066164558036949389153563144773043531539015939762632481025307280410355746974093132441246992210001518163496239540230739148105393962785305102313867960716205697580161193125155609828617248765314334862991606035541020885178824680797566172202137792454972958221057318453625082190219142782658954839610975039907948999584756499835670601500803635417593197077823156646300373113662155120013086920941282700846358400584775668993658712031093618256764380997041077326962884664522672764288500792253409848159702724559187848151459419927508185590672716195385754024078640410654817973740209689821803104541088956646915783224019990069180260386999555148281180544046126172387786024918929329351882105938823714778471232080832155390888830868482168791959557035156825662772367220089212505586525423438335789576494064246405895782345452738714439904367337463570850072308386537059170404156443768610040666709062632150893517224158288448874585741435076878345656227523170084931446366358884812837889466013725425776712751437911758627903375874603979938185559315503158015871275553270159425160716810911993557564463565518307438113684508864728213600937939266286100400887205242290865106462988533226388968087021701426566628783439756140945527965137895382527998092814419121693997892018579220705336080899500959514139179267008710819288268275075839592478524073209698150789709752492290313870028680715643750438728219775664728729942030647429136877284799150473127057376483616470166550015598121848674136968017511806747370815353883480328082166409176867367042321177640962)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [227305210955793596409877021,27585315141253940271372237661835840,276871759909884336914338372,295012141268698634814329418,3723878398533908688737902826060,295006385145928715806052943,296214868243694372581610064,2416692306967892101700038824529,3763492480676610742045980365394,102283252308,3773352469772257303686535320149,2436495720376259463445486867030,3367345621852282965716307153496,3763492480381408725488492253787,31289353326164871647837,32027223089113253712478,2069166696128345225447508863902661367042656,111947453025,113021063778,3763492480381408776077034000995,36749337333016075899494,257527470516024240295744103,305885979562621034839183977,114094019178,113020539499,110873252460,295005647186089369313841773,302259497341767517918794350,305885979634683029876970097,305892030166741407243735667,2416716485041508486718147039860,1822468994867658184605565194869,4169536812676645655884194386551,37339633152170875228793,24015571418791378817272311907095163,3723878399419406482655862362748,2466199027616526871086307971711,116241764992,295005647150034184015811201,36749283289818937463428,67797605706496000835523644320311874184,34831632655246777520778,5983581036160282617118234971523741382334569170540512809614,111949288079,2466271563903663596975080739472,301057360662648111433388689,658865096222756303902391921652823510094484,32470161148251430589079,2228553225847625515833628431001,454574999821002989960434331,29856974723800339718409370964759196,37192743583977506771614,696981374102783361978372380764608531010208,696981374102753647790356852824752967389857,29938104371886057809117016161915560,696978714916565614411619260651752140182187,138859426403806446360785379593646256199461228417709,114096771758,36749391385007697302193,2436495720376259463439580762803,19959772940113096557003625862894261,23909826915584906826423,297423793991242611088888504,28337117550869238256314,302267467254038449236808380,29856974733472189105270564448539325,33649779844097590301375,85080409535713575534448343484636205760,36601258895891119215298,20284846164662158320711406885868229,23909718829193849737927,166172485690399667443894345174160052938,15578703124155107335238112896848588,34684040540910610682574,3773371812585659403318149386964,2476113429001218344082526769877,1361288325845743537990507529104133618471638,4540129834176254680,23909772878986988360409,32321614270791040504539,232139437269527187454071517,2436525943521749829172438078174,15416493386690639906371913330037474,2436488466673677744489534001891,285338963446067922303619813,37191554706249824998119,3763492480676610709047746138856,32026394321216353145578,37486702611429177889516,470287197922664710911759086,459410703171527897864082160,276872350151616307126080244,295012731564574974148907766,20365421132186129965482570888614647,10304702164986902995967419068748537,680637185043761743939122031412482794525434,304684728561435151883965179,3773396000105323967916474635004,1911609144309572045044376441599,15659872394787220599591808007344899,244598398151462392337370587051221881605,11107023497534275847902170792825934410044543750,11330085404004265069368016619876372175694467848,10705582850736492473091220706700481750292370185,11330085404004265019799638835871773447304123146,11330085404003940501245980409144990291283546891,11330079956162999776768275312891753732291302156,10705659090604142328805275201257599610123850509,3437804625218434613907256940348825841391042036394637605100663781069582,1355849127726647844154196986323755754722063,1252388665782302894626055665133156078064401,11107039833746993388667336816694032499249648402,10259567952083521991753414510154690734218416915,10750227907911154693784318200776477932107993878,11107023497534276145040421661168653142580663064,3644650234838908650420291539738,30108185147923100734235,32173968282603196322588,32174472685761461818141,33945143970446965805854,34535439789602838221599,34535655966783267246880,34535655962384952005409,31583672463447323906850,24795162540335207420707,29517529023204852634404,29517817253581004346149,36750039967126250623782,31436639013189729227559,360275538129070279925764904,336094070185633119124132649,319167042135229309839872810,319167042423459685991584555,355439244482743809409618732,423138205676134613663028013,90989494738920928616281157462516911587283936351023,285340291935918021595534128,233350725623694065024930609,272040779628476411782599474,253902021312832249476518707,406213243949297436000260916,297422908529495076428682037,308303240906033340366492470,279289906697023172663087927,297423793973223807016080185,1257898213499540007081870234426,30911660032861337989466484223644475,493256788495342665231176508,493257378863210619048629053,4090301392622498481251604566847,4209143638755366494641562391361,113023030082,4288323435380931724071840355140,104432898885,475123491568991181428036423,106577564488,106578547529,484794307758040261008233291,108727407436,109799248717,109799707470,109799904079,109800362832,1274166737589801124027395877263110735270737,1274166737589801124027395733147922659414866,1274166737589801124027395480946343526667091,1274166737589801124028428912945636979643220,1274166737589801124027394237939650620920661,1274166737589801124027395625061531602522966,1274166737589801124027395661090328621486935,1274166737589801124029609504566354390946648,1274166737589801124027394237939650620789593,1274166737589801124030937670139661478663003,11240849746797023864458029404733590955955458908,1274166737589801134911712768529093080257373,30255578934535570723678,34682797512225863111519,149552997973036476713289881468100285282,149552997814577732062234545946546017125,149552997973034057090763221133633917800,32470161148247404024682,2505892906980683557664488035180,2416677798529620899475105157998,10259567940782649900744703552080539091696489327,1344948793547213641538449316525926789026720,24795342688717003559850,166173459780896683451945461498086233003,28383405302655486720327569772823170021845174317046789778522090493690778558,2545499732174068760676978529217,1252388665782302894627679374928409727210447,167500983806671164854429396569808573394,285340734711818994744169455,10036489698764882397827801321586646068705760241,308303093296032159240262645,28383351379469134362119044745039244043221486705870437037979543860273222650,20852822966667609224906729282769919]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 6311004919815494321724943598266941071372856001459081750665210803307177199553769999477203988972500496504865020537458701322948265389385025166475373850983068303260004275236882942951121825235907791322659450235168805151333388888357765334130657615580327253005590859651324840344745024775968475259221623149585334454055443301099923980503757823546051271575392941398562548026465703097771784986990862291109773559841861225306145591520935849015834137298843414102069319541935114407988914769747863350402527925367027323010180899387704447588975232943072150649774811966942915263999892994168040354643736949672005093783987588030810728398937087991480628447114297586085723615304484505449331712604496566828950687565213577612701952140612053693015003334751596066526254593651164383903542737794357690341714924419903051113399936291832462122846286875123850328968417329249126403847346343956730169488805282315153465582081537624238069610242678854133268066084813984355108463914397135701821649086654693023122172222088568835378865662871175498494165315549338864347348750436980497595623441773257043501751881796795433682902522079230806884147341031970556204532372444283392750859126915682454277757291354803049887109288061529638840424608338459067157713672566694538843423891480162653716980644909027555894769827705616188814265066332685312889415993950774829743878536772503600968823493303716188337227810725915783680515999201818003586964122151733871610489182376252751757571742786323742951484516979339827065182686362880964712266557558426194734828846865179127438633717506583708118577727960658111035283608980641769787830798064418144303144629759812589850835428823400183455938306356875743633863788318325804864620790657667292868747772265888272744789132626303135732814580404180175709743395425148359705745537608878622749634819178858554883548045516996873099369196539050605623797709698681498044664103051347724718341557618767869603660824060985327325804074192720984497913177984152440172541716787973943470239673817205376778635470593337483361915925562276601130664652543202433198118216092157576400161063573629115469708134299622612748081167814530622758112576955296676161499946275791392760163437525237099657917394502010728430791217798545879315785084552029963439056665208236237515262970011159462193589626801441764321725566097023202241835929380066573343357768012673247687931294725510211781736258260422114865071917890678994213100163274787108748175852939011274199465306745404387258311628726081747565784494828471868767769939458087390781146084617089040227639182195199703550714736863366682622405112278283437722607779595098034457465411443714307263917339680851609850690072792449738922152247124618952901153850992251612061300995281475360293615131028546017531190210022314397943243390148616585343229734332330483410208940585913000456208898291518869143230466699570253576758852796997902873992385281025052605020763189052894534272559540124980334814355414174979438163850219057058783123662371629621300501970955350757729353710325075338091670904855899266798270452345174080854165552711306583477741291826828621596898680570891010523372867320555030359228186904114213165333335488466734172721506114846697948785021076314418299556045085136912822186281352909422179802964718796253442775624476013204379324664762631023833619918128944264000131042407944757471390017101723162841174680302289723229634822722376329149729977074595620168432887409722301464044505188011925369447988405450388505834743134100736571523105234196632718342745124382244469089983149017218146428290950537922650592016067832659450525596212506205592725820966071962123193054879296118848525446933410229325774146230977495053360453124480424381504336785974037752652072984348244834830350696572)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2060145022143449308805405611064,50222797452153330958559172054618152633195623863252414652617790,2416739461273719756116578145349,37487134910811498943569,3733781919733761615448401384530,34240472021809630516314,10437973905029675633688594529296045245562754140,20447046011897116604632826269275249,308312981777792936201655410,37192960029468036306132,167502525477800362327216208234809529594,28383324403065613734788906261872242277452531966397768657366365130598552849,302267467019816075650635039,32174472685761461916960,1377629194593401295419422526826369738511652,28383324403065613734761967132183887848076909541722793056197942482754770323,3723878398533872701730917553574,279812878904908069674180437794372588969,769324606791321564145130460801381735091092775592957367,2416739461273719753907621893563,6302316159763494964905585548913275562810126857094239786442,27156778182317086840272,27831130778720043445225801713029119960169699564433670720487940246886028765,1904765419233728709365237498581040454806907398510217009564290999335858210362791423]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1056758536942119540510028148823413642262842097301848612054192385105312374371418253880295364244547055860614990599286341459944917973211847266355235281923552095466332378342548254928742329286736347647354289384117762353986890672226230451062773552918611517556447330864481623189910270448275515257248865481542748227356908800514269008856072134328591536305647496010607294764082149728963811686025442189842750209154817602374636831929052330684384659046899985387005293201610570399249791331300592869759794685283051564149685046578743658987671069543182005731751104745851046061706018740828122022507372291050838699334928543479616721526490532439839076574877503699092772388744120100363372527950635783639059250807048473456152206568691969055109471806380144391179629936475945170643005000433333324902123448927900059476736745481759368615943453409920079385825991571222587831056943748066418329429643289701409000961553389250070761268719396188852233040432088907008686572077191340685009982404944916118836258002496199080571546107519735991041383823839514218383045425654822482737325513192687789488259635431890036229787727082123192680689925778128125586196052493158082707196952204344354843378776342657682187188892821838764665533549666437608702871182355084052385803137997228975018074770094508749754169708497742127144427887020567256327781832024149077951559469477142145895748971992432045954964799007818277577796848262712906481503419199892805846538438325555966213624796137373267374859101584262389063618805628483567572680111223631026315340335890154606144370032911255704085738694690502584153453329493681720399715480127245316067716259363892455650298192555542234227509266057612549705757103561538269831435796958917158816728352653076688497355526932722172998062161969561148171257586074623394341263281446995382334535095326824812078888823021493916609131023030100934233396894130264033332061223788725710068882059300473797779107542957238558030024089837701525097529118137168546208625452986376644927562284909504366113081779225204777681272231556898372531163113427244683444879576668666924172625646219044504185422279119547976475954728879066415998775808398913387337107947830244924327003372032898966282960767834721429252285107227013433827904001474414950192912472488600417753771787908163562729821610379402582175242637659458573357852081954573367687961988530320068281339832837728184014459508088360861683055144623482396732723741143329517211970684765219849558209714628833218028323978788778376116304829081853982553919473581786090480641787968228919780603525807487008554647576591499984032876865841414881098074909631613885184197472022573454397439770239446650367432009871120577733008889073358682269227489591162754884428709836491793237289785125682725191662800456308759845287447279858112629819102211954312523608288225422448270968419833304503791464352668501223251219078314035977529616559785177534527260451350183478609049569364120190470786538043838853335971641368099944372922118425704410778743387060553656826038574672134748)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [700480571228163632018714182750889241902928001771378205,1388518893407089120559683870405724326204959,2476109802223759500195002422816,2436525944407211570107343935012,264782796933714012697237030,34978161647371867461159,295012731564508993519982121,2436488466673677744489534297644,170825595427642525089939519466132608557,34978377824552296486446,1355837829288852032214620115681129652688440,411048357058066173695497797,297428516934256593191147111,304675870953345364148524651,28485213877015359723120,3763492480676610673863373526641,28883389355890008650011861386040947,102285612660,83086161804701564202666733377900811897,24015571418791378763220315990955643,24339961177118137820708011818653309,3842681951956134581177951196798,244588337076039802588686110220977739393,279289906678997778231400067,1225140818581491038052604416303712557471369,149552998032482986041001883492322776716,297423793973217209137469069,32173968282603196487310,34535493832798366832271,36306615475246240863889,122302606976214152304122268360259016339,10393394206663181783458085052439228514846774938,4107742508908418715,2436553755900015493231129433756,10259567952083522160145901292817860877245617822,295011108088942715088803487,85080896432399607344587011642351163041,2228535091960079097015898347171,712453192016757525824886478384595664306024601062348454,2238416850724183394544560215719,37045314008291889780393,28337495925805704812203,696982703006230876627884922818824138954413,10437973916330223176472984359208399037670233774,295012731672674566862411439,32911838036754411624112,2416724951802412882353000191665,295010370201160965587343026,2297893588806168727225953851061,90258253303861107049531531220584905728836719220407,1361255759516408360197053730528824851633849,82217808575021990315336249900160821444370427942589,27452052210267646138047,256315592694814884812986048,5787397658398110298036669981902596484667961691109745891010,164177913629005716112550315591200282308,34831632655242214119110,2436495720228595419067758450375,10259567952083603260073754956650430068671780555,6130655703078976486655999008660408990566266960967458494160,736401359585748506248796276562286778089647536523056849,84046380647114718988487194535546273663668190844628,297428959638095568348845781,2357267556533577324573147829974,29518339723916216669911,20447154954256206821151155791468250,28042438110221288937181,168822178809387606603971444087015479007,5787397658398110298036672415979925483492992254969355310816,14118221077468883868728607644391138,34682725476627695507172,688507948923119060060323886584180983412895213709563623,259947093583189105867265769,276876482852898333780481770,3836152894397205858900489783390719197829011179,30992789678531565876414268742538996,29856974740725743986936139279144693,2357324384901914691888170342134,123626479682905264308842688850356737784,2228552018249989541686609057530,2931643918988211984657721595643,2287990063768852693607158781693,34481304692310739782954165007095551,28883300220580402643788181124978432,229723062631075845329590018,1225138159881932261804611878180271725090563,2436487257009826217531498338053,4143813095423579910,273244834714925284021344007,6302367044866001865951826836308535048999968669503885809421,168167626213903181131345639724951934736,3423140386208716562,1377618559227823288673596299908031194994452,257529537037775644066322198,2416735832577565334785567102743,85080571794990405781694210867874371356,10304672454430092956116870290118429,1252388666025523417383093047050380066297630,15416493386690639870343116580034338,1911609144161998110052523808555,17525824341162468728607610947966766,261155133526676654541412144,222466703393909317098968882,233349840089919731243095861,20365421138231644363140675460994871,298631686324746573507532600,11330085404004265019799637802854105319569233721,51628721100354473431811158234748660272637672457947245626431290,276870726549892051369924412,274454203490631046900324158,1366723540256313088439597162824540203128640,80808417089,2822633862414487352197232596802,2822654423304230979103673423683,51227035659078587416154583313184043447993159083499915319056200,30506011840789780536712614946051913,35273525729731649312586,36602447894566155884365,295009779797257610433042255,577178715886279451109385750502753301632849,24352620850743750104914,19797493857452180447155474391045973,28485195987994196285270,149552997943323497771083457834419623779,276872497851704879334332260,631635859755516942799583184777927449515880,36749337333015270102889,10036331793789250338905129991918202969896130411,305885979526585640750290796,308303093296051953671116653,2416735833167915194939288622958,297423351251352848142473071,6106198640188550294582928404754542283690303320357932242801,51628990870456231888745738119812291988010385007261707843278707,37635789863667294771063,36306507388855183972217,23041728506159402168703226862933883,1546370692859918862853756888927043240728444,297423794045288006176937853,2476149696628070683185024571263,2228552017806835285576793921410,2099763938661282206735015778180,8600751901146032489903186796156806,2228552017807249618943145875335,2476144861367676229619079419784,2003805897119490486601946643012169627080587,272040631477986096472168335,11107039831087644664048889693138851716203681681,2436525943521749829172438275986,305893063778893483495561108,51226937549432785403328377482161171662274716858011456252811160,30830500685096632955841576960923545,688507948878386898575665589735503102316516606549301147,296215310875440560202356638,295005647204103770776639391,166172485720110228386743467371007907746,82219191221224298970483057742769375528616407472036,36749301299813494134694,257528356446190115056555943,85080896432399606901774991719746803627,658863766021046400477284489219673850255277,3367337155682124784364033808303,24015373314535170207209913720805297,5983569059884847872859328467547697244613490483658015512498,2436545286334863663240038782899,34978125583382422362036,19959713518990767974763075358463925,1911583752734730963988171495350,5983548106701204207644858164751700196680375254018747406263,2416692306082340262380816701368,149555675508627120747522684244203804603,2525695103493445145635467237308,256314707251099346485909437,6106192650954706686293509454532636745453251939594457978814,13630789516704225927292148277974976,2436499348039234091454317664193,19797899940475415060339222150617030,2545513031981398008878019090378,10705659090603736264650840825108304621161027532,2060175245436675758910058469325,2268149173217337386396398688207,233350873107537253253257168,243021246520722781740603346,1225144806833465099540523710507598361171929,4961044899104028075923499720074774300538807078283021051054448381270000,308312391481989175639513073,11374675974789770812576009985327641503887923191,42075647677571486838678330246433279069096616260722865574717817637508487167]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 782117763508313783083194321831826960995566078435930957576710089182645036411626517852197363323075170082507489991699713756034371539748824820125050032790065856375816545845355859602467715556759034853806363824494488576223311138292074702851035157206635158327945641982140968351078943141102842853067814588955135892539874966361528041229799417611215316973100885528818967675790790556314064511571795428344758559154990973497629256837462652670371386014627319089635087109775766585688649298255416514092542137841407113767780716360959462526532285590826525053855673536982790013528865076196781808398850322977291678559521317374882904104181699452465865709704699108812606865155589292416311066654429360112571262256388204921262469739676957208829119806229939342498273456164038314053744643060117262676239644758513483364671798729011711779424003331094637938730323113093805265530447041952546712305468663256600812711576674076671029439316965801338377669776058336614582822682437993188867532001765871224058797866176287929120030989011074573254226643953517056893503498808298923635802345621282770444771039891903124458701881781633131629300063255475650338499310849935174100459736965809182224343398368444940981490356498033673363578461145901832625611390109629899094187942081397500081982689504882763781427199680715807327850363064597918981526976172271589178108227859310732181146852742637869330699671171522899906841980287506612068727000235371122560808318376998601083351097079226310485361017848462209571496616087796339978177041116661821237579048138569060224605131057651551235931779057320567212507060875418953125538795361593835904327834220175495441745707549031694528573126331023586171967992376029010107424415260732861240311270630616992311171219589008445785233278475979031033419615913692032126561462871205662013557301829861533878880228341098221781876135263130724996123685442063388212994645466399623881385932551511759646888233927108901018608149920610467885384280633449389953465204859662779525423942960055164040236876765351568436714062746223869957397771417319959923298620457792266483275608404237216039077047295057769852199339196890771337356039634461822460476095778319902735570969884951904736428547297709688561783897474928015841242558970516691744459758511387606958434444338659505423252444136702076209836825441902890513493684895371686359214347078700444348267979134395883643009240774944666414365741845123884716502383571590747783164693709537752751796273510334153303091732103968211400247967363325946714727296726093542443000707757269630420804156641925690492319578891519927204411044490515514862363695255238862701182135892432957569656593983501280040639251051929034207658530092267902032169358501428628559488888315315026097923157881567301703161365064202489033038234337453904941705761198235615872669816032879511935701887806684884088591826970794574817875910732120993730104598167463336952706809751085859243980881374260794848406755919717205432793487592817558732126435183666093784513845809524609916494975222631653825076712421374490922525781333043485196838302556644607564965104514508395875890622427350237250877783998956808498677061241907025032480793393094213348175688885622216630575169142462216351205716540389397982214123848982627451890343508962319380022910176550320994124364193834971789635969057396697490870202787654988254246442306787505992636694698095995810466500348999186619743386383994121769107247559555436291080666578221505036272812130161198585139100492260311916545160152894818268531557072847582048713017959038773478639534031875507347374545446219566463182752936871653668057325259651823638224552122499673164617394668135146452712705805553924856382210821217433992042014988149)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [164175317381546085392101686828750542863,4090301392622498481252409874460,30506011840789780536712614140745757,51227035617162720323678035697736213915637950429691429122611303,3208861485036234814373688154243,1867711950235644358703497995094570624525056030762893184690567109650552704646682780,3464767862090961103869966219060768149447640577024131531557606479796692,9456550547535028533572275791241056832644192731,17039674998013049738214102396634022754804242908,1911609144309572031850236910045,2228525420996514299914566015457,1911609144309572045040346241507,422944491043827999014441255085795438050702366582687962786632964590,227993064848772070465268282795539031182449158166393974157358207779865121921535]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1091706431023122888649638405751997183372014169642635772607940703142151454409038764110557803031868645730668798527379289957911032905417606406430011088134170497884962772720558387648917582288117166112712020431300624098363845816296749191138383770657248542614515354999811554597497001876984385546558262068038514584737663687747438334168647945110222722314464777086101978078343154289777733711064484473399039648041547420897094102540513069834478920907871994240874247131973612977702524870032396895529414917960096457634031128204974738359039661627292655214621218510607337022293344144736783181585793637946741042637357829046325739029133573880569768413673560075722485043634912057613769412484093647594854874936945024745624485230892292834894264799246967908378397241608058130169735125657091022918780845114317447734725811602839451475635231275786508833751740234463083442880961752204053123393881402317592439816393706637434865843466864543770030651968376513961263935122451539416480649823507128962910375990754676358204654244560033570736776288515957469520359000518483897638458640998191682686201478445673419955269067368021754589422403637424302971642679625892027039750600469693124310031054065921001022646280931791811403474334565899072275534589306102429359076392004656504037114510840718921576794292533454105664214726461871117035548687852450560748370737082028930387011491953175077261671889676889136137739752024710217660073491597505826033410350623445769976357843027211980522498190768277197029486418099111939979709665768505757053037926242851734068841744023070359431798217124137998341204446745752421480881535379551079484029207110902193164226257700411265965644250292265869537269726632802561299186650001547399420901492871063973440979096620912211783258443911500165290698657604194238602728081608088394532074196032404305566214864174074059318630556447129650602856773707611001256459672935989154072444113306877029264497254325295477681088381472533803139210313746382084336373655770524646390503918148599761526094701508697643820849887939355878426445373488092895643539957360981960888772818783035847379909066916858991853303575761361649584072150936718562283687763192920008048992918386114159404028082885045254109791348335158343728845204865107413864756932805135222521016968597065896614052025751644000404729439763921898439887980787329304956480773525070344788293691543423102030669087295068112287153070002222938864931874658251119962342609761754776708443853691755732846805631355370305990403503888965154481232140457243240389787276625227771199813794843912144041192840044607360067872385566667816309410377078645567084183149878849743516273859528745769402386186909380861282433964475155479792209258250189874263092196741107751694777670756745700703746991836961181565323368341215481937298171116968982770323897021265849266831555961177956765593684001183566350880065310395544668044544961)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [411053226980487224038824557,23123185018779166221138430469642869,34156845574283226654767691946826540,33797912333214169733962,3723878398533872664346716019541,1017715208382050300251315152331098527013199878228745104,37634835091749663349652,422945295861604856687058139379987048347617270036974357642145078215,2060165573882382757501375617992,251485055405562098671295433,10883814573794600609773286360042929405946895312,33797822254624552360914,276871759909884328860097491,273244834714931881091111892,20284826335851861729320266833140693,37634654943364911504342,1633553424954927371564205739463043518438361,11330085404003940501245979966423132522254310362,35273525725333334072283,1911606725867474862646596967389,37192960029470452227039,35422018535405181606881,30698553024673011178467,1306843149977881191401150490327657282673638,33945143977044304174055,24420932359207715757531639950384104,307104351286161486278302699,680645826161727554313344410589044968659949,3297028587833334766,3549205980934085615,149553322580747205410577793245922335728,18255981203924762803938946579045361,4594082886394813426,1268725543357091785567996522423371651750900,33649113238778796219381,31436639006588096060408,37340461887071689808889,10036331793789250249767402534272750031285656570,37634745028553745964027,305895129976440694243204092,295004614078322860752018429,11017853186506482794115340852237609648797654014,297430878387744801109089279]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 68422233116893759343414590312286492281109713041919637993066006551607839863270141276108343111211896261767623415446635320645613317503721426484229583134948857386183593560771384291962029788585537329301966913613304000405982143770748948337016538170569329503386555436146784071573279430402063535768396224638171608850755459446067068174026559561870471070027054644847614126248909892770135331632010520323514263044047222119627676913418352131073043709974996320573330918601756014891646268802607004882556549827357565913848942458078996599539606014144783224537744856971225938177835521623291002466689645253915711651060895823593458496607670356391886620756160204931343557667976377554900524723666932902565422939925267364958115369008072783363280392859111721093202533353762441199268518541773904459729166206242448973723285743979541113790594938636031792608131731536786766290802824637119843135483405988609738186292276257523958257161012220193017339353681534657185958198148453162495617958386426711593084547997815169850330499438917006202320170532379374472084721256403816623406586385388771991232125550305293256605203237275510982813341781006129753052400152032437157220960347091767106022428803184768850635916951383442111206538148717809978102747648475048508808569357915552530965879186340751947257744639320447942119953871001508224966253446941614325224890014602065528789794431226272260064207963829075101068243303513647123981974946311471596398501811901172699825255116428347056322033050450293124673755843971986756341100053136726446536581302652885445539415931031937285071164546782003793036302040304277395035456366163750982317026988070526090724182348087347633899653079823389141915243093032560347263939122304479643300989800741561927380032084981425348583150071554352020641535473890056203122626363787752691920235542108709430325965866370376228723606166540935230500779506780066219818786483609876891730930684520153546327427835408008093220802945039004241305085808800757830075785277330906337208184548015768156224602319516379476388832735099763714674282374833907549269766077209882205374938351319967830252474302885118421656663809164364473499578099883699304965051132971888417696122423536726830871780596360228360361906358218743696771379553458152805834351720279561324289740563402604476117880429803727401571495345034848713215135583463586165076080257269104481471308719254642370874904687171287587593738486543680037641048158942615949687002019372046295354483393194404234646389983849800335220440897101111826752715403135095523556637107383308424601057322373635758209831617228151290136277841600242271994586122480604335920264912218799309394859057122172409430072548693900911859797559380434491995077709156326354774909526690438159965529283838296102362930379285743119015527066785060009968047937724806941221731100164313832068066920838237534379000533209079688348463174850208311055404386781888664677091227471373283500272158011720159653952187415765111228320072296260206918337293602931217083302356999311037170784298222528)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [233350725605710460357811200,272040041290279719398939649,272040041236183747312163842,6302334118695614432594135526702717318437215876214263028739,259946208121428378947197960,279289021235282238562311177,233347625940143951204359178,264782796915679820830972939,454574999820965605759785996,251485055405562098671164429,411053227052551430178741264,1881896165367509754192568359953,2931588307957733810748174933010,3525804362961725590651708677139,2486073775323033812326495165460,1881896165367509749794790808598,730412124047082129925326098358237218548097443344030743,3367348035571725408464978877464,1049896472307865294177635114009,82218388432522735642230656206741748819471218908188,2268167311384726566704895466525,3723878398533908750318340185119,3763488853161210071018967538720,20852654580225308662357477175204897,29856964834787577992600490628914210,10142234890053606314054211425573923,10304702164991478743359784409111588,20608176124192823071773857920719909,15091123008167146522075523541244966,769331914656494367736572759398843871944369531470355495,20040932297552012376965537136319528,10304702164991035931339861804751913,85080409535713575534448336886492699690,166172891338591740477356867314714221611,6302367049616239244231657485328648924317673797148512754732,70456386216586847059251190246918003757,80427705813114802182217774076443368494,1328590646215161207247715620122427906006063,28485141944798668987451,37339633152170874707007,276871612173769171545463872,19797493857452180447151076344536136,11285467573406721353475365476360566189934124106,29856974723800044516414816594992203,11285402213269243352505078936650656000633347148,18778588743498439090413139357896324818662628432,6228780320871635359547871370654018314000070547672747613266,28042347963452552649918,308312981777799533271424202,2525699945690716108436011982027,1881890118967272017599482240204,281713808976379604833344720,2228561688623078371256443673809,696982703574088819461061451322748981091538,696982703574088819461061451322750323268819,10304702164991034994558149935930581,10214977356039195496671738782556926000942947542,82218566800364722125892998599497827176137335905495,2139382856949714265776266058969,555404632331022714511782305074832837450972,2228535090779487476296339365085,11330085404004508458283260439921459542709902558,1225138159476254359170486821629845048138976,430393531643407235837730018,19797890041790804217986280237178085,297424236695074984881855720,2476177510334213606610425715946,232139437828081297414200556,1822466577016127052733388954864,673539249153575963006960507054614760133779758599773427,2525695110135119790055116446964,3783299521305050719057461845238,1911606725719918924455430036728,6253288275077244311929733579365350802631377808228171259129,299849025319003227543575802,304677201316954599441964284,2228535090779487476296339299582,3763492480381246611295070231807,15578683297769009288208008463949057,2436525943521749829174854393090,276871169560024181851692291,150218342226820857967099706199779581188,745381921860962354085038796104361769388303735125056773,295005647258153567937764614,37634727007558166060295,32322569069099636366600,31288920806856328879369,275663424097700137112968459,1377612575105357096713441270639397281864974,2139381647728746745968543931664,310730685662932194566348049,2693923155406400904821354142994,297422760703314519340653844,745385575659662616257185166903005708808892870767025430,279289021235262444668558616,280497946928776278099270937,257529684737870812538510618,301050276284162521898818846,233350430349677100989062432,2525699947904541684425098730785,3723878398533368230394339826978,2080055731869835063319260601358853244460470,232513652925739211108857855328364986103277288444556242267175015522427073600952,11285451237194328588788031032222677743257132474,3486193907448908450652113345980,253902021709162212166835645,301049538324314381729177023,3644650234838854613822638235073,19959772941322317524549829649604034,295010370147117773816503748,28383014320886581426213855312591102292857128584267947479175160183277100487,297424236767143569740570056,233349692191672781339008459,2436499347153718307328715693516,2436495720228649482054496198093,11062498208452790201900005015114915295308586450,28383014273161524793609643326936290158828254799072319740174389756381240787,81960142552399369728061392666474417822169448100635028864540116,78947133719413762961420213743334737942440317487292292298350037,79750602741543258099191166873121001802191374681749466902568406,28383014273161524793621617409850964024508580528968425902929306444871376343,28383014273161524793621621794891148356466833947653188879279063431714643416,28383014273161525087881720286777689982738230180597841620439102866225044953,20642761731743139034141628461325249148460830298402415810117459211451633190057590070746,295009779797226828402892252,232513652925739213921661569635956428369948688493569148968003279896314518904286,227304768017763045266857439,27009276309283224034784,308312980876996044913450465,12583345781872285866069952152615802588643587853425139381429440351768419327038546660338958856297966,297423351251339651318586863,2416686261453242200233012403696,19878583880573357099700322149080566,233349840089919732853710327,90989360912648402025737346563633058459978263305725,31732093114755835895294,411052931922660649335397887]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 32360070399672789289362714801576720054904951102105617360714646348921797496455729326865266010993034503823016026420499000080357668418053300559539615963436149343603457129337084008722719519240040298363790010708069070521199411605732377549588753653623548086652529602382089297258865120071210425197873777013872405888118035061030255276601701525891249516909570807721335739274145224170440876098336415868915184280655425678496950926513246379042533516733149557500696288451519234049274997222032600920035827142368482184665484148852344889688293352756075031595012288245921906744481753083716984124446923495079812803019116809257859677142405821734047549107751337761706572709336733779753040243217259173043660682104041336035701986798408911575440788397592343649088011451950407843836687290622197277547160521706177415841921475768998642024708589905528262985358345089376406556160927195889531980703623196838830487437129988240470820572077856697205960654523489554137444544109047589803666156965929211290413649634323298913434163637690760326836490002367256812909825994964572540591116608788667619840017580587398414606170530486977348922067177729770779716771043935096948165829469582324299651462824937398606827850483340824473488033329136407135212658960399912741764046863553153619117101894339679955267449815631115363381978673767032693723197431163854886185599742790861476136735166524411263047376381070775557802495932563630011498710645332378612354971096862606144114542295114614955281471433604898990802423385356681792614124568557283689752864193361169342708307723488239773776347920453620433659530127496606247999949457701532191218856637551389933467798676210207295300696542669074679874055019838617894960433344134626444321686986564176101894628722382697694517391561024277308450125209136227837415251287963517373607309393747423747125375276251880847866620690235821184582130538195525854123121287998395140423846823477602279293762963648903777283186717528666833759564683600562010892335444142529061253240740951412837424114600351786133717069828036008584123712269299806904967550823498577171499591647880781545512546481190159760846319839909283794674979777911628826785992302653421447751506443056428446787865506781697597684741528130633708138307978232510605151614819979368725486421096016565018143435258390247398356369257528052292423961295896145601229139387718210895357913705905666538547125633626003181763387127902898192895032512136221339110160537511057558585293339281501890416395192435624715793362513013122906143466140622908940548710595759018939550475039304415154834328482958681439572928297307208428780896406082604038257688842584805308930407204211593566919202872677666399587643264907047040390759965162980609564745408711755968533044671443191550346847263510977596113161137732547328752560403276844415407955912599992415161838819722705255932467675377321241004659370224808458295984303658538854922707376333878268934547134191301593927219725689204586721744505570719834427568036445990865321590275495858602242513011463158928611941767144154784123521714683835660338852646291131544867923137971614663994627747593892967563799464276281265904709906692222187703798256339089680220931761943997024831058688028317680536623354334459171893006256378171740921031160974364058822950524634609778419361564007124207234072565722861818164360967371938244219087045519802065410736352425377017007335894411523922329191117437667415376990565710838293517271971948510138309978934646905942569348991552711099546576785317846190)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2416724952245188803124070227456,1822468994720084232015351913986,304675872178476213652299270,1252388666025820555633961389769112602418695,5517630535910741024374807926656284642732683022318651973129,5517534754573749259329742948027645673126316900987371658763,31436566948994058133008,17282514680680630446739420717522458,3297028567968914971,706468344373108447582365399590373923082133217232952860,2228560480287986919146734951967,2416730996874286876269943594528,265995560126475717472067105,3763492480381408787072150281762,10259567952083603418530079985179105255759683108,3773381491076774974134491946535,299840169602647393511808554,5517552713505244311595258746276322817432955558534059793967,299841940490078471507975730,3644649027684030510063299108405,5517552715333236520750036192937151495791601925720033074742,4159629665732531758986687290935,85080734143402544896157597950016790074,3525793483219698919139366247996,2297859734160186512993977278013,706468344373102983124938863339769721474283216825884222,1241473706849006494244895249482318752292430,706469440677802297711425148350034297271860831431827023,36749301304219057397328,745385576194891393381705137453958737779758482255912545,297422908529473087269969506,31436548934595548847716,85080734143368687593267697176254226027,688507948923119059395709888694140898600220941918805613,6228816243121226863909629223116287410403103902066188361334,163513299462720768735843074213785771641,4107749086650343035,2228535091960331296396007841404,10036331795783579120316512788700827418294361725,163513299472656933147587751272481693312,15173064852528383440886769256275590,257528799204034895367741066,257528356446190115055902347,302259054529800367040470670,297423793973223808626892432,297422760919513692418055826,31436512846421143690903,17282514685516333725197937416347288,35126762546024131370650,28485141944798668758683,31731696813386354171548,27747164064665387048605,28485069849815329578654,33208012896797813874335,34831578539479455080096,287751354254497071139167905,308310325320560923475386018,259946208121448173377920675,90989004122526561023701682091321577004721300446884,1257898213499882300444222693029,93912587238341597624093354418804183433025932631718,2446402867910741228296811519655,3723877190198438989235613900456,688507950216567741379092715337620070602736824380694185,10385792179652536075982462998847147,769331914656516173723547511640409395624834270274133676,32209664899880449968965264942964401,28383014273161524793561749918013303967685215874579619417379762637014965938,85080896432375420562882314982115385012,85080896432375420562882314983457562293,5640257119770488522738129322565136502858258276836095696566,1536052951888706770760492206129858111537999039561392207480948937615774408475575545531220565687,11107056168630158216990881996407181116167560889,82217630158180671736187580633750671324002119196347,1225150123177352569561741615498728601951933,422945295861604856685764636258138380915912374445009707772064603839,697487416320979299967975538929891748348496756491296449,19797543378680824523145540501348035,11062498208452790201884288093475628087233879748,2466237717670549623838492696262,308311063262366074879844041,5909976334962884961809198399343590919175156362340409679563,2466273990020326973540907392724,48414526118056655889202033517500035248899834638543099314970326,4468072241212071640,301058835699517911549026009,286550102550648480237821658,2476177510334555939558418128603,308312391463996776758845148,2525699947904433569438149091037,37488251812315718524639,110348280337824833009084591246181799307020939501282,29856974740725743986942751649832675,673530480322157942501171947349975697051865718118293220,276871759891869938404859621,10705659090603736264654467602567148508685147878,3723878398533872721526152503016,1911609144309572031849968475883,1290500291202006170275851485723079265099500,5615737199885644124989813279333023836493170421477341273840,45199644709468153932429254230242473357879337696213400641216241,20852783346543937684947298684772082,276871759909884330202275571,11330085404004508408714882655916860814319558388,3464771155511071374786310970866962443243188574869990629083665098776317,90988513282879044184479208800372460772946509176593,20447016290455841378974566117941011,295005647204103772118818580,295005056854223827994550038,5640257123790019444260856473140937815415047755389657030429,276875449258699078823485247,10884026937243897532080031589239174628882161474,2456276161389608552295063920451,1633520203991203478238590009981674600701768,259947093583189105867464521,251482546468226288100482891,1372146124404754448302574346879327861645143,276872350151616307126083419,11240904170040872937658983337847238512256393053,754345309395400682593977508552512076391634971374559077,222469359995307095705198438,217632033277264906562969447,685514793971284244263333972361157228480571333288796013,295006385127916516320354158,166168915966501173867060172761350676336,422945295591840732471100954598912193451766883404842062154778976119,5709682307680071572579706540964966712135360379,11330128928905504656101778119133458512425164677,92815524155781963286791153286590672576829790789514,51628696568437852308059924486882780680482885487842661787148269,422942282288651866305418779256464637724650572989033808589025615859,2416686261896018120989047169012,20365450848792587464519435612758006,5027163122453007289086120890887657082511275399320124465151]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1969821797316978557189205387966165650449779424076653785846050274145182455481448199329902843813069985399221245120620767846489420658579333042152793395903320538872746168189701165607297919084804862843654706015954557990197484950923127960974977444737207598506299882685808905940744753722034310140935706335738645947754754393051574623759422370603174821502850352381928471724974003672235764177654087750918130970047690101975884508447865076529369137517914327102776139711902504070778973781584376532716692151018588523657947932017744443582124272059156685212676837177840667910450788039655012245434876143593012462922387451393261764580125672871926902939312774851759320875740192636537104782953367094738119948390609201281395232457155346997613470740000600917308543128902407685534252671545162100606584059182774306038527901954634767383603935839771476611438687626164146586054687619703884124573875694543043663799632346584496140707361759408202421866616317117809394952163557126770158982138014614999601581767625910640728367653616134584976968322945567811486854567059324453097461754111157402732360102529944264089041366679320019978054602319558741916751248515946378164566147922361591831555584198181934788198491482746500664159912391572461124509699019179911005375776213849122718021368869441284779321796183336374206279358123871397970112983995845775586702732565391980588365797822853036447999821961438409880800974925553835128784956974626424835640711306465799684461118529419398015416058554695843703397270742688509525298250539312979238434647781500636056061624226545238935485601551384814359560122448747738088038311792237714813013413644511235134946605716454657184933815764180215755323659974954762798151489914481138822748297194651281019836307733346745633013433142245127521839911027041351917334929918299042300112953039039562101427616148238688336696502735675145576058941163595740423643139551527580201351558497961694119975332048472344117843409907247800175077553700009429919289367494918616654322762516755738901056277766584300746520988124577768447660844375009630622825967083755818912451763102106688464927356850370312628803603139401888816956148491131990572245365706281006237866954270716846763805899136719989462725242159476980948065058359317100167988485319765361326682655465664950151250300839345583150529587586322790438685380708302071448779358234004434697228324019513398196480182507470371952005024433873276991169351286635251951678820139421508593039332027147832556047835732256956495337789777155707417673161331031637436631218879076163201812436353491904045506794631222701050136035903083893150930579573134583783048783936323276895526609938763945474583070680102480645082760181774250392656985293555521222886775906529286449235344923541860061137131018811188908250627947770910843707717875850059511988662572249893123805739935378837090215215335220631149582235969847178944310363636985683656057227229342454578284866032820447705864906404108801813764240569463996452602284781197058657119697964173620273748651677168326328243140061156338999316998943338866055984018973493802553120563874210871022148719336560954454220556613699648167051482181531896138879340135511890958834166652581938076151721411815710120847645826591610587063839390945878561491305115945995902314462590256821510682337741168864027620924350217441437577974750795890421641815991776668500177106149583565724835992346622942954671742391471976829069650027760800231818081139390729540335618401924140341915172734028363904683447014355543262906)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [730413587199137949695776607716603658574201374459437391,166172485660683059953377648982088294736,6130727542827520839838272266254655230582824254919480582484,6302331124076886148292331737261161264879378465089737630038,5787388677103567646073153790348237860998025006984327733607,1808415545037732023396593376762597114858809234830335730138083291434775247385436523,15416493386689754300513593473180038,210374344090879685070070151,307095494705145344212083114,5517630547237690978576569410723162984609722177151871623666,273244834823031467629715955,422945697031986936461962428065989964790325906700219669310214152700,92083167639916046869114090634640902762252012528127]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 808375159293363432829026641961837090223389417230600869390562271918694183177332191673867312884409447805292457030141422275231754803926751244340806419168486371001659329825477926822640243295652172065282243476640703621312227233430761906024408105190620445679275336348577917977250823578532882783524087752610878988326045394910933440768142593541375405980217949943775584911018122194596958893647710644309276729058472552691811085781453963666151441105510349639157201806033169032232117620192239052538833325887340449274869989787604142551357247735662698743831999144290578042229656519431504937963704339860974538565064004322086092782395329121801338449326002287445779586680702242741402543793636689029886471008717572596855877093955567265834206215420785383188479130950950986202215717415945097552503000004204592840875877454997824260972429934446844806314626050932839773035773174140234882414754283661504035480512513247294308642491226437374235155839874503644558505045698403507020628018934740323251416212993526325345941437212355610558848701398262260358822773023708994103324972876193881043167570882530381619481486046940710481917952202103154286601973990355409809484433286673044623554958147612210935835110513768446590143246618259076120995101351881525759802655749272305088291742563122105635706492733333419893091838818757359260376940437694891969624864796678552133635629495465658277192851002520787794452699875221201914517741477520023737883799790959470230388673282430475313226560704381896484888411966228512461038729224936488365356726762803345386355499794284443814947545091998959733700994720243237856364059326040407135720077920979777479852999906244644419061974858303243286660152314581773067463964452175075656065466212005555303113611702945782476532722165688634311061265435560341445863321478588164571770970694184252957526443610405283923230511310741112364862464409746685175681598982517179987826599460437689316725525544666022253719413753165089530934941492240447812332365917076646326639145294703080043476719842742526869729281632750609508811761862522860882166334114012272254386984260986921334966031460938615499373381458590670823272796807368991314429558904805072418698808956187236355653924296336483993271611356769751339806430773750369355229727680361759685195089103384039741953097544427537850684038058795403532125033301535329783124432956817400068999109809170933406590870707896726092007065813738680951054208329227859605325638780836791812752432708717669399708015972201384556281950004445316243516859438769678307777517504290579555260051765283418919651005372405589092995132202467629700477426152333344036520942579216159429102023601313115433840129675986526631367378163070962693916282013167029401138275826544287599703320418867197446334294474007657382912929031348331132058529152550069878819743876061132146718291699972844160836274751965027262273875937708539382360296178109268851509479969331733809531549451963517)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [11240621049794439315077403641923938325198447104,232138551825811649395597825,2971262836539134610507590672898,46204986355093587807903248875112089379977448941966815926035005,5709671412662073895343855719628955127978795585,6302295190865809459942656398254504351458491705836688024134,35273525725333334172231,257528946796050266359767625,257528946796050267701944906,2525695110135119783458046681677,301050276302181319259103825,257528356446190116398080611,16414731525204788681678625205547361487772099179,232140471296223759107629688,8609122229326007457482697016486310136326070905,90621442989683987989170993815226463706465856561803,256321348637542010306765452,6106198640188461064372234255878385441931294328064916988581,2228543553112470649139099869911,6302367041941125192562449511019610100250869529287913808632,51628402230519879087816944078675259387469544788439114007356333,2416730996874286876269943759790,3464748113022234465663372456286355048632706204990901284895358245053421,1328590646377420485286150239290585586639856,299841055046362931838886897,1904776276840427816528948265482679218792234214070418384057392600542149496594670584,1904776276840427816528948191919896812917730284237689850575552598842994751462876154,555521227466677923569388473090733245291523160460446843141727500741624978597779954624508914788558964171775]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1090557015568608789531064180641799781170776575958281136262266612164263333388535133402069362269237624153667258239998180749857744412286110802832900108531765630997285238695481506159673423806900439117279008953233105687509290349905993323062149193438339921925633162747086031083866553997872480529208298086349544395038810964951782818405193993459760607360748976985000302370970793971565019500341785849523093097581418234937899595279946828303693777904854365079549371503845717118718537270948213413030489604401355599818234871696685920537855480102525691899405154602537025136272355390022190033292243859524676022624508868775473150379818095280625239362262899438842561443088365381271966309382708219505018510967233557088955850842207961692078963032749022520448323003111667004644520202646871563856694080441740069077115063914107858046287604588225348725289722587901584959725734025240255835162380675242813226600025060584142834441910977038156688440893412005795300742367306361483290939068280561712158661607154496896186809392537481775068867334433125235858055657449040379122988446976594507840101562388141064064183938940928819560325931392214136985631179696715402959253559953999590389413725641475355935638735845941314861619028467642383661269260885372364213595955859847185845558140357614461142024646427326645614058168614827122896615528431369609612813695444046356496617488245484837987086584130014943938291582078468469339687877896993158258458004507396152691530497388181087791852422196626252141878007191277453118383496342101484554047039187234906354298885819562063413206636006970905402615895686237062352135955279182186945396971607964120880586711693288709812844607589840412945482305088662512301195727721886380186433847598453167473108325976605678506733240243913313773469259309486069667192385697711588692854126331617497021731698654777654063590991866336657135309298919634244355017486406666724584903936925192456895644344957328912239038643808891006909212005467283082719239876991798209236071661899941498432253780561862452421637360294616247183652364465001418648627241585607662569141184461485901882230097115098470463843796971191543723629434391860750704386201284133441824559773340849104109268500294202881741971476055285396987704180039254546761112611299801606732473090744044044486644300166087874728447473772884713941761679639108582748314432506237155120720645670264630490071855120268602866588540954738419483984780376535695725185066779818176421747163067374625896071720285065419359127429414573517842172299916759553975848306922550426763173581999031818291474451206399262039074439871916554808707582286288837266077395004552374974335161761021477531346564544306483971097308876264051099846755340359955955956498887181052690664624821972104254263138005770176941818450693101069251102758255470018977792481169156495095578631382943394465153568821956527504820667826051633161305355611868623979097080436952952688005754816983474118040365273804044450273249927630752)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [5517621559733238407717882814554073396124320594216158372952,1050918240884522394712243288145301529109593,5517561694068411658684246631433003267517817166138357228659,3424308193021680181394929166311690552642080442064201132148690060452984,1050916246799129896155710023237747646833843,232513652925739211109348289821499097288774291693329165337675693762733450339508,305894243776030252389770425,11285402211275157960006519894700629612773909690,19797929612346304102956218670294205,24339961177118580614634365438305470,5709682303027043301730011855023843929941484739,10036386253591656281595556796825896328585946314,93911516530302307902515931261869678830219321845045,299841939787457569163846966,20447154954256502023191889649476920,1881881656486462648809960187193,2456291878458515397782695322938,2416691097156358493951907243327,37339579102378276300097,2505822780870565797273079391560,2139403409131369572242070611273,304685908126004227818005834,302259497341767516307957067,304676756397074096346539340,11374741344233143026665970424520516869722547535,10304702164991035066639934303806800,24339961226686310160317237124539729,24340010744287881575528233358894419,232139436386788674066752852,20528274684314352480884928457844054,29856974723799011120373950611498327,3763492480381246631096749008216,6302373028252010236572815973346855439266581295462079178085,297423793973223811311674727,276877220794718876200478058,297423793991242609478182251,6253273309300433376648604135798281535250976202211527894392,2545513031538676159904008873341,31731822944967077963135,93181167353759396686332587235093038931644767675819,682509578330104428239849082738856552568939546359932345,769334106551909769835147916924331208675065936112690664,5709671415984738177134914958935709228513502702,276871612317917347922945520,2476164204180808097878546818545,308310325320554328553399795,11240904201946239534567874542024647284098213366,37931099981980276631032,168167626293144642125332160143993218553,3525789855851890149130914539003,422945898365246840035863400956003277904113368055972781565683574268,20852842742269378079185020095047166,308310325320459768405534207]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1361723002827485649041061679235935466120002561931712467587543688800276668046296378179107988982755678642531070425731376589398532801867529137700642346280227953197037849422730664297829496117890950784534073506203339613659031563849341081146021600147755990009412068020463763306721301568255227892767851035087997715891830011011121500244031612249641666230428512887387710807302588102886243659477108032640176446394190645638701592515151327868967723779897677883472285756308305569054716355184280333853560296081230428355984203316631487658491380951118003161834224210621732517284222982284769492342773261814640917473300050827936155044655312595489325787906485564480955891900674986987124626905641037938084508700538185876530358470981781083461560868798898375748094922426840145919996953719547876058940235699977745963792894228142825683204427077534999591715239716048431328313194430946274969893028144939963366882917004045205365153465550191689350565402983992499290065461419190066933837518882197518807903975896092953569568704795320855905862028375396769818676657462259065978662241179121718043380699214176944985401100482331176576678164816668379721909936767010674819365666253423814611290933511720694792493163841738256501582911029398940602016702259790334639896619622475161937886974674529065843066421041868395943574456518686416762330520058371911146941577820803847545379412809392373004817292705285640839200205799215306197604969386767700380442156696560747086495251686778724593230373609262365811224286644906773352876162281035786430243059433711341398632911795524149430324467845127762370473664026328940133410086963846337644446034481358526559382847993536538258411620213932430525961360914779807799808499571741028403264702764567558480082373790429398373491081056336139487895738982328249314162639395328891632289168192259327695368345454670182791781644340549455162058291544940313472002807251535416762764170977608721982191092371927760391905639263174023029549004791581426349665967516505161693285301097337259281987275647554207483387783282253853486740632302205768384036612110639019996207180327821187673502837867026176168796735851880704175293050915712466250711152959185841560473456652825334152846427292332831793467886323662734250137360102519118477353617369922565441844034398197637216808752023201713756165986886396921886406428968261441855934141857869632461201339717621019803758595817668868682826670975019145958495930433049155345657315634635676741363486390907286080746149168651232646393983915761576129481267277587609242031322036297610423906736882556670431588641703949017651657166823639790008822888100689904421858948693813188391009034685788049316984955531608107386025840987410939307552371929023876193748614046853326763660168825775523386072205294313887828300916806562845044375573617149002793494561196377049197242765410522595543225295911106050575387282677165708268528789673078473800356235113007098239638459611724308291717230574049140680930268688139289114424782758598488650578588855196003700047756911372369816563103545816001939495139977143498109836857525523684043279429)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [6302385000873244834489531978862747066229034362599677798038,769334106551909769835147916875966944658704287904212694,6130712575587691740324837739562237545864679085403620910808,2357267558304716979222925649626,31140950614475461437147,232135009168210983774365404,31073919316944844212372974356309725,28383014273161524793573722539604724685979385445861517249025707930235840222,51629137927164218106270344564683795100249674669946824909825761,308304569089632041884657378,696982703249649497591336151901919766652643,279289906697023172663289573,279290349526967332749223654,2287946543324916370087401498348,47410435177383281168843001728276002300977748572019208163567351,3723878399419406447471489754872,2495990595001978371718526412538,3464767863898962613989548777500865054250419897580452355450412562261766,259947536305046874896705287,51026168403548042069821551954069134752065447339854453662164744,903974209010588070967430214778590519933714138139240208,2228525421439308221873092339473,279290349400862145136535315,276872497725597485986129686,257527913670269359289575191,257528208872184745869027096,11285402213269243342599137081325526605652174617,92816461081100220736602829895634927973297193428763,11285402211275157960006522255883871047596517148,295006385127916516319831837,15659872394787220599585210668099358,226096285172231957805475615,305892915628477941418534688,19960000754931576289883107172820773,1388518230497209830032462206716756895016742,15659872394787220599561012016981805,11285402211275076810553812580274687547098670894,2525623776427347999349089085232,10036424371198277496879358652368487506928871225,232516635356497536197381380063438150924795435067589764443660359037980077107006,51628966287656698547849750780170244201532314729693562469787469,51628966287656698547882424533778378660579297445648851583018911,422939870851667649296045515500800026955241511313805693186653202341,5787388677104459692213983769973301635514892574992400787375,232516855902263899672252593304639128923833828673609946338838739107048510629859,49017226087098724074158917135962449600660204193112834398889967,416361670228352227389638228474495571999875140968310232873178900471,1047159841963155736189527086581582768962513561430551530172537796635795686174733216531748923388,1852894181758213219670191478196039024211493808178471515576197960188027392734406655]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 32662631662691758690260842923108911295122511355053053460654133315853467196078749116914483475563463936809333006686711472998043869390304211607973501947768829479897122897286099267219123995275268840640001572114486213077085394996026574286080304246761089823626182732219657630827880345656282266140828783435406863685557698452732133629000633278558115308761375437386476584431816279135164534260174671075922366632280683238543528680755363241712869301097513104699937288972468643964564726695632728238702969208234466797216883103495521253240516165529024829302464551040297007606401298271521937455696838852445593733305118924994661505142331766179814725614850826854018313985639553186130817366411443205123639891137437436011161264180476340353477816416171144530022123760423757852345382672217701262759840296300281210952103796015162608083096569829420595551053558058498472623948935182246299155579531523347596283174199123891792081436743093399582102041167406758534036814868085363112324408710277619474240186178691956152034412001064410751765549938479073779903153783362244166918132694271064888158969139210675905015774902777641982876419286200375320864193293477321122181758991879663814256508752931914227328753333347125163954126533220070472949500407952668479237989358471007133289201969535532021213812737777102252463623509761781089684568208437437212090653878556976827320952539491772563806748149741996045997236245404496966212620457965864007025725053231228080260245919735641505589929477044895347505180328037435038741157229421909606692134855524290320583877073717031097763988069834535235835570497559415054345090114745234356781176335729251150119350754092990161139155068550579878657672294142066839678963171067679010768234978882023283188670351861467099138653896242035693163729774372877232484146573297886861414147738986214792303727411534997020098575069278881324508124524598263693212823728058452742063212743674456902796532815778910357395205812973739685954076571978612304809559351701615595471926317144856651599333746061261871997937432536901803563460293135305098020512904811303707864893303727841877767477473460410456874178492395155052537162167554575829276582063664281958810304060092725612494596836412036794146142144603293176133673667371886732992912084020799027903305553537171222266307111791655927136813841036029256493147800733831986884704892994907215906731312068211546804282000792523440918887566496579584951406544542496881912494838065311305827750016443612140650038030983009799632013517695182600682562490999291169505305371984315568221867414814830090500711101711701741912490331706146753801696815989167832065340728062837996694836377109568614250255882488186745378732769111278973992269242797977879399750892459330738613925169553972986944325382094757296942018396430993992905927696167693425984768768773900312847157393212133537362029002826656449797601602398482184970131985440902987080821679435661036913267572556972091924849768285791848036441195002575340734154850196621946103827322773479902277)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [51628402233513034708734022812588325533082632997128294093465692,276871021986040802896423012,15659872394787220599589610325223542,10304702164991034832428563350661259,37634745028553745442966,257528208872237526721669271,2426592200504716304403579644132,304677644146900954252749189,304677644146914148392282502,30107896884559181425031,37192960029470448069000,304684728561435147316406665,290170534095339431124183434,275659882268902548737272203,34535439787401395218828,275661653156333624854227341,34535655960183509002638,304677201370999989695064463,166172485690399667443894345171471870353,166172891338591740477356867312026036626,167502525477800362327216208232658151827,9735180998723542248436421737441528540306564292205745416600,37192960029468032149913,34535493830598265842074,2486073775323033812324343785883,51629064436231061607306901778485461361875946547761906503821726,35422018535405177448865,2519868375456926151628616755532867327692972448535451148695978907647904442145712546,51629064436231061607148992812166964771537261538837822983416227,304677201316954595143362980,34978377824552023927205,34977837320018503051686,2495990595001978371716375030183,15416493386689754300491601089571240,6302385000874538343050577872379751461271210566543855233449,3464767863898962613989548777500865053925812208609171734465511985424810,84046380641670866867565028727293904850264228768174,15659694097567212688447393966238133,51628402218548719577972713238733672477749945776738643494218173,6302382007717891580787727344681316865420242499467345832400,295009336624980509334481363,20528215254728510756178784722495959,418006371341171224186072314367779815319537596476029724002002545113,422939870851658654117727925280759299640577295522799960197303511514,10004900213915938687507493897423565461798021787206015691227,9612581355454271139767757058473086310791624571927013534172,9735180998723542248436424820645111045481123701701701708253,9539021569492708474566556401169871469977925094062200629726,10004900213915938687507494221981738037185159197675507067359,9637101284108125361501490935465663833116661808351442545120,422939870851658654117906353023077483557341074670763636843077577185,51628402203571613051502240358288773040206482642018004086729186,422939870851658654117906418366598313378353139073836768044480637411,422939870851658658502723578911687284450795401983438983941034256868,5351972353300253657898443716676857205896454647052604493524491714046437,3464723422016787694526580532886230880988651676432691538981693056756198,22888972638379138272412005158213646881848559373041870165711182277676356607225543404008,3464723422016787736440622354089564507589593435034319946354590498073066,422939870851658654117192652945498458514628966497979610708647750124,18335842422225085762419830330600462619165417028302535950003415663201516864480196733421,34535439787402737396206,419651875996572143747517953375465152052909769517453403946309036530,6253255344520612290654522239140925290854365753271685622262,934074452705768923380801848602318304494847028802072693327340578479064005073013008988538195171881423645183]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 3724523319357424564520013098660649886400708532343265578317429019847823570536301173966921052670187498788429114543847943036666015585662786859526295890851630231795346110310983517198909932331296834014947527630396736925045669101922542215113201622528424208040554682460899086626254283115146940760048192146723341936171400006692034790688625589249244961804099585604586422446787259345778357978486908881550903801560699575594688566980713760297167181856303270041958828544032538589975588182349979295293779902247463131167231010080519143050511255487263181689096488749776431113864495547261898601110907109347653407124918021594134773704986910427076410860225242136511739033334834195976939259890368057013516105905512135559420798752872389668597846893216416706633968450425498015271692619731019462359553204616849694478644189081210902209503049358094487981215360311524001584975818107943820536351292743637864899138137863590115312261478243356154447363782242945556091355732068015446209502933701255253135593704517594293298755174229411949008251635866479220294005531145867136701129223311622099370679362857639651954137255707574218251194832695542306982929927946473396606065788234676231326064833560120414568521176461302733001639902766498710063227587520380213162416391788393322114829572930789800663384230941793230284200403759375232638469988287315640397506904737998834584404218580456814649605785862212319638806176044122213211412839719366347218223990852716218727329747662300225428711343271861264170490109098533758342059041283599230779944846148720668535173599859838220962414860039670850137675861662092937724830732379591033517771072816771117921217796556317442469035993726799224137483608778424164886399771704890555357639009569812471974324676056539703608506901156082192561618420933418819426601217781028079247794226739427456858576779661114424135436374243104579445838646474460358399420034406405204175113678482797688677624157740776574029682739448748559756172956939090445038563080983875273731247698265302052780114184342904226408036866799948090435725518783767977824002223233149387641218432812290528952503401098467033094067418029945566529065567836851704062545762546611357394080842506452498308220367531036522979857792338134212697872099516839261832997666223164133736098620759022946487703134850800795943945869696134070743397026155406848278160229020777049705657401204470459176078586776902517150287681657257059993369765068647226711868673479813299919321853485254723794322851537244415513856612182799663788617456922849878266941420198304845773966479846396930478210809005309453208277590939172901608253260932342359585573377449904889395220996420417072347254936588969955085946235944055047957830987574327578215254656357728098196681722565705318482512987714111030497138334296758499412132309335602511964886546332337194708577651892239716126061517020854110988793024302306084651244317740279113086377287152462805101814500843029256151373184066986690928336884879180568886702611324886199179574439661232329034736720815812922193924961386608522899171174425088631868311939266234469828353892273821433858680447086117017062476595903391464825616884301272560472090506906392311459649933516441329370727975400)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [232139438260319105475586619,304677641894839427003230780,769323143594773152973635956268373276907648769873324976,8263985279492288944412408591377231724032574734909487328177,307104350277216626987248562,1225144806265369429898250000270487480576948,3464723422016787694532427610007455580688089623932974708867795040086965,3289483770087164183834092643305428195440387903462337996196749992438710,82218076205756402844740063724128510949984205974474,588069079395411783856680324378734598073291,6302367041941125312341844938948629850682121222718105758669,2129510768263911259776335064014,24339891873029890508270741239016400,28383014273161524793621621795381786534223632746720076803652583832626834385,6302376021407185067972832366702872236417004552930861165522,1252388665782302894626055899320336701336531,1252388665782302894626055647118757568588756,1252388665782302894627089079118051021564885,1252388665782302894626055971377930739264470,30256281531265033841625,32322316867520503622618,37339579102378276826075,33797732176031713471452,31879811257309774588893,34093060229597429738462,31436548934596890373087,302267762221753456221334496,276876482852898336198142945,308303683645916501410687970,284125610047548080298372067,280504588657459513487666148,2416692306967874087298039131109,673530480232954957718959730101700940918375316431743974,2416739454484507192292116966375,2505867515848834523959157992424,20528215268028023045654385540901866,51026168376607815452401404897372316545278798708626306067213291,696982703006230871793214337769265763068909,82219191395462828214836175270197947140425199004655,6302295190865943280749396740102710016781780723440922045425,1225159427773253735702398384180603226041339,85873257563110584488473704962182914176842410372092,6057095906886188719956577489821861747636478018754900012031]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 30352805095548452612777522820682174209694168484434298568296620894206430317265824063273287746469827188251253450455352421527670091804222759008405415622414241059218478722784696139148094834216851581970236263162494636188207064020274868675666978718940779558128709002920610282530756343068807867844687401371759750005017261491462493105023657691447473869210288019807919342603287316886053549556934589684116029683001780039805233311545442956785114305636774976313862395873734798951159692897941427313840015242662571027751799529093656330391108403185932321042322940742122482324573510656436735469113709637922952280810022441093991904287733491884538380386609039323794366356045829721276580736222376868398928881163254281235160365274288983818633618029742272896884741379870458066050536016401474659680314710207326034647973220127712571725009271834744964597939402070378318719083189589164715440949716369677902941468371373347410372117887805188133931389119214659453510046819222066158475626558147407034171028694351959084680892349139203420358722513670464361497816386821739456670187646233065960874659809223080347119115319633827508038603990099555709091493008711526080141197789754992623596869888680484233687944609543400034503141801856462839993879903531401653040925034022296383979181310832346743612070922184352896323229446662239365653753503404427873382459285093620518307418485191855542333480691408082124718762132366509150182945378995892201625112291046732424864908621474206076020394569257558434581839915555350499137499722392275113816687966659453760774324809242878748358798579798453593292483117118618211195217339525156294693865255537686912545964601335538367063481105506082505252432744543180304413643212888528148928252438040545354741137340847989556042402769641571950660113816214404131118816430378582486946742477501331557781641884247677397720136779988207803564428688561898246276704491941465236919226236485277280640083528957436317515635586277666959566927302693886055837593064157855054759851230167895683075618930112841263972844626959033535363435076434638055274135894803942023104137626318299636788593268883778293661917726097428560174189746493423304730540521318655716429745883904899296803824971005912663092118402403271594829418288304396906603049904807859901865105510324282295335465841775090712230990943143012302221217288210311512945735433578237794756630738077233620342277156186394261422241592288393708776522023470089901470303591563932633873790026610816183447084200043357111180894682443490104541718952047677086484986881783763440526195093315186223736277472754183194461473376505193398068501939494526625150465032110086455683582767450290280787070980686198664328274767846984150069330300020734889973681118026769761507580914282724031409832498561324088889753628571470184099540162504796711749207605842091611014699956240954102364444487649988743495239016943012134793689845135343682684396247343208725732300620299438485412918714817397698009128822798089297579872991583364852983228656348365650080965274900154430944954078049719159917)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2129490217410944005755097623638,769323143416252839893700665517037995905718512503401615,84046380570896122313394246763572777513707906935954,3783299521305122719464814521492,19311171596153290128352622249684127,769324972166845244374216926387657947734850980063128738,36454819997761696738472,422944290961308968287428223613183590677237261510364291817232313519,2223440627009396691343672309544381507745486968201264806322394632514641127591718065,6302307178834060238564297085585899563263409178843282320565,17525873885363507408488817056033974,769331915280915244595003897287754508006630243211062456,90257762475105952023812793043581174842659654216891,6302295190866790763518101948548308080110925230711078038716,93912497991788045185644544862401139044644136332478,6302295201828365330166538332840755561347699943638974770367,298638475717465376836857025,422939871587340347663048276354092893597812213138481689358559521988,20203548144637706665039233495870666,422939871660986939879824915404443913300415650672188201137723059403,272037975254912675455839437,769326433668504356007074061703984065800360389721894094,422943688359446579598081068950546710340455122089633426049216720086,6302379018949095147249519249871123964607234742823301328090,3644650234838872560057064107231,5517561693337616200412784926274508863896927493862417116388,28383014283040178137323281418572848387290934671056167005105469156110544102,28383081742150835252422543793083805601634875813082775888227732815923293416,272037975092747905303882988,18580588895314337353836856132775149,6302295194155258715834288225600204254642435436599988628724,232516414514100995055398545504260371490636269505981975434931560930623764737276,3464723422016787694532427610007455580444740322770411795949224796368128,167502200899823163720375942702526016769,310727586555653718391401730,6302367044866180495159251951089719688354647087647416036612,25680894418056071523590,277154422952948692408208216586257214729,6302367044866002029287362958269813832530982242283745619211,422939871710029795823517752551973442747940915524485149493474274573,310731275904600392032988430,51628868207940256253981493077901877901438371560669947070688527,32470161148235592412433,1904773562742386080608431747821808507001505741647218620091633601244287778721541400,673535961176305374737461562327492545102443178526125341,3464762923367749332390710890948281429446591529187663492415319960366369,297423793991242603572079906,769331914522689919143400674647325006418945964390657315,422939871611908169360316330371395371048838888440176774521430125860,35273525723131891068197,46773628239746975147495272513370930925567630060838,769324972166861586567811104035857363590753596759518503,6302295201828588359397925323563678471339485459415542181166,6302295201828142208363061093083165756152919346677858348336,345595399331888682242381141801573115009290781241531770862901345713627150822723,422944090093963630656356396476567515676553149298485376578663394628,20041249238009428816297507058789701,15416493386689754228425211498802502,302259940063625287484910920,10973240783144736665870225714674087766984666442,3723878398533314187198811385163,422939871587337353776810426746875196048039549554254710794011716941,20852813060728853204875530807029070,422944692793914713426377426766346118733850155472735527331603328336,310727143239333998057499986,6302295190866255534738319134706814840149547551768336837971,2292225108767660804200202050021423756127576,301056770294751575146147165,6302382007717891580787725154171176150725553670965013949808,2297877872327701888645745257841,6302382017584900906273649949706336009649385457948495359346,51628500409010448485267874482786052850631805018857524282961270,189495756799241047296220657147118889214916375884421973398111697852929398833223693071035781,6302295201828142311812888564424728640457556514483251096966,6302295201828588359397925323563678471339485459415542181258,769323143416220170125342312281157683192489115745267083,2109704938332592719011907382668,301055736844671911948758417,6032575979328237686097939775368612444068126641285833371027,6302295202558893027028512389757371497954885747541533437332,51628524928943486799685759036990613225833716704395268304317845,6302367041941259127718688512476141587366440537557100834225,6302295190865943264413849691552178469763852335070653099444,85080896432379053391773967959612075459,51628990828549131888011296833025063617376638890455470254763511,232516745757454455008853796705961428098192443022108585252655320117777139674618,70159839948195132304768467095801612270462769212927]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1421286066252830760451370025555116533090860061200812588814052506406238919110932562959271296985500959037070570881717289936424078975898825846900993532419184263545866730351904477499822667355988005451602920729505768441518915503906773621474205773474674089121134509498193277906598018901811450346439085260414590657148174400209278158093900077703322438810257187259168471728424182960399963464918121519096279753128397743348855848475793893600693739139954420915069895489275959955952757474751269248687729942474187670789607648988506954740797744288673096328970783780096324422385176911597364462292525196767359842871106124980053645571468228110220575586965964858300575564581042181316551328824128720563596775163096179017125233500832133286008541381485020377264334133576687973248410491110671218111813044120260283329833646917790315202052470295338101609675618172370568843693780271859872992025508974003736196764159387275845060564577096199473882994365008476129893896084547659917885221963191151857406907724270265322542993201141082288534003952143558786118268281618676149394190742486024868020795235320711956193081419760286626609060629410638114594069439527786466763707278315304451712084545768002727757073851098920001225631100556136539208745219160623427136779181092025542037499738736242355841744624879929797763222661848643944932110598126408350414726049459766128067370748936066018001987052088878662862999858548807535664318109496832594407180418772191582468635826060281580797597755281310462718851767208198361721538873566617595913498971491299473043232004734785004767546743886571747188947173569969028908297690664521257151232619240426202350935987123601990850736362023289268326793032712090703013289536597890476655954682161690198654234141572646054574258057425873491176117076180968554904117984943333481382342758146254360421915121989956220303115456897323724855239714032425708165107608583019528185625641983541637355479028866222448165450748801798804244120045732525893572580403153668411075337232115073234613514329427635430417454962804799710474472200512650646009794812545277254687116998067823897014639839165596606765059610132519075742284942222805647526916373575584694316663631808166827240814428948534402618236350817767477682928067472382654438620931093488191065327759730647678809824396559328452861356662708792980495040422096311352388080255477351432323609438949014125527371906342269684095549451329307653734754851862700922440859776209363089759304732281956509525822036133945967292710630003635574384356382754487417739755438211624163985964815435488867749021455728993413281021567410890585573587017005291772106693155841776835997042020006507875689177489768631783547825963103815699594513046415021628138724509506126676471462648053521410496977615665524771146484699983924641709707917838008579935960561552302420851418147386159426059082169394656197889054415000652740968721976959400114614064394541804522190486213608018858019265160545406684490305575748799192158087500845321521393836107465914375490235418934597311032482304904004781076246414198210909195389648008589286540154099145212134205777159775077728494491670475851974813608687100180292767664913825662142557534067631990290695394108778074072807967439553143305921640822591182031399710176799268874139123309944864556301943625)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [769331914299453773480283833518230230144000069974535815,33832327020623619624570008632209088,85080896432389933723465926091082084036,28383378341059498166601762425071782205802213617497336641536016645213826765,422940675350628560864251536603091335786567031307724412701081775831,422939871268599234460527484702010147715720080876856991475821358813,6302322144612521537895761818714914842882911182102836719326,3033324785242434631534128240637561041978034658205003329424145715212006,169491823686779487982210296282384609014,28383014274812454434406895749494246325496067653037192351097121608135782139,51628402203580749622480855728644122785308550472141421591572220,7675506991799787622802806416155095502697538321486940385021,769323143416231061820513814822545377524495369697668862,275661653156300639505395455,11240621053782447811093171328805146005700259584,5517561693337616200412784277207681313808407995599227072261,51629088887298140941977096679873787545960812659103541509402374,11330079956162999776768272655785987982208151303,37192905966452840247048,10661030374958865351724485726157545501307318025,299847992139194518105272074,6302376029812692919456741548778299862087934680172615085836,1301389324103612021080046775673659449814797,34979134528229899415310,6302376029812692761547775230281709523402925756089094680335,20528215253519584936564141585772304,51025923162342711692334983368585907863423006259252622150741777,4129911850349087022102288150290,310731275904600392032988947,1328616569487384284585354351132468401581850,232516414473661075054697120706689889530911276359417456200414727321649289277212,93912854803699921290539315698413458359479725633315,422941277952386177057909585736033018081794036422364787705700593454,489629125502706849054994223,10661008594893540417985450260826959277721268016,3464769506993014777115484005937447900833022400358434698320046728326961,2436495720376259437045661642550,422939871268599234460527604496025623136077440653477643011367022394,24340010744287881575528233089511227,29856974740725743968921741038104406,22717140643576434645281518821977944,35129945582641330625428053954244505,6302367041942418766469011050154587973572624038301572968401,310730685608728460675264466,6302367043404500223175075764559952734963995915356661002231,696981373372537377202736574239068621418495]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 100590684518598311225355851727707357183474590207717184640290102781995569610859929589220814902930610398382298153354910319926778618629645097957258522283821663231037633166486915644133168994164129322768516918999905996497010628672273784205461111672013889689382027618648028881675158158040876347825939714720036472857823261015089616561018430174744215103782439629102234044199377809265450340496410911491295821991538144642765105891766391414785303561604448229165613557864124244739335492050294597966022921775053347684575368975780023601519577652884771731123599006520419701792730232599431998438515558585242957609557139818491175440198883156702200455886491745277920322818092360300077804402092696089909989974577295911651393738261717187733157676210561479778956528600448649202369557769393551691496611045742448408073110321919146820404207934757684347673091720905615252471198005778820608567902782623397983031512308398573067638214873665465949698157712366141083305050073402883571341152978976119140951941516053423452593163837913490540693340502638466094297067750702529754994250554230076438267067920146572482975323133304851156599300680689977312105287476131224038277619951227257224466068862462344550785295755433030325976283643156926835418521085066088491461516211764861282997535405127457033956164702361708608608033308484892567193119519601515036742641944377037114211294670062353335811546411367339635380349628556664501488052755152557731843004968004243321066406631945563987212081052929580036063441806712218345318166691669533359152980625933354715269653832838390811255680022803975148202308841115527164508151862183333202128927124228539193478834349777689477016148365501165912129895034235205257496532553659956864466795481930842638749886622422283364524428403849392209255028472363093219655910042215484165930712711499126258619377733181294681094301541080908014484535782317653320889706528247022552171906720459392069366636724294428546965614362415356875288197734860718889192058882572805034883229817937127076208946550246689570184140673723895558919200400964195208794330658153544059782478521014919923511623173029496379588635370337417900567214582662928032629481596068745332350516520698102205316675867395070446105160962316859976199850412510022077239694561185795324231466494648027084120598256788896457216846651862860565351573069508644772377846506494210159503380636165177555638908128471683207443956305866643719065494958618026987564874862196446392790925799967335758545864608771765807406970264264646214487304248997858869218416227853426386881744797641814256860683659907550927861372756139534744622182762913387494162416098163270428889343520413679920206591009961072943561625338896241591340577453197594174490124835642246620971403212557484416276383071677699847295919425877078843817791650476318257345798644919730622006533956187585596752669978730088614116596753248895283343169702721377233434280424996437779058063309196496878299464403751703663669552453527010053491380736554368050047542290313874596619957168477346455682426806938619922041569353835430553471860)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [499305107032317927720136852,93912587194757540707913662391141183886499767038127,769333010425681756370295423545320577216689640469082288,6302295190866790725400495084062963367907706105812340355249,422944090093993564402186067078334523891422217328381691523169693875,5517561693337616200412784277207681313807164988906322440372,232513652925739212716458021480322129444722756990827138421807968913703660597430,93912810202209523985607011773728376709413908426937,769334106552062220323861521769663008647821212945133926,232138551970034604643987815,51629137942134745600310219474778823763760566007348287916388815,51629137966079987355903963357158085269269669914269734413447639,15603949495577304449962555974211816639661071130857793795872699664120661484093727224319]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 50565831171387765863350384252247431464912218251681460416638507326810905021345471486230150130464323813007851672352731341252555802560599213000732712362877810244357524890771485807024481047930801567259014381681181429006848930634213385873596741403598769338216173764995223860025584072925817319324502225675932729806102566691230918064126240971689742289730895103178835354822659213871097486553286655259002408081990451956050534912272443361123554866998977416769923067953044375719127873819696457003789194889622401550355735075114035002732340069700559430520759577238969313946274607845687736585432311793289977287314506736904246899962054754465098261918728389187942646305851139468900994190710686085239110238310522051788125038943272215594193270553149887799563221425391118117697289210633171755369107374859544486843324525566835188442313441628855790577690172069208684952638872629190828743113134386794060399977250656278736925332905632673132261605095032415294598982763834123512532722253060610303076902032671090930733596004382224781745768396109566098528732718657559601320331473059712020850717359444119266718861535519570716469811514866197739344706515311087871185210929762979554178011671874298843548048053864341891428577282622955733044053292784284923937153302381791825259711107447375282882901681200659972586951276404855572762880103666896601853558073664152850178640380783305064900944404849610007322093654044200386067443307332016755882853859681916663440289652787411045591152097881966898481656599044138020600558955985344704355481381357476860625227765221469009319672956241441525337454689647108037383330007191224408118446828987037470513976205577217432021301187773896382957650859867807486805395087662715966666546096224878122274507950822821968806940793574687356849734606885093012958895331291819102165080614636205028994167404404335566207272849377440898277989231073274999705618748358895801488300162006670904462494321025023880966493038835420741945667303039021479282467007489256369172994330015528599688741049832545409165442167978592475422327971553045185549206087318903182838731176482770614745619318409850785602780474960074136570689496640807906350522122184201485364918899711529372467107491378083692943026529038848324079023027861453730225515010932543452105613216961221765301426858842244185492205348372695815942285456727093080722588606724759098632311044054402673443852510489313719387005224362876726385755564587143356472752609774409874550556420615726612658516143762185046509499599924229295790973031886177561160279386828214680238572387780864612717128404141211863224057581980995870784547788813494707924641277778563356080856821064886878822541164396904836954572816041068003218945563030061209436138281658625487211670778312883537498771102961435859776012191885713142754650175335951878116391233977045486290031084064925700134051924880769485595351721457516600759970074294153193587326)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [93911516552096330121534216916336801785931488997939,93911516579318919475209293993406770380472945914420,302259202175839142352335418,688507949190733462247738864879384262390303035886285394,25680462072491843957392,769323143416290951517010770353700324773716372017296040,93912765600719126924360728702291831412690896466601,51628402230519879400114489143711284542317934099335513019167402,51628402254467679987857371600322558309512502299372422404420267,310727143023156802864427705,28383014287976490721277159938187055803953929024559170710050390362273493726,93911516579318919475149872871521072127277787951843,190000304572773994387594964564059259905046388868617583017552350009929801570348031712080613,93911516530312277112781482978595571495913342808807,769323144977419338666860026143277828957053781789291240,6302295202193517585026020979943437249946007655845943227113,93911516530300313087263757760459256882902757978858,422942483155919371300348638711732430530834995688353858448597627627,422940675350697412937895239425153737182018778713601501994440110828,51628549448869583338366939985538169351979643738179781270614765,6302295194520812542021627086224240399363148027581325816558,51628402293386372731365710352048426565036392442116635418866416,3464764571885340042427050761022019493526245030274200462328126885507827,232516193590786759270640489281951597820876223956748060735210341058219258852085,2228535091959916952034807558904,33797732176027418014457,33797822252425529307898,20852773417626734439146794780340987,51628500409012275496119009302617546305887010008522263234523900,31436639010990706176765,51629088887297775566567763954144236624752633588348627526267646,51628402254467679987857358972413209437567889668117982725714688,2505866306923014909316021269249,82218076183969024737380557641493532817586155598594,3464723423222653469359371632216339275084177807365679116856531683816195,34156845569445014745286324091761412,696982702843971594964000974377687752782598,769332645050294218331398888802224801810881358529999623,93912497991776744556883030273672559632352824701705,93911516584763437345944309408820764099381237297931,769323143862425652827953623854187832496634091751256844,10661030374958865351702720781759857075546632973,259947536287028077535212302,10385831793732464303963423733232400,51628500409008621474340503785098309222860011530960996588761873,769323143416220153509992364975754786562827723429819154,769323143416220153509992672018735337838158439536046867,769323143416220153509992691830611669682701354620859156,93911516530300310571789345734944391438125660812053,93911516530300310571462522310132563515060265726742,769323143416220144201420982764606255679451658193449751,93911516530300310571462522310132563515060265988888,769323143416220153509992672013899634559699922837222169,76737593908557651332631697593186760462173150587088569342276378,51628402230519878864853048236497167372265625262875690180457243,628634369298904279716918866689369415283756271438177938227659191068,2238262014431773164357889444653376784566090945837711907959401326074403913583866653,51628402203571613676026572363699532672987691436765948498850590,628634369298904279716918866689369009378072670823814269848494453535,42186938395005942656540666723824843140782566069522921247912761927395848992,10127499857185209796185467148041640485878416421256959013665,28383391781533289345973788575712798625511328729763324133016767997181604679,51629088887297775566567763954144236624752633588348627526267721,422944090093963630290891784163048231540534700493095898741692347211,422939870949822202662838571171369406581674294462124333415420310355,6302307178834283256915951957322949720457334852151518606164,3464764568872306653600041379989068451736114718039721640501208301876058,3464764571885462654058288639732131316693263695439444207218093317862235,310730685608790033327338332,28383378301561763723094207347837275624264145547552077656428539178614961039,6302295190866746162021721089364241869932428000363025445820,28383014284686486261752321901564478631452480831509293119995863458328261612,51628402203580383979310116837281089394468246886156534385914866,7798470970288118590356193543200948356789940202930986167023345260803435726073664586990480739019225740354696191]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 3950013345164149727414418475323332586475558704050159824660397966380276732055160389744024017939217312701714084752590728388462796803181370525671114421751658925488964069475664755088129882786739019166366705479267379119947646525845818932231133451823655839089877276449014318222329732307863296980356190643110633358906953483817216758504358951096915972114881198230017787916342995002983521168056289688274103688707227825010307566881531888682346923033259778182276167284584086250138934351562604447393165494143471031184707390491202803991660442289226989964332937133331403146286386032219972732957866524979924106486182795900604964593831306677234003022809605996498280463769041411052598069261379001212050458303391399114465289948185153133364877810701988393738909488486112983308193939251287370090131269198144265945414744379844645693905733494829192956757320494336858712292139046858847811162400921280835137868565339431815965122820937257974176381924759951441642660571407218613834479839518136630987725325588091806328161301169081251379239941072017955828689033856273676999782731193362255868127000985198394227903590155394227190680949952063248527172636228693991618576996266945037735954884010676710240688735404559584201324995645246236923420839707448869648803796179042728552859187229955103222211850086849168574423219890251580989959139209791680481293852019041227821125996809829007555979930453145452331690774353263407127378151183837021486548013170321545156214489729973756735736520907766470158969967900960461226637367668490906737501662713270275186215086521389883798158209385375407922382590012853663714061725550495582601076814405604425574957688204499333285913793365472696739579159642210070757794968778927400955507251572415508227003631940394863959498242065155737236775416545565809277032050141375760754741785244873403697390113365067699211472927112565327917926978983038968270292683712512578014874062785250404646074207307049823352998998830694083818469849301667752939945453748207420114644125314995164368908970107325632665842707340972868117928053436552695954660018954399159047850562963793815527064392084060421786548548976833167926839522258918410919881129824063570125640597149590649181954364637714797356016747557135182000534330486959096818174425929236011550949619564794205889910900530024026143121607934495252174388937855231717927634884524721422564336775383246244065874126493418238781772406771558446723277475625377855603988050294070072958583040217955170748974022227391058134448519668786962569717403564972608641207564550740691180127410160546193467805158176850427282950276849945539809852856274880188577180589205792863712888223561021270768703073267954188210773450651946063261263480920839896232651798470588701450737440294127932520626779923883670102238303885426325210211851853203016508633065678248915383026330201199182045277297870755469085649046894712043181959945471118420916677875696654732162859404821254329215062404595824073578873477299286308540507266059999538683750258883417546618869648401508836213463733717396919971175424123226977120614042947065987449149950877536632224207257480307721684062879010979654782866002167585266015576495350250022478071861449220464887620948412920487101661377997919749620)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [769323143416350841213913374076928600687405686722573352,28383270461772885360023860768619557519176065120604510924694452515912987693,769323143817780588340995784933884891747970708281406811,10884048715315380511765446646790961817621050717,57052602866385020457160952318964398747980460507010779222029664,6302295194155258715827642085492524239785679935675680339389,769323144754460905289077822597006572929948161200272836,6302295194155258715821658287881566942526459392079543842272,93912720999234713579892820556092250300018074760676,51628402230519879400011024694326073698999257756737568125138424,1556464591423861347126229054947564822823429436845299968067463789511055100563096440088105203199]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 42991848293203504327206461278737330158441922647378899579359553745266508114034161228809205867271463351615959654840476491712403395812063775610582257367303184658409835216602127219815859747217777115112684383624287344508669274487680673843142569528648362442210757266220714178538130400453198616313681743923806386780383099387076591625999995431736254898875295720932656647397505431656109263788169383993528283334164056167602628228578476500511395283969403626667837143865172461808607868374519050642534558317956038371900057261709415073826716241161429715872477282637353481468144412696851067177915425728482824188193079229330071644809993270626123184590233317034422819272119055489692263991277217846353407062093464097159181092053347473165690979633083595569797371096442322400681193271992940325532077492700081570453569814477754248732393953588156431376425228671959612722513919439714129869945705767681097860384422132296463550510228089532310050246317630942617433337802795112622877630423185397874501989443024492966240225723164068806250676569095804964481263648365434406931368970077146649762444574738939026952121249445346585764565749767009727788163397053661604494226125024085642755733803554777757767397439467207452322575394687782628961351297407411160079647272517927634173354920855534392742384099611422901474501169660935585348707279067252951764346875709713542930565334728395290468818415197931683811820965394594700752443551161136325516853080965192878310468660837797099768684002801822426720997355737710454673881487088853051182707683538887845757227301663472641146627153340032223404923326113927275034682424811223703471079885926046613607244880136913087539587759075786787928377171679694026412610568431238405556314565628768296177246627179703850085510058109338144647289249202036173555365404934672678122217792453348135245653166571066240335095400807615232305294414333785587401020860400795101188578287352843727090302514258183198669466771372865574806483777136032415582878985868509608956321765957923087840730458818647458866865901540925995509381313238470884976355716927410926501452014840400586677864767777352383219043644407165202244204543091063135362475553626900774243133307182360330753613952445829052700548836014088251594508431885815951659026362421649808321092787743993861639420727890057633001248078007156999002954397262012044553093902090845004514927245810057322737003878291022664563168843249149707316716510102496631846096013138144801019431710917656116743347339953470726247440275981935654465130149655705621123465307495755022640166469706575662554053494025250532985250355057946709183535596380389694280423515116342711109458967027020723009460744564059654954095100846756841747379308012908136812565958222027640819428704068889472320426714526863339083266423582027540419758359094724193560608781202796561723605494774822608963462285452312473308499732332156755731564949842804017738381881147015918989672260438765)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [11463808176186391537485411253792770739468679012,37193103907136902575974,2228525421439308221874971653993,11463808170202674759110486016828586689278424945,51628402224533934158186761858514474270257767412929623111939989,769323143728577616189208222554125071962145019088779202,11463938866547551108306493092554841033087563715,11463938866547551108306493092554841033087563716,6302376021407497294739829778211166635888360476282364803062,45199865409780683988702177448638304805358384634294963283605499,6302376021408523129010319932985997627653731849151076808703]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 53494901427738222949689121359690548078942437030855918827281577174261584515020608455850261992171012837911868282769571644418314118121368354157366068861885615594043386620901241103425281432888911451132001411415306015636358522767085367017360477522391058962151946093644692885042816031870431628179132325778593822300735669002304768666032617935547057261697051629455193569651915864313889781949445861976623603582851683234929362222803697683754713757402399284996435559126529257999546737098082841326235728282797153579978467611459390130274604718086378067295437879725074246834073369212876804200619435422624581713207573916430686331769804246065997588487315392748460838768830246441182848314758430208348111067947018304596851132430276013802185933598173157802741526143925755786771359652815159203116065332012879251411485729522076604449095517861110337390076319840251965603242149356303590762773035793455419498755024353490411039173932100713658280136601454938473808468768855084497568254249962086950659555961349905550198379809011990483630339935041347429330951787096166719031548014897695345957507219582159149623390007125288331409491956044384242165532934796195271020799608005297410092341352535908257053751280955069849684242952611564730048785507504210224228100721921032023148264860120472309270037262595064482517146222412847717760881083904869402481182507770927114061916658032606548826752097587500127133980872467193227739122426444171065257625631216613789781047753339687444781877232878436266983150795731465650117012933227606703558418643141630203701909906670336046023724942850050379707230782205394402263517789010595352843954678079569753021932353431152474079390828003341161773391395101097981606192394880757404192076282654599222647259959139246478897414347534508018152512101012441177793973827465187081273699261280929858009366638709515396296717474902767227703639893460680868572385243956474310748647903951875213350277562225008966718117146578123806909844735907370912214072760475945113395676274140987879378539443013010485841284468637655423748265377692555222580608413383568793944278880376037789988099247844293227808664961847470255333717944488959755051476770957913547837673862436795785726737328154897804866389523080535164758640504694835899255780553424012655464272695728832835293629967880583809081170748877549051905543000813656810948787386036733082598878575804870067995592628340693842924037273129531648083549485877719400044057616907626412445024800502917032114054405377182007423874072418288416365985737147087387207365642753392253845661022381245098700467854030686094120244093153229682252826989864484655540027996003416623323172552078279133949141856651179232266605751138663685887281546985953703619068140535394889886658376229347374418622095196344151954645711361028557734698757646781476213927973514633960883741252090790339269054997095867559805486550252458017078594662656786254738197983907421909819262534160022765180761218243034479126020913148)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1399390645776693680457212363334485344696593]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 274 s20 14336 (Replay.Compact.unpack 274 14336 617851428590071135526916624041898508304046034392094027612103648537007449775772185085637998418225249338866232493644576858602440764785723834386406674132258038488677316601945566606626381760880650636511655287427458538613981709844488343054366957699952559552675071207169287187944078450898191772204256848580158566457846104860412059392036898551298551298548826174121918676331290788357758183994202143912335105778262838128310214834187619781509544923158374528388131969671963822751016632974784020539623108537616356641568650144325463419129011520858195532104004386828366249950561352558684246894937934691671490502617406033218246626699105435953819126744171260927734195729021662360760870777859287000290287561625517298341953400508120665603714013071035988323557076331966176495835892259812755424875824555059437654696152266580955664501198702258656236033994464496128165759191681441424980130373848460657257497016231834482005206612206769460642457233880995661680785264309386540295267316788881331448890267414190717926123516797181466533647323654071964132402046401081382010590135770217928761853675168545227639713296855691974278744027746721093208949521831176181005686269280763191321013548095174586299949319597913467581325261141127021421080627901044873086753977243620345174678015296618062081772095120040180830742929777656359310901247463538019266575699506357466395027570381071835961669566072766695887555157598727914941961412681274675209776485156477076367782125864805260381118200676839707976908400657101502677698028912346805002597751522991447786484308572529915780504)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284181455509571128116843779289271754066769184027153966500413440 := by
  have h := step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))) 14609
  rw [show get s21 14609 = 231584178528552284181455509571128116843779289271754066769184027153966500413440 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have bit5 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 32 = false := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (231584178528552284181455509571128116843779289271754066769184027153966500413440 : Nat).testBit i → i=29 ∨ i=45 ∨ i=52 ∨ i=58 ∨ i=64 ∨ i=113 ∨ i=156 ∨ i=183 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284181455509571128116843779289271754066769184027153966500413440 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284181455509571128116843779289271754066769184027153966500413440 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284181455509571128116843779289271754066769184027153966500413440 : Nat).testBit i.val → i.val=29 ∨ i.val=45 ∨ i.val=52 ∨ i.val=58 ∨ i.val=64 ∨ i.val=113 ∨ i.val=156 ∨ i.val=183 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
