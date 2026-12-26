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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (leaf 58638879653990817760051331) (.fork (leaf 37934023614467) (leaf 37935634227203))) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 7231862348606289805445))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 22541666230281)))) (.fork (.fork (leaf 40134926082057) (.fork (leaf 84122371432581) (leaf 110511187370117))) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657))))) (.fork (.fork (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 6198790635083801870468))) (.fork (leaf 7379382255801213173892) (.fork (leaf 7379454313395251101828) (leaf 41232558546947)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 24740152582149))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 81000833945388945089052676) (.fork (leaf 7527046286980976582794) (leaf 7527046286980775231620))) (.fork (leaf 96217938927759) (.fork (leaf 7600842263877932630150) (leaf 44532435656717)))) (.fork (.fork (leaf 7674566190327676371080) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (leaf 7674638256168252833928) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179))))) (.fork (.fork (.fork (leaf 85222151577731) (.fork (leaf 116008477155459) (leaf 85222285795459))) (.fork (leaf 116008611373187) (.fork (leaf 116008879808643) (leaf 7748434236364146507923)))) (.fork (.fork (leaf 1220629) (.fork (leaf 46730922074131) (leaf 46730922074117))) (.fork (leaf 99516071190675) (.fork (leaf 117108257235091) (leaf 117110136283283))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 117110136283269) (.fork (leaf 6641530511650192507012) (leaf 7822122132367603810436)))) (.fork (.fork (leaf 7822230220957885309074) (.fork (leaf 7822230220957885309060) (leaf 47830433718291))) (.fork (leaf 87421443301523) (.fork (leaf 100615582834835) (leaf 118207768879251))))) (.fork (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 118209782161559))) (.fork (leaf 100615985488019) (.fork (leaf 118209782145171) (leaf 118209782210711)))) (.fork (.fork (leaf 7895918115861830975622) (.fork (leaf 1253401) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 84122774184073) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7969822186296669536392) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))) (.fork (leaf 85232590957989897477251082) (.fork (leaf 102815008776339) (leaf 120407194820755)))) (.fork (.fork (leaf 120409073901723) (.fork (leaf 8043492070650799079562) (leaf 8043618171440365453450))) (.fork (leaf 1302559) (.fork (leaf 52229017165851) (leaf 88521357615255))))) (.fork (.fork (.fork (leaf 105014166282395) (.fork (leaf 88521357582479) (leaf 87421577519247))) (.fork (leaf 122606218076311) (.fork (leaf 122608365592727) (leaf 7010483411371519295630)))) (.fork (.fork (leaf 8191075032088930599054) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))) (.fork (leaf 8191210140627843072142) (.fork (leaf 8191210140077751713934) (leaf 1318945))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 53330676293663))) (.fork (leaf 35736342700049) (.fork (leaf 106113677910169) (leaf 123705863954585)))) (.fork (.fork (leaf 123705863954577) (.fork (leaf 123708011454623) (leaf 21442960056323))) (.fork (leaf 91820295217283) (.fork (leaf 94019318472835) (leaf 94019452690563))))) (.fork (.fork (.fork (leaf 98417499201667) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 99517145063587) (leaf 125905424130211))) (.fork (.fork (leaf 125906229436579) (leaf 99517145063557)) (.fork (leaf 125906229469349) (leaf 125905424130181))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125906229436549) (.fork (leaf 8412490009117514285188) (leaf 1368103))) (.fork (leaf 100616656707747) (.fork (leaf 100617059377319) (leaf 127005875314855)))) (.fork (.fork (leaf 100617059360931) (.fork (leaf 127005875298467) (leaf 127005875364007))) (.fork (leaf 8486285992611741450374) (.fork (leaf 1384489) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177))) (.fork (leaf 128104447402149) (.fork (leaf 101716168335497) (leaf 128105521160359)))) (.fork (.fork (leaf 6789194545579406164104) (.fork (leaf 8560118009301034123428) (leaf 8560118005452542083208))) (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (leaf 25841543503907))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 102816082649251) (.fork (leaf 129204361715875) (leaf 129205167055019))) (.fork (leaf 129205167022243) (.fork (leaf 8633859947400709554314) (leaf 8633913991695816810634)))) (.fork (.fork (leaf 8633913990596238000266) (.fork (leaf 1417261) (leaf 90673421238059478307651620))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 1433647))))) (.fork (.fork (.fork (leaf 97318524510375) (.fork (leaf 131403384971431) (leaf 131403384971407))) (.fork (leaf 7010555477762724118670) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)))) (.fork (.fork (leaf 8781505959233624260750) (.fork (leaf 35737416622125) (leaf 62125695688749))) (.fork (.fork (leaf 35737416622121) (leaf 26941189333009)) (.fork (leaf 62126769446959) (leaf 35737416605737))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62125695672361) (.fork (leaf 62126769446957) (leaf 62126769446953))) (.fork (leaf 62125695639569) (.fork (leaf 62126769446929) (leaf 97318524526737)))) (.fork (.fork (leaf 106114751783081) (.fork (leaf 132503030849705) (leaf 132503030849681))) (.fork (leaf 132504104607913) (.fork (leaf 132503030800529) (leaf 8855301943827497320616))))) (.fork (.fork (.fork (leaf 8855301943827363070096) (.fork (leaf 133602945179827) (leaf 133603213615283))) (.fork (leaf 133602810945699) (.fork (leaf 133602810945683) (leaf 133603213631667)))) (.fork (.fork (leaf 133602945163427) (.fork (leaf 133602945163411) (leaf 133603213598883))) (.fork (leaf 133603213598867) (.fork (leaf 103916265447589) (leaf 103916265447573))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101716973625493) (.fork (leaf 103915996881045) (leaf 134702859460757))) (.fork (leaf 6936804533563976614036) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)))) (.fork (.fork (leaf 9002839869819446395028) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268))) (.fork (leaf 101717107859607) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))))) (.fork (.fork (.fork (leaf 9076653869361651925142) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))) (.fork (leaf 9076653868811560468630) (.fork (leaf 1515577) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 66524279021593))) (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 101717107974297) (leaf 136901614297269))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106115288719513) (.fork (leaf 101717107875993) (leaf 136901614297257))) (.fork (leaf 136901614297241) (.fork (leaf 101716973658265) (leaf 136901614280873)))) (.fork (.fork (leaf 136901614280857) (.fork (leaf 136901614182553) (leaf 9150449853405299277976))) (.fork (leaf 105016045559963) (.fork (leaf 138001528627387) (leaf 7010609527555859234970))))) (.fork (.fork (.fork (leaf 9224227824150620029098) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))) (.fork (leaf 9224218816401005428890) (.fork (leaf 9224227823600260169882) (leaf 1548349)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 106115557187765) (leaf 103916399665325))) (.fork (leaf 139100906021045) (.fork (leaf 9298023808194401632412) (leaf 9298010295745849426076))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298023808193998979228) (.fork (leaf 1564735) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691405495)))) (.fork (.fork (leaf 106115691405487) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 106115691307167) (.fork (leaf 105015911309487) (leaf 105015911309471))))) (.fork (.fork (.fork (leaf 140200551866551) (.fork (leaf 140200551866527) (leaf 105015642808479))) (.fork (leaf 140200551833775) (.fork (leaf 140200551833759) (leaf 140200551768223)))) (.fork (.fork (leaf 9371810785588751483038) (.fork (leaf 1581121) (leaf 96718788228421268288241712))) (.fork (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)) (.fork (leaf 96718788228420168508112928) (leaf 141300197728441))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141300197728433) (.fork (leaf 141300197728417) (leaf 7121298999747529801888))) (.fork (leaf 1613893) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125908377182341))))) (.fork (.fork (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236))) (.fork (leaf 70) (.fork (leaf 198) (leaf 6912811079)))) (.fork (.fork (leaf 807167736395659413314345648134) (.fork (leaf 15503794375) (leaf 13490512007))) (.fork (leaf 15503909063) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 44535120453701) (.fork (leaf 48933703852103) (leaf 57730333745223))) (.fork (leaf 114912455614661) (.fork (leaf 119310502125765) (leaf 128106595147973)))) (.fork (.fork (leaf 110514274869385) (.fork (leaf 128107132035271) (leaf 128107668906183))) (.fork (leaf 119310502125705) (.fork (leaf 128106595147913) (leaf 8560262142083443753096))))) (.fork (.fork (.fork (leaf 74) (.fork (leaf 202) (leaf 7181279307))) (.fork (leaf 817072465783336024931681452042) (.fork (leaf 14698520779) (leaf 15772262603)))) (.fork (.fork (leaf 13758980235) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 51132727140427) (leaf 59929625469003))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114912724082885) (.fork (leaf 130306155323595) (leaf 121509793849541))) (.fork (leaf 130305886871749) (.fork (leaf 130305886871693) (leaf 8707854109071898083468)))) (.fork (.fork (leaf 44535523139655) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (leaf 1712209) (.fork (leaf 62127843385361) (leaf 101553310987325458780586000))))) (.fork (.fork (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132506252353737))) (.fork (leaf 123709085524113) (.fork (leaf 132506252353681) (leaf 133605092925651)))) (.fork (.fork (leaf 133605361361107) (.fork (leaf 133604958691475) (leaf 133605092909203))) (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 1744981) (leaf 102762974726248130400632852))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 117112149942421) (leaf 119311307415701))) (.fork (leaf 121510330671253) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)))) (.fork (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))) (.fork (leaf 9003002018649834291348) (.fork (leaf 52232775721031) (leaf 103367511432038939215151126))))) (.fork (.fork (.fork (leaf 119311441649815) (.fork (leaf 122609976631495) (leaf 118211661586583))) (.fork (leaf 122609976533143) (.fork (leaf 135804116066455) (leaf 9076798002144061571222)))) (.fork (.fork (leaf 1777753) (.fork (leaf 66526426882073) (leaf 66526426865737))) (.fork (.fork (leaf 66526426865689) (leaf 123709622509781)) (.fork (leaf 136903762043093) (leaf 119311441764505))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043033))) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337)))) (.fork (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136904298930377))) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345))))) (.fork (.fork (.fork (leaf 52233044189259) (.fork (leaf 121510733373595) (leaf 122610245066955))) (.fork (leaf 122610245001371) (.fork (leaf 120410684874907) (leaf 9224371956933029675162)))) (.fork (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 123709890978005))) (.fork (leaf 139103322218715) (.fork (leaf 123709890928845) (leaf 139103322218709))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103322218701) (.fork (leaf 139103053717709) (leaf 9298154428528259072156))) (.fork (leaf 105784551419033653416149022) (.fork (leaf 123710025195679) (leaf 123710025162911)))) (.fork (.fork (leaf 140202833862815) (.fork (leaf 1843297) (leaf 53332690051161))) (.fork (leaf 141302345490653) (.fork (leaf 123710025212065) (leaf 141302345490649))))) (.fork (.fork (.fork (leaf 141302345490641) (.fork (leaf 141302345490593) (leaf 141302345474265))) (.fork (leaf 141302345474257) (.fork (leaf 141302345474209) (leaf 141302345441489)))) (.fork (.fork (leaf 141302345441441) (.fork (leaf 141302345375905) (leaf 8302034753247350751392))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133606166782115) (.fork (leaf 8634112179769926238370) (leaf 1876069))) (.fork (leaf 107598678076773038304280612) (.fork (leaf 130307497681061) (leaf 125909316706469)))) (.fork (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))) (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))))) (.fork (.fork (.fork (leaf 61029942616135) (.fork (leaf 61029808136231) (leaf 131407277777095))) (.fork (leaf 135805324288199) (.fork (leaf 128108608413863) (leaf 131407143526599)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 135805726941383) (leaf 131407143297191))) (.fork (leaf 9076870068535266394278) (.fork (leaf 1908841) (leaf 66528037642341))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129454227497) (.fork (leaf 66527500738601) (leaf 66528037642313))) (.fork (leaf 66528037642281) (.fork (leaf 132506789404901) (leaf 136904835916005)))) (.fork (.fork (leaf 128108608659625) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136904835899593))))) (.fork (.fork (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 132506789159081))) (.fork (leaf 136904835670185) (.fork (leaf 9150666052579048063144) (leaf 9150666052579047833768)))) (.fork (.fork (leaf 9150666052578913616040) (.fork (leaf 61030211084363) (leaf 131407546245323))) (.fork (.fork (leaf 138004616011979) (leaf 130307900137643)) (.fork (leaf 131407411962059) (leaf 131407411765419))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 129207851638955) (.fork (leaf 138004481532075) (leaf 1941613))) (.fork (leaf 68727060930661) (.fork (leaf 62129722662957) (leaf 68727060930605)))) (.fork (.fork (leaf 68726792429613) (.fork (leaf 132507057873125) (leaf 139104127639781))) (.fork (leaf 132507057823949) (.fork (leaf 139104127590605) (leaf 9298240007368016167084))))) (.fork (.fork (.fork (leaf 9298240007368015970476) (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292))) (.fork (leaf 1957999) (.fork (leaf 62129856897071) (leaf 69826572574767)))) (.fork (.fork (leaf 69826438324271) (.fork (leaf 110621361574202983892762670) (leaf 140203773485287))) (.fork (leaf 140203773485231) (.fork (leaf 140203773452463) (leaf 9372026984762366017742))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855513644349823500462) (.fork (leaf 9372026984762365821102) (leaf 9372022478413690945710))) (.fork (leaf 1974385) (.fork (leaf 111225898279995991999184944) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 141303419347177) (.fork (leaf 141303419347153) (leaf 141303419347121))) (.fork (leaf 8892402629997261095088) (.fork (leaf 114) (leaf 242))))) (.fork (.fork (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 8255365235))) (.fork (leaf 7986896995) (.fork (leaf 7986896979) (leaf 8255332451)))) (.fork (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731)))) (.fork (.fork (leaf 16846315699) (.fork (leaf 16309313747) (leaf 16309313715))) (.fork (leaf 16309182643) (.fork (leaf 75566940623010503428030642) (leaf 68727597867123))))) (.fork (.fork (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 68727329415269))) (.fork (leaf 68727329415253) (.fork (leaf 136905641320677) (leaf 136905641320661)))) (.fork (.fork (leaf 136905641320629) (.fork (leaf 139104664576229) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 69827109511283))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528440377447) (.fork (leaf 66528440377431) (leaf 69826975260759))) (.fork (leaf 136905775538407) (.fork (leaf 136905775538391) (leaf 136905775538359)))) (.fork (.fork (leaf 140204310421735) (.fork (leaf 140204310421719) (leaf 140204310421687))) (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 2039929))))) (.fork (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 141303956300009) (leaf 141303956185305)))) (.fork (.fork (leaf 141303956185273) (.fork (leaf 9187586568371679461560) (leaf 2056315))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 139105067229419))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139105067229371) (.fork (leaf 140204578857195) (leaf 140204578857179))) (.fork (leaf 140204578857147) (.fork (leaf 138005018665147) (leaf 138005018534075)))) (.fork (.fork (leaf 9372081034554964132026) (.fork (leaf 2072701) (leaf 114852675792889672658419772))) (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 141304224768237) (.fork (leaf 141304224768189) (leaf 141304224719037))) (.fork (leaf 141304224653533) (.fork (leaf 141304224653501) (leaf 141304224522429)))) (.fork (.fork (leaf 9335178535360133824700) (.fork (leaf 2089087) (leaf 115457138711704186634747966))) (.fork (leaf 115457138711704186634616894) (.fork (leaf 141304358985967) (leaf 141304358887647))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9408965512754617893054) (.fork (leaf 2105473) (leaf 70927023841401))) (.fork (leaf 70927023841393) (.fork (leaf 70927023841345) (leaf 70927023808625)))) (.fork (.fork (leaf 70927023808577) (.fork (leaf 70927023743041) (leaf 70926889590897))) (.fork (leaf 70926889590849) (.fork (leaf 70926889525313) (leaf 70926621089857))))) (.fork (.fork (.fork (leaf 141304359002337) (.fork (leaf 141304358969569) (leaf 141304358969537))) (.fork (leaf 141304358904033) (.fork (leaf 141304358772929) (leaf 141304224751841)))) (.fork (.fork (leaf 141304224686305) (.fork (leaf 141303956250849) (leaf 141303956250817))) (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 9482770506747171700928) (leaf 3187075))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3219847) (.fork (leaf 3252619) (leaf 3326211))) (.fork (leaf 3350935) (.fork (leaf 3416479) (leaf 3449251)))) (.fork (.fork (leaf 3482023) (.fork (leaf 3547567) (leaf 3178765))) (.fork (leaf 3391763) (.fork (leaf 3522841) (leaf 3277083))))) (.fork (.fork (.fork (leaf 3408169) (.fork (leaf 3424553) (leaf 3457321))) (.fork (leaf 3391789) (.fork (leaf 3457325) (leaf 3375425)))) (.fork (.fork (leaf 3408193) (.fork (leaf 3440961) (leaf 3473729))) (.fork (leaf 3522881) (.fork (leaf 3547567) (leaf 3178821))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3195205) (.fork (leaf 3211591) (leaf 3227975))) (.fork (leaf 3293511) (.fork (leaf 3162443) (leaf 3195211)))) (.fork (.fork (leaf 3260747) (.fork (leaf 3293515) (leaf 3342667))) (.fork (leaf 3178833) (.fork (leaf 3244369) (leaf 3391829))))) (.fork (.fork (.fork (leaf 3424597) (.fork (leaf 3490135) (leaf 3211615))) (.fork (leaf 3244383) (.fork (leaf 3318163) (leaf 3514795)))) (.fork (.fork (leaf 3391845) (.fork (leaf 3424613) (leaf 3457381))) (.fork (.fork (leaf 3211631) (leaf 3285391)) (.fork (leaf 3309935) (leaf 3375473))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408241) (.fork (leaf 3441009) (leaf 3457393))) (.fork (leaf 3482023) (.fork (leaf 3408249) (leaf 3424633)))) (.fork (.fork (leaf 3449251) (.fork (leaf 3473785) (leaf 3506553))) (.fork (leaf 3539321) (.fork (leaf 3187075) (leaf 3219847))))) (.fork (.fork (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021))) (.fork (leaf 3473789) (.fork (leaf 3539325) (leaf 3359103)))) (.fork (.fork (leaf 3383707) (.fork (leaf 3539327) (leaf 67))) (.fork (leaf 195) (.fork (leaf 90119) (leaf 10201653272))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 10469212167) (.fork (leaf 10470088732) (leaf 11275395112))) (.fork (leaf 11678048302) (.fork (leaf 12080701492) (leaf 12483354682)))) (.fork (.fork (leaf 14228185172) (.fork (leaf 15301927012) (leaf 16644104312))) (.fork (leaf 16912539772) (.fork (leaf 17046757502) (leaf 10201686040))))) (.fork (.fork (.fork (leaf 10469212171) (.fork (leaf 10470121500) (leaf 11275427880))) (.fork (leaf 11678081070) (.fork (leaf 12080734260) (leaf 12483387450)))) (.fork (.fork (leaf 14228217940) (.fork (leaf 15301959780) (leaf 16644137080))) (.fork (.fork (leaf 16912572540) (leaf 17046790270)) (.fork (leaf 85771570872336) (leaf 95667175669776))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136349106503696) (.fork (leaf 85772107743256) (leaf 92369177608216))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 102264782405656)))) (.fork (.fork (leaf 125354526933016) (.fork (leaf 136349643374616) (leaf 138548666662936))) (.fork (leaf 139648178307096) (.fork (leaf 86871887822876) (leaf 92369446043676))))) (.fork (.fork (.fork (leaf 95667980976156) (.fork (leaf 98966515908636) (leaf 102265050841116))) (.fork (leaf 10469629980) (.fork (leaf 13892812828) (leaf 116558702215196)))) (.fork (.fork (leaf 125354795368476) (.fork (leaf 136349911810076) (leaf 138548935098396))) (.fork (.fork (leaf 139648446742556) (leaf 98966650126366)) (.fork (leaf 138549069316126) (leaf 95668786282536))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 98967321215016) (.fork (leaf 102265856147496) (leaf 13892911144))) (.fork (leaf 125355600674856) (.fork (leaf 136350717116456) (leaf 138549740404776)))) (.fork (.fork (leaf 139649252048936) (.fork (leaf 98967723868206) (leaf 125356003328046))) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 102266661453876))))) (.fork (.fork (.fork (leaf 125356405981236) (.fork (leaf 136351522422836) (leaf 138550545711156))) (.fork (leaf 116560715481146) (.fork (leaf 125356808634426) (leaf 136351925076026)))) (.fork (.fork (leaf 138550948364346) (.fork (leaf 136354743648356) (leaf 138553766936676))) (.fork (.fork (leaf 139653278580836) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.sepC 3 (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩⟩,⟨(m.upC 3 1 [1, 19, 35] (by decide)),⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))⟩⟩,⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.upC 7 0 [5, 15, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩,⟨⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),(m.upC 10 0 [11, 8, 42] (by decide))⟩⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨(m.lowC 12 0 [13, 14, 4, 28, 44] (by decide)),⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩,⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 1 [15, 12, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [15, 12, 30] (by decide)),⟨(m.upC 14 1 [15, 10, 6] (by decide)),(m.upC 14 1 [12, 10, 6] (by decide))⟩⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),⟨(m.upC 15 1 [14, 31, 47] (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [18, 24, 0] (by decide)),⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨(m.upC 18 1 [19, 16, 26] (by decide)),⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩,⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),⟨(m.sepC 19 (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩,⟨(m.upC 19 1 [18, 17, 51] (by decide)),⟨(m.upC 19 1 [18, 27, 3] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),⟨(m.sepC 21 (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [23, 20, 18] (by decide)),⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 55] (by decide))⟩⟩,⟨(m.upC 23 0 [19, 7, 55] (by decide)),⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 31] (by decide)),⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩,⟨(m.upC 23 1 [19, 31, 55] (by decide)),⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)),⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 25 1 [27, 17, 9] (by decide)),⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.upC 25 1 [29, 9, 57] (by decide))⟩⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨(m.upC 26 1 [27, 18, 10] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [31, 19, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [31, 19, 59] (by decide)),⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 31] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)),⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)),⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩,⟨(m.upC 28 1 [29, 30, 12] (by decide)),⟨(m.upC 28 1 [29, 30, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)),⟨(m.upC 29 1 [28, 31, 25] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩,⟨(m.upC 29 1 [28, 25, 61] (by decide)),⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 1 [31, 28, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [31, 28, 22] (by decide)),⟨(m.upC 30 1 [31, 26, 22] (by decide)),(m.upC 30 1 [31, 26, 14] (by decide))⟩⟩,⟨(m.upC 30 1 [31, 22, 14] (by decide)),⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),⟨(m.sepC 31 (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.upC 31 1 [29, 27, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 31 1 [29, 23, 63] (by decide)),⟨(m.upC 31 1 [29, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩⟩,⟨(m.sepC 33 (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩⟩,⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩,⟨(m.upC 34 1 [42, 50] (by decide)),⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 52] (by decide))⟩⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨(m.sepC 39 (by decide)),⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩⟩,⟨(m.upC 41 1 [45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩,⟨⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩,⟨⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩,⟨(m.upC 47 1 [46, 45, 63] (by decide)),⟨(m.upC 47 1 [46, 45, 15] (by decide)),(m.upC 47 1 [46, 43, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [46, 39, 63] (by decide)),⟨(m.upC 47 1 [46, 63, 15] (by decide)),(m.upC 47 1 [45, 43, 63] (by decide))⟩⟩,⟨(m.upC 47 1 [45, 39, 63] (by decide)),⟨(m.upC 47 1 [45, 63, 15] (by decide)),(m.upC 47 1 [43, 39, 63] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 1 [43, 63, 15] (by decide)),⟨(m.upC 47 1 [39, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)),⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩,⟨(m.upC 51 0 [55, 59, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩,⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩,⟨(m.sepC 55 (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 1 [53, 51, 63] (by decide)),⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.upC 55 1 [53, 63, 23] (by decide))⟩⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨(m.upC 56 0 [58, 48] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩,⟨(m.upC 56 1 [40, 24] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.upC 59 1 [58, 63, 51] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 59 1 [63, 51, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩,⟨⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 61 1 [60, 63, 53] (by decide)),⟨(m.upC 61 1 [60, 63, 29] (by decide)),(m.upC 61 1 [63, 57, 29] (by decide))⟩⟩,⟨(m.upC 61 1 [63, 53, 45] (by decide)),⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),⟨(m.upC 62 1 [63, 60, 54] (by decide)),(m.upC 62 1 [63, 54, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)),⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩,⟨(m.upC 63 0 [61, 59, 31] (by decide)),⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 61, 47] (by decide)),⟨(m.upC 63 1 [62, 59, 47] (by decide)),(m.upC 63 1 [62, 59, 31] (by decide))⟩⟩,⟨(m.upC 63 1 [62, 55, 47] (by decide)),⟨(m.upC 63 1 [62, 47, 31] (by decide)),(m.upC 63 1 [61, 59, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [61, 55, 47] (by decide)),⟨(m.upC 63 1 [59, 55, 47] (by decide)),(m.upC 63 1 [59, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [59, 47, 31] (by decide)),(m.upC 63 1 [55, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.conC 1 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨(m.conC 5 (by decide)),⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨(m.conC 9 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 5 0 (by decide))⟩⟩,⟨(m.bitC 8 1 (by decide)),⟨(m.bitC 11 5 (by decide)),(m.bitC 12 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 19 1 (by decide)),⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩,⟨(m.bitC 21 1 (by decide)),⟨(m.bitC 21 3 (by decide)),(m.bitC 31 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 1 (by decide)),⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩,⟨(m.bitC 31 5 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 33 1 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩,⟨(m.bitC 34 4 (by decide)),⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 3 (by decide)),⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨(m.bitC 39 0 (by decide)),⟨(m.bitC 39 2 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 42 4 (by decide)),(m.bitC 46 1 (by decide))⟩⟩,⟨(m.bitC 46 2 (by decide)),⟨(m.conC 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩,⟨⟨(m.bitC 54 1 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 54 4 (by decide)),(m.bitC 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 55 1 (by decide)),⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩,⟨(m.conC 9 (by decide)),⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩⟩,⟨⟨(m.conC 8 (by decide)),⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩,⟨(m.bitC 59 5 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩,⟨(m.bitC 61 3 (by decide)),⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩,⟨⟨(m.conC 6 (by decide)),⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 2 0 13 0 (by decide)),⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩,⟨(m.pairC 2 1 22 0 (by decide)),⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 41 0 (by decide)),⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩,⟨(m.pairC 2 1 61 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 13 0 (by decide)),⟨(m.pairC 4 1 13 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩⟩,⟨(m.pairC 4 1 22 0 (by decide)),⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 41 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 13 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 7 0 59 0 (by decide)),⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩⟩,⟨(m.pairC 11 0 22 0 (by decide)),⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩,⟨(m.pairC 11 0 62 0 (by decide)),⟨(m.pairC 13 0 14 0 (by decide)),(m.pairC 13 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 22 0 (by decide)),⟨(m.pairC 13 0 25 0 (by decide)),(m.pairC 13 0 28 0 (by decide))⟩⟩,⟨(m.pairC 13 0 38 0 (by decide)),⟨(m.pairC 13 0 38 1 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 13 0 49 0 (by decide)),⟨(m.pairC 13 0 59 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 62 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩,⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 19 0 25 0 (by decide)),⟨(m.pairC 19 0 28 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩⟩,⟨(m.pairC 19 0 49 0 (by decide)),⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 62 0 (by decide)),⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩,⟨(m.pairC 22 0 59 0 (by decide)),⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 25 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 49 0 (by decide)),⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩⟩,⟨(m.pairC 28 0 41 0 (by decide)),⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 28 0 61 0 (by decide)),⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,151736094461962,151742536912907,327691245096972,362875617185805,433244361363470,327692318838799,362876690927632,362878838411281,433247582588946,433251877556243,332092513292308,340888606314517,464033908625430,340889143185431,464034445496344,464035519238169,85771840229402,367281180872731,376077273894940,376077810765853,393669996810270,499223113076767,499224186818592,27651248161,62015180835,53959954468,62015639589,62013018150,178140481753128,195734815412265,459649822396459,477242008440876,512426380529709,442056560644142,512428528144431,512430675628080,477242006474801,512426378563634,28725121075,398961164933269543421546549,58794086454,63089053751,55033827384,63089512505,63086891066,34536232497912903700540,204530908565565,239718501879870,459650896138303,521224621297728,486039175204929,521223547293762,521223545458755,21745864773,25503961159,29798928457,32174977212080062009418,208931102888011,477245765029964,490439906529357,472846644777038,490439904563279,543216462696528,208932176760913,486042931925074,490440980271187,490440978436180,481642737930325,34536448719079703908438,244119770468439,244119231500376,525629111111769,543221297156186,512434432610395,525628574109788,508035312357469,525628572143711,244120844341344,525630184984673,552018464051298,521231599505507,525629647851620,525629646016613,516831405510758,552017925083239,33021399145,33021464682,31946543212,33020809325,33020285038,33019236463,66311590000,67385331825,65773604979,65772556404,67385397365,66311000182,66310475895,66309427320,67384742009,67384217722,67383169147,60941766780,60940718205,56645750910,302267762492004626020765823,274910391472256,266113224183937,266113223659650,274909317206147,274909316681860,547622564827269,547622564302982,547622563254407,556418657849480,556418656276617,538822176313482,538822175264907,538817880297612,279308438048909,266113761120398,266113760596111,279307900129424,547623101763729,547623101239442,547623100190867,560817239724182,543220758712471,543216463745176,279309511921817,274910928015514,274910927491227,556420268658844,556420267085981,560818315169950,560818314645663,560818313597088,552017925607585,552013630640290,33649887875507965694116,295012731564574974149791910,27451673835331179581609,295005647204103767823323308,251482546378130106297258158,25962752021863695240977312612389039,23909610725211147210930,36780085428,38390698166,40538181816,44833149114,7248122046,37853958336,38390829250,41612054724,45907022022,402469848453319,411265941475528,398071264547017,398071264022730,411266478346443,402469311058124,402469310533837,411265404080334,411265403556047,391706724319651455163306192,31289353326164871090385,33650536567599693697234,33650680682787769553107,33945864629959086248149,472847183614166,481643276636375,468448598135000,472846644646105,481642737668314,508035851194587,516831944216796,503637265715421,516832481087710,508035312226527,37635807919851809476834,257527913381994995692802276,2079965361398734984301899256038,110876397800,20203726429766389912307142815322350,295012141304800008190693615,114094936304,473913975381508598435877106,2476177510334555939557612818675,494455678061052546466844917,295012731600610359648588023,2476152119350389026202514690296,2476152119350389026210031046905,2139382855178826834701491671290,116243075324,301056917940763964056211710,291385511383846930658562304,278084965896596592349352196,31288614639056880046342,102286266631,113023684872,297423793991242605182685450,2436538037502888989452999004427,28042366043830084112653,229723062631056051436032270,3773395991840173693419877044498,696981374102783336584288512231770890440979,3819501137640591637,295004909280271238586568983,308304126367774272855937305,2525627403204806843238224007450,113022505243,27747218134252147839261,3783299521305122794240196153630,470287788290532664729211173,8600633083084023788327799076557096,24015571433298488652639064568369449,233350725533615477018628395,27009186215327559356716,105505788205,461828407236833154376339758,111948763441,301056475002715806500065588,111950074167,37634727005355653271865,203122561411852428332896570,295012731672674566863458619,3723878399419406515654096589116,1881880445346907620353327534397,2079960525695456527984223686974,302259054529800367040696641,34536232493505190302019,2436495720376259463441191571780,2466273982050450724810612576581,36749283289814641971528,302259202175839138057359690,37634654943360616010061,114094805326,295011697718145550341771599,36602664210315653419345,29856974740725743986936139547644242,29856974740725743986936144111046995,696982703330798953933988280747377105998168,30830530399284500837764638853992793,308312391481982579375968602,2436495720376259463445487063387,297423351269384840449134941,30992789678531565930457468298039647,301058541254246842370396514,297423793991242607867564388,479958604479581744309408103,70457359891139638563532955323616924010,308312981777792938081489259,302259497341767518455140716,114097164654,2436488466673677722497690833270,195868859424670205243167095,227305210955793596409876856,276871759909884336914338170,3723878398533908688737902825854,3763492480676610742045980365183,2436495720376259463445486866816,2416744296976998106867177787777,2436488466673677724694029635971,31289353326164871647621,32027223089113253712262,2292419178002394448254877134422637060821388,213351479155282403686396023352931914126,111947452815,113021063568,3763492480381408776077034000786,36749337333016075899285,257527470516024240295743894,305885979562621034839183768,295005647186089369313841561,24015403004543193405159708329283994,302259497341767517918794139,305885979634683029876969886,2416716485041508486718147039647,1822468994867658184605565194656,37339633152170875228578,696967412583903376551116235834102146797988,24015403004543193405155310282772901,251480184924657299323392422,3733781910583041515824864039335,116241764776,295005647150034184015810985,36749283289818937463212,3819512132756869549,34831632655246777520559,1328621887211119427156409596718410164474291,111949287860,2466271563903663596975080739253,3723878398533872666545202401718,301057360662648111433388471,2436545287220325404174139560376,30830530401702795198825277953577401,489630011036498777707057595,3723878399124258614864468775358,32470161148251430588864,99063206337,2047375332365407684828060050179816663683524,454574999821002989960434118,37192743583977506771401,299836625972093283296219594,26043881735241000870702729293337041,696981374102783361978372380764608531010003,696978714916565614411619260651752140181981,2069166696128345225446328200138583983821280,696981374021653712682104382214966485324266,2476169046524950453928337248747,2436495720376259463439580762604,19959772940113096557003625862894062,297423793991242611088888303,188614860271684261275111922,33649779844097590301172,36601258895891119215094,20284846164662158320711406885868025,23909718829193849737723,166172485690399667443894345174160052734,3773371812585659403318149386751]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 17404008997374441500800436262953634578477587772767591712541466751089167214320392881629944005541581725530878993451968572288424200484967923146440185511329128215136117239087520528670324494253657488991055950142690390592367510038322759810832451656725195793729963273861043237347755848036385890240425892239815539169816917779943849780398613275801750848194885759609448777194335001168879252225289745635411799618242440058570029304905327439908626884015031687456164316354061254833626697134969362516208280326080886477683285976791123365518489200948976666346684193768633431149227918626880648718512429686733746678860389783416187033596647850755103194770672008897936346508513564004185298401082446001744343988651394277721037975893267037408715180431070236477895388753874302476835686855830563054509386237359820856605583124399551955846054498124394697375658082302039722129441126555732340852488574494489429486557520647001834263816750833151900912955487994506187291429367366198623290280844572680051944063413156040539181706937140295446953440368394717557034047190231600809950267809229949513216000209847997485677448040636430131635286163020877248648792595500771192134026337385028338915632167038079317658558247606106746225427175369623271957699008657112333823091155677990376300159522468515428590850616241385548777290060845272996941063656833322607338017534653510058429521865150004864273910143217357643607900324081090926702258500978180571707055639738287275254994510267774087468541311855562801782722851971143337324958688437202616609823477459323225438065778251503615094704478846141421873765605392770441190848087743587242570978639732345819830263504829764345412034337576817976235347889051800871482933177326649995227797219275867517735478518435854799165261397355089898750115960739468252750789908498802376473958571408069678437420655179955364958130285408030351232467365119765317765689379340679630504014378543417901407819621978669903012370614347831954160421365537056551939686629685910292342647453803516780472897293932053700936004756874734822945948160792269492073488617630073540813033251610692539286809489642412602848547674199666822819689481968982502632354949352422441843400563238865000522158772064694681133857493939261635476208183774476465756953420871079610601037876979907376420363986494433002067781235522783237716307594906227585713222743625714639839669986850287297386332295919848326253003603841854605076286021885107690805303384149487099127017363513134095463469299125457342373100809539484244345499408527610650476807926226581869727216786066703674618713914085730789214418241273586221148052348493267208166786208822497500461234652518026689563825727212158959745207016797906675473127157525655771563372115101768003023108110160554349817088253520916949086508042464259162870067430692572826228120259275654355092935803206822477081093355915557065581427311038997733158759044798070417097584270259853762390893525608224013151025353100071816294476283858267322911664878441727651593414452671757231381404239529503031635922329054099955028474042527087180871867593070055192420515611693703637968861646250702462678184522748823536178256545570226066652673306275569909933291985412334077051201979636668453403240839443403834952658452027178081969730997235721684748629456760246594563100321428854013197824907424447675812490868136956413647297057369267267686046656285222650481446309582189821287541442733401593344005666914654385868650886794188576231571465383113429087404024068803570380719864544718410736515519392503731926605315850576516506656923663481893669621059470550786684147076807817881603659494768252931434002027763400231703262720122477101851193027304498156114082094663901051041143613429119860338285229945389466942022857409792383961162590414569459466591496237820569335053254261317802061341210524255930641684519493623196368329970294819867282070881512249801501839636797257980370567561605714307190224812333453840634102215248653815820760747073040228542460637001269998082702022040658490125190034481166599429588157364303543733167573817142892971145310109707772754363155745986702516994281055480409473999292610036521267692777854074156768809888237381925957521074895394457962765609139114967236116513720662532070564976345930222988180049312050428757072479481604948411725593371779396414056893574377636866)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2476113429001218344082526769664,1361288325845743537990507529104133618471425,23909772878986988360194,32321614270791040504324,304676756469138290944414213,2436525943521749829172438077958,2436488466673677744489534001671,304672329250560597161808392,37191554706249824997898,3763492480676610709047746138637,32026394321216353145359,37486702611429177889297,459410703171527897864081939,295012731564574974148907543,20365421132186129965482570888614424,3773396000105323967916474634777,15659872394787220599591808007344671,85080734133502650030519274997690798624,25962752094399687247816819125555746,2466254643221347166923028042275,2515784337298990773598057009701,2515784337298990650452754698790,2515783127635229215281160000039,2377133843235266624492458086952,278084522940441686430323242,2387030109256473946003744887339,2466258271770738283597288837676,2278072040624018564600384328237,2387030107042054009225672004144,2466254643222373994235138282034,10385831803405642649075439992345148,30108185147923100734013,32173968282603196322366,32174472685761461817919,33945143970446965805632,34535439789602838221377,34535655966783267246658,34535655962384952005187,31583672463447323906628,24795162540335207420485,29517529023204852634182,29517817253581004345927,30108185147923906335304,36750039967126250623561,340930363831959589909008970,442485446296811935570006603,423138205676134613663027788,20203726411630140552030784188191310,272040779628476411782599247,253902021312832249476518480,406213243949297436000260689,308303240906033340366492242,279289906697023172663087699,297423793973223807016079957,252583825181264243213455123227094585942,493257378863210619048628823,4248752881947676631531862561369,4129867110352403048884752454235,113023029852,475123491568991181428036190,484794898125908214825685600,489630601404366731524510306,282920816586768161509872227,282920816586768159362388580,282920816586768155604292197,282920816586783554941096550,282920816586768157751775847,282920816586768158288646760,282920816586801147127140969,2317687329479237126858528920172,2495970040015913402349822808685,34536232493501968683630,30255578934535570723439,34682797512225863111280,25680678313468911030899,32470161148247404024437,2505892906980683546669371757174,2505892906980683557664488034935,2416677798529620899475105157764,19797969280834683930549271726264966,18661797760679285456988463264830087,272040779628483008852365971,1723408403692193909041206792876,24795342688717003559610,166173459780896683451945461498086232763,3464771155109312343789986544534078371807272255498875705372798402564814,2545499732174068760676978528977,285340734711818994744169214,308303093296032159240262404,2476152119350389026202514461516,2416735833167861145145346495309,91354736381896747768182624607240354552355786462033,232516193509913507715390720097257408736891142112684003235718216029033412301713,3733781919733761615448401384338,2268133457034198535412550603668,34240472021809630516169,2387034944959824477513550009291,2317670402008627025684533744604,15603942083073569047051671744128676611540329466999556583465483192400818482289906160628,15603927261686477994848160792461763321790530360691470179419916584148612401026577601531,1867720998259948430384657051996951524098843290382742220349304670494183248911668223]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1570068802937879101696338810642803584841717899158612346588131269596437808754257439192205980023522755961812954843392875970603038137187976392858846397194048107119924656257202279300679257622495345167005853921664438304094157882553351557416156398465116044197176960577211120003235347841814094304733403890449235285067859692751543257782338481811021645885233297507342080691269722772066454077569702724459408976673894641584712107924160082808596289504007233162556003252026306938086613568217126320116015129237091066591045474102961260345942398415086131007119310787150504005191055646019987324151334704429646825702397340117860128198453072274210967961613602764077427774742935898497496241624112042368204052213249784953589816143003881324479466292857489980275679350167089003440732927073706293577008830350543689881951126976663218466781308590046330489882638367820400825361833795198824052307786920167813500261215465271384153793320511217243222744227643172959873256651367307645099514443199745725020444833287732176541304701670914498678152214098491982574908425944688105333617334653576876674228871889388884827340291296139435251039772258643932680066560054840755823464137348893963437103841442436844471279343581392991882794326093382928955162427144707472607620152605945586154593360047771527532838351266403829232235698959525143507985452293076621783666625480641839574707350130557704987771235680523440416591625995656519245193115312760354598863699593362569639546698944974293879113303226576556336295137929447309480394946417472528711852740705171549837002231218662950040655873277223811866671781246339060820768423635147730447892246372850121875106704970094943146161120602495080980458263416418507436296708976982733060024524210928293919142480805630165834074284795096374081523800826478232312079548424573090432025367170443837972395171556102465622438203918648940671409106710157892437001378950292722165649129291669057488020557314750233244490539416602011168682481085090797444722968188752341493468080133512656151729185152658379880250433571390197812637725175512969999390686304733911656515335997447112078677715968376587633377771489907547425191894335481659487645926645308735238183597657026146374929525433808650092496307031493494413500728988210953407757239137179421240058441791149917168157703008438648313462937445440575073358073960105973169746624705206294727230837450441422294462357275700981370124288063094246118079822254472539933712405960923917058233825544618217539567685929016158299553745925438172609096385251248866864698567915010899410576160657158688058880422504642509380777433567897392663252681535572668209448607565593107325174394750786865587160138819601782763107765256856617893147212191139053607781878081945155019079940773846714108819668349750719815241165272013112671112965257961778113793034708230939374184833599289110596340581582535247345097105224756553421268423992628627031228271835524103444034514297753717019682219211083513973996605624333347563309202336142449342428094190705872041735290379032509225190046399879763169208374011040052842305254718216055314875033774771802887088681231985806852360696906018340593025131487868923498317875118108711322355055441871212854183444397793666518492291509226148228403860284314546713668687342178895603801071385246025445180345535674371269546984297642474356342954)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [26043881732822558899625518589285391,20447046011897116604632826269275153,308312981777792936201655314,37192960029468036306004,167502525477800362327216208234809529466,155537688445777277235920120474265064572,302267467019816075650634894,32174472685761461916815,2416739461273719753907621893270,27156778182317086839960,155536227646769579642156153874609476763,188613679680063543058404508,308313128739110827594749086,2476109802223759500195002422431,308312391481982578569745568,2436525944407211570107343934625,264782796933714012697236643,34978161647371867460772,295012731564508993519981734,2436488466673677744489534297257,170825595427642525089939519466132608170,2466254644403037672546587514028,696981374102783355927101626065837685740757,218840368692951995351569651,297428516934256593191146742,299834856075418936533095687,28883389355890008650011861386040585,24015403004543045831202720606360842,2436545287220307378776486647054,279289906678997778231399696,1812561850579875405708351378710,36601637270827585770776,32173968282603196486937,36306615475246240863515,122302606976214152304122268360259015965,2268127411667122595333709862175,83086567542033778560863185592665511204,2307797108824511213115429229862,4107742508908418343,18662045389798590186025207089468713,295011108088942715088803114,85080896432399607344587011642351162668,37045314008291889780014,2337507670653596706381431477555,276877220776704463463421239,2297893588806168727225953850682,164178806342230369147424784305559049538,15172846946064592977805315045987656,298634195532309352269354314,34831632655242214118732,25962752096817538851017280992875854,2436495720228595419067758449999,297428959638095568348845394,691536856150918650112532729344155108447593,1372184672503439754331684607323863545419116,696981374102832883206426034821534257517933,28042438110221288936815,1285060426603059688532028570113119282402672,33208084954392925541746,34682725476627695506804,10259567930148825944368897178533389917207008631,259947093583189105867265401,2436561009897618968197820126587,276876482852898333780481404,29856974740725743986936139279144317,229723062631075845329589631,305895130084535885419648385,1782829525577892162237975369090,2436487257009826217531498337668,4143813095423579525,273244834714925284021343622,11463938871864544488547334429127155217555395980,168167626213903181131345639724951934351,3423140386208716178,20040902584573217726409714872489367,85080571794990405781694210867874370972,2278081712620871291992487630237,15416493386690639870343116580033953,1911609144161998110052523808170,261155133526676654541411756,222466703393909317098968494,31288920883831541241264,233349840089919731243095473,20365421138231644363140675460994483,2515784337298990635059591910836,51628721100354473431811158234748660331876070744818593978783157,274454203490631046900323767,3723877189608053051911195858361,35273525729731649312186,36602447894566155883965,295009779797257610433041855,24352620850743750104512,19797493857452180447155474391045571,28485195987994196284868,3763491271455481086042254513607,36749337333015270102473,305895129976429699126924746,1604558906218305766707298178508,305885979526585640750290381,308303093296051953671116238,23909790886787887797711,20528215254729396253992505972135377,305886127208576212903269842,1355848464654430051045276923774328571303380,93912587309125650587803057245096615294962810885590,305891440483358999166457303,37635789863667294770651,36306507388855183971805,297423794045288006176937438,2476149696628070683185024570848,2228552017806835285576793920994,2228552017807249618943145874915,2466258269556318346819215955429,2436525943521749829172438275558,301057360662648111432373735,305893063778893483495560681,1272149491666300458289085926913464087531104615779210734,1252388661319736990660199938213512211207664,296215310875440560202356211,295005647204103770776638964,295010370201167567222085109,17687865733289146659803410784458231,36749301299813494134265,257528356446190115056555514,85080896432399606901774991719746803198,10385831803406085208803622436247039]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 21933560594322256563441099768015218137319241755010914394567480686883982206257422366087580576099260999575085896220581465936731030670091774047521139557407032200655284874309791244894131718204037101077106673599605404997943704717350656056165324280355819706150382542043641107802364085229796746270325734341652044581482077228698360495526744268176650239760796175526183542687021281019819759495581418446388933320791488857902894548082553636846503397889561800762296754965497579073183278468729502646357369289054990560595228005540676889878201899939923646050192876908802099585496862327014904539754682387962757216976963323102493904162621423435823565945058101182469032110517042704039369592714309052794719663081573245792859795528336714939596314768926208137384851045732116381331979429409120169355197242806680081882806412779733752902722517621344530733570576863966788000992735687285342049843977412337346410425296712433233800658213449841369192559300247646919299470093385886074020421892526758214314487538466951067145973540569853349601936436216114556440521300555673696907811451849270846913572910230397633163875075254472292527730450120216415601650397676185948640751509866091237716731482934301261855929062242064515847989341156126600204391406337863108141243039976397447268576469391003544881932591533180576035016964730817524740603105865149119376116159667042696132401417378267133025291639462382685625532350997355844462239161174402637782655540138620217117998242167498369907320221860654641249531864151510463343757629107882048359046124161070544726059107520141076906726519958887149377716933812597012650296130925727572746367077302440293014304718314292595725701314165811239225376388207799767656318314882885098323508783567036956472039134250326032481006941143656880719389317103301296275935508305002094661124768300950062362860545680142972099339760556503132383602812520879647669216677986655742477834005673371281479782442927140736148438156798221464970851443079164399254893361355245684024051770933926879982080254953322627806606499004261486926067934021373478222478375459338547281263047943081923699183113262757157159813307736516803476838455482396928006370764468182264839376243349569472338905640791231164964286852232662736758716494450306379670104776018927652753993110522197818674371312949398787473946424363289360676140930987294686412566782854955283603996109184832329203425264673484495218503024854716981392342324592825325857175792868409239337245195466288214077596698134695519036875320202838940303119838753843947353510433190721715464825769654182755120788015567106297827912962322555240516790326972519072277825430058209037520898242487576324993072579631887756547988406177090408644183878136352866169700206719294315018940241232962009212076962757165030898690880093472693728169494437777172355516997399139321140175675049701342580393118839273722767737622502846954317394853160987314088329744376603728087185906995900593873781128186937988351872210519308563203808362599187504497087010069575014626626673880861542018471511011671068691355453829723731473523417301716026692823909110399860672056712973556096890885285681819167989776241982691814047026157919924155877575513321972981832310608125866024126438351737199696582313026386596291085230049272787974140203228908708653947129230625282928011430961912321986695104018144822008776212820495920552803759498294949131328757651239926789914138753883277729935010482534111350298897885524167556524336373035360191072)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [203122561970193216125670915,34978125583382422361605,19959713518990767974763075358463494,1328614575402279006251232184760380370589191,228514579046818043831129618,3644650234838800546445638768148,2545513031981398008878019089947,243021246520722781740602919,308312391481989175639512616,1034583358044311657611519524814524665927214,754365772157933887218573136228499195253362343319312150,37192869922289237235480,33797822254624552359706,276871759909884328860096283,20284826335851861729320266833139484,37634654943364911503133,1911606725867474862646596966175,37192960029470452225825,30698553024673011177251,469077386569258153084983078,290177469963009358474123047,33945143977044304172840,37488324131594596030252,221259843537527143557633838,4594082886394812207,33649113238778796218162,37340443892473248225075,31436639006588096059190,37340461887071689807671,1604558904890050121407663052600,37634745028553745962809,305895129976440694243202874,276876482798848542256011067,295004614078322860752017212,20041358196073042856597324762584893,276871021877967608932833086,233350725605710460357809983,272040041236183747312162624,6302334118695614432594135526702717325668465667092113135425,297424236767143568129857346,259946208121428378947196742,279289021235282238562309959,1267801733813949090692437677896,1238086335987392014447333906249,3525804362961725590651708675914,1881896165367509749794790807371,162181069680248262223097648416061003596,132938216022349793812399602693749741391,3783298311641415384663353431888,20852654580225308662357477175203666,10304702164991478743359784409110355,10142403264408420234480365308221268,1399406600569392482941259569198813307344725,20040932297552012376965537136318294,10304702164991035931339861804750679,85080409535713575534448336886492698456,249923746626636680276808676727407646553,166172891338591740477356867314714220378,84416120135610186781315010644698666843,11463938880508502269018927886364332921744922460,169496854308714830139764693340192053085,28485141944798668986216,37045548195469024040810,37339633152170874705773,276871612173769171545462638,20528215207575680902292424906119026,19797493857452180447151076344534902,2505877188731220968510434711416,2505820363018980637599341614969,1383067065512405376094352912951174004348795,25962752021863399948941552289355644,2971255582984216922732543416189,15172975706336231232647801678469002,308312981777799533271422936,2525699945690716108436011980761,37488323869906533652445,2228561688623078371256443672542,696982703574088819461061451322748981090271,2268180609716298261414101784544,16552139934422512410727821809162209,2139382856949714265776266057699,2515784337299044816793585457124,6302295190866523100124558454986526615553916763739177883622,19797890041790804217986280237176809,2476177510334213606610425714667,25680462072496139048941,296213834703536110908839919,1822466577016127052733388953584,144236167139355567821764193569286789107,299840169314225702336862197,285340734711847580704872438,299849025319003227543574519,3763492480381246611295070230520,276871169560024181851691001,165508034357877941549259241934612731898,295005647258153567937763323,142243623358559036933178856410859837438,37634727007558166059007]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 275817487435063060532304225206869496128266534751224877912247050799813543032667384662628789230948635135977984855344265455769969898696702546775315292703601751899836015666290498528531648949585709848419999569480614736775414697721858943305322488544333550473221110368000054649755497651157097563466690977355247578259542727162105891012326562322461396908825146802596556464420356762722638511822416414209328924835905166936657801754174134863824978042076940095779095482324559877855043391664704528520776177668165709514175154062667053274056524816574481445221322114231497817740842054052358934619028593059394609273261085432596764258450561485333815372639141632857011956663211806086633628607482460166753593659537008433019085426523671045039031732021279037066064851876266208929077007517053836584227698462418976011736568261452403081220997378163719915196149436633751225890210285132639218509280401071895230434343204524509784055790788930784449896939238367367348093389674000104451615561960994146364177763752463802767939178993837110714927836364728334383624579744122197323355737996282044107838598988295804962885346108143536463317975052907368744390820416292956039251497837096350574380745447287930473019542904634495460866644605128817649748621674810158312935932564532099696616606325060916956325118229558333945799248695315044537848719364119308171263309905628117627873566937317294499784240901066912967874328957197922290441519445229478138154225038922032382973963305840194388539871078741065210896504177788398302002322434262149528306932713696851982814071314053015803910649564607809841154081754247641331209371235000479404537753755815878995696103982825311356393159422198340036075737991925865740784152611139716027242034098673794994350180743615786962966690017812207432390979212223853727823033053118343845109341828613531609365419589220536681603517338532225271731854081186101316758539467366234842739502827466799565205167243212558599699146017901807494882526763322460012608417888259093891094487453775501366283688497673135377733549224322159244658514492653570529940572574710158066840757036280697774902259669764363692429839089170935753890948841578670278880080186471111065250381160689566676105142029959000151416717742210065521987368014064538438065960039690873296907378054951654255945075087139776181367271461672734269660998300139305496130407301860131651149124959433469566430743540310723398252665320694056875200616526111837358863347144977158320898790066883663993049417679747277921869166288610615404876895519603619073434639106918444594842632526453437093457377858272525806600143225042531719553893634662466532217495018805015362259619140133301782442231772268067449437765682826026937047551860829566766260530020023734367017860863399940922844743388384937828779138925406015932797589303108778704394164813812471230449230237399977065797959098606538358187838988070668343804861852469256488351513947436133596864472911602524410424329018132254090973883496714119045698110398313450398577923533903058321024774852830622466614651030667951511036780823859658860582039961552055082025593817212199641904919865146349030688454857896710624377307034483958117054613874506650329159821529376565111051955267814561453905590504909929146844877023827240230038437334824777152333830105757760648014471881524148326139912742554516907884560516342)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [299840167746955438483347456,299840169602456078488573953,25680894418060366616579,2505823989796421467088356251654,297422760703314519340652556,165508845664166816708965192033545099278,279289021235262444668557328,253902021709162212166834195,36601366995458328401944,301049538324314381729175578,19959772941322317524549829649602587,191033303629931729860302877,233349692191672781339007009,3852658010328423739553097848874,3892272091585555908349869824043,295009779797226828402890797,24015492194255641885658020816918574,308312980876996044913449008,297423351251339651318585396,165508682988885309616833583907001473089,2416724952245188803124070225986,2278081712621898119304597870662,1176138163172606514515561674210208541186121,31436566948994058131532,169495880545058168775334897693435500625,156867484309427891331859207531239708758,2228560480287986919146734950489,3763492480381408787072150280282,18662045389798737994164977389148251,24096770406034376672897843399366751,299840169602647393511807074,1034566075889628501795970673167860230920295,304685907621590061551491177,304674101705382887438456939,1034583358044182888875039205315205367994477,2297859734160186512993977276528,10527198677854284392668885936435605905565685873,156867727846897155285223456461086922876,36749301304219057395837,299841054757941240663939203,307103759260823717947414661,299838398498852220257048710,1355848464654430051053541569529105785690247,297422908529473087269968008,31436548934595548846218,2456268906358843221427883907212,1252388663348007665213530046465288491112594,6228816243121226863909629223116287410403103902066188359833,304685907909820437703202971,1742414544708890681414017436585549544429726,1634276720863646549063301470367,33650104057087244507296,2436488466673281339729984231586,10304702164983951516895837552580771,10750244244124115613545492433071956251523291304,257528799204034895367739576,257528356446190115055900857,257528208872217734170646714,302259054529800367040469181,297423793973223808626890943,297422760919513692418054337,31338430794094410944875973737767286659651998662396132132264134,20446778552776890976761374972975304,28485141944798668757197,31731696813386354170062,27747164064665387047119,28485069849815329577168,33208012896797813872849,36750166096499361028306,34831578539479455078611,151133585719689195734472916,17363723554511601188132184616999125,285340291827831633759869142,1257898213499882300444222691543,170826001046068418327790474755711047896,2446402867910741228296811518169,3169280050826692272139925952730,10385792179652536075982462998845660,1399406600569848070265815528536964422572253,10142413171556249846133802480867550,85080896432375420562882314982115383519,10259377372023350377301400671686558118753212640,2466261898843615266239899637986,18256159472128042125131809941231844,754365772157775978252254639639369288490100299028797670,165506167970094456809701021045717080296,308311063262366074879842539,10749993766391024086415186473684822071884781805,2466273990020326973540907391214,88063681319885046007711031458710537396011471345904,4468072241212070130,301058835699517911549024499,2476177510334555939558418127092,308312391463996776758843637,2525699947904433569438149089526,276871759891869938404858103,3654553748068741149434301126904,2377133843234257802782764308729,164844231250270890557362369942523746556,286547594045645034651261181,20852783346543937684947298684770558,276871759909884330202274047,232516635369977511942148419033053433226651750388093493525847425431895662270739,1355809912093139185866904084570777188178216,20447016290455841378974566117939498,295005647204103772118817067,295005056854223827994548525,167502200929530090801243688399400016214,276875449258699078823483735,259947093583189105867463000,251482546468226288100481370,299839283870510164278188409,1372146124404754448302574346879327861643644,11240904170040872937658983337847238512256391555,754345309395400682593977508552512076391634971374557579,222469359995307095705196940,422942282288642886107626901396543739819796755944677495504613808580,2416686261896018120989047167432,422942282288642886108028331145664745235068018924922033327016122878,3464767863899134277435368627684004997784401263944262219292520775293439]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 237087195859183290655040144772665123632982377238890378830976583175832080664949325852937992242815895775310926152423597991960179810782416490468692999151428857367207796452861618391461652836172641216400652912458203639616968820865298446004316165823432392532114796377795715837858992550023635351004047423787671421523498623651908013515030101495696554036647156324664955351314672556962908731182479509084035467601920971067250942041585319580038504051856036111935590744419562213472763458612212523951013957040533348990368411419236757140068592876874513258100559261509718492920558931533280344821584095464449607118277364078014692029071347115080877179591358344095531360290343491297575765033024595464302782932446854485064136394639038722834655309720624187462621781970909741508588795501780595871964174559131910646047506310357712565533313419477985180497266875282098679139167688199706157463379265155286489880039475644261749843410295981684437417089957936076810201744245304395274992215547368372808225480371144438691256449718043717365043996679502480125386181746152315230218501856844118300091131278980277400663053616751963895591411449004115451676985821503508691428709207647731714932920240071555595805706590916074069966913825008740685049128552854756027747405659480253332221734816497305563988356804922066493720686362578085101737378577377763557741852476005676539876042054273083041098239995457696244307060434386179948520901844439152403647644224332390942168861403101982873663066161906609256041454943210000042691102701200848393285217695169720147180018160933247052093460004789444379380301834458285330086928970579819941910382160664448099380870560580711015023287267983278780226502797194977707507617811422972970142833219772711471982919379420866260531381947843312496827869263297070632383980664628579479138456308140315976493921135977219900571479418118989662357251421528775344211499608656182188074423918908894377427064929205712761696507206584165582483717759674264604613096653376633295312907640328309868793010150191031457843048641354515669527599628656039810913184255063951922570025421506900961332072819117404495890674104856039834175029966948138598576274265714383229809888529814582372448642703461051385055603463969713603435123632056016082922294893371553576411237161445396349816418052859454434823151615919781170261075210274105244389891225831909891326294074702589298036790474466084987495240532283614382236405550399700063876228964819129067054886807233397807205607003931831051739627541574176963511031929917179012565856278128781985045933906622039557434311905355786954164996491503494233279532522003440459100756517213623915953325543014356171402826218536917782461831501220664650481089071366206003769374592684100088042037810194842841364449058304702640017053402023443050712827472751895259978520216724128220108762064179231929819845087325177144427626314390932292718800872911166487019658105585763967806423624045413092116113992607415224643922167977105452761918787073157485712620822646530704061123496853264441796371328248276789337888282297282143744028975850827749839097182370047429299452795330899340762046922654523884240931412640638936321298335179337224840512450554204946201259622777458684989543057566257265436088971429474150120850284201944287354554821254459386087542570771503712861613241246186061429677866547525595900276188396410475554133240102247344087378702087531079681092465598477175026867516880233880560547896070826158166792130311339597954339331021366392364848962271251343606082383651161769214)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1904776275956963844218550097635364376989478069369370250805386308005247433898334775,2416730997464690779615702161982,301049538378357577257622206,418008782214017482237307677065505144857776593075962859672923151060,11240621049794439315077403641923938325198445305,84046380570896122313305104199378836129858332793604,6302295190865809459942656398254505560384311320465862695686,2525695110135119783458046679818,301050276302181319259101966,257528356446190116398078739,20121943068332158246753002627832614,8609122229326007457482697016486310136326069031,256321348637542010306763560,90989360912648402106916513462062101570813195852665,10883765568480735634637458069083190346751286161,2228543553112470649139099868051,6302367041941125192562449511019611309176689143917088480151,51628402230519879087816944078675259388678470608053743182027760,299841055046362931838884852,27831184673923577233638047699349141088487217429672536626055757315743554555,27831184673923577160075265293474637158654488896191905402602264610110053373,77833571310097912478660568746747628441094786522111]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 861666074760060565540129799719497126599747322689322381795900413553275707008261554139801088623990032612041001855527126834048036568416506180890527261855989521041494238095374665748589231923370768555511080232863476173851424050300847841865140413232967752025618461513191001481392752626830629481256018238914845135753948811331789794888426034384174732631735211222679660779020800865282719696295438092187496750916803496901327809088607278277652102716539928066206275873672967945653986531486840830184662036395994421385104450265895362515167890857812473642092488862719855239554542168870363315442519060666316351543240196849305423013337653694116124140020556841043493204654875519670774500607605078505016232487877146452178768336768905039512591188882623893621869328854860054484369470805580611411995784072323768449382617162586825057796075121864285979840792382407563505011848881940401438685404613473298322446080296902255158242155412517818461469260771293650436382281747366834413414727354680906913930548948792699051602225135065073221068457349918797283579656052971748282317517196733319572412415737755652302939478115170686373587823173853695867216886734956182907168779459387069173385007257419048146619142993212661006903467817893009608692179907977866184905038031974928450960166929464217834064425715822340784349513340996212969324531700485953204870957882987817062738271091303634826697952794824913805965792716259397140060555560725559586784055550452819788498535615013484034012912600234461218153907428622532095348549261335207171087394960186517340948092845249852367239655099142418867229539334495021937664900279861060150000862942292047894325321018495283882373513192016436877813472649442502662602861108211550968941890383666373673624128346779662267565601017737083854259656836538714110964592881346902862187213083256234906545275210639493993784462463378926653237765488872877583789124251022042491835958611026784936113471577899742633018936717839253004394876150637301399374216437522250894854732454180489291991275243590807771995535818284667264652883645903565056568163371039089760611092798630341949795777780926962306831004574399321654239073009853092478162354703331123777896602392579565801308237317816888423219048100774635289915857190036120351942374464457408448098278809321110510233484142220811561665685123942106481447442178785774277755618916750777940431122133192836930144752266028882699578430437279487295807709494019480953266776229596351306609645413571855246932848099566144503869284849507937120743513503354488426814588653736145878795867321456275133688871868300329155429997612366114016586470235462474161290740966888188456839107950245831796174062448899901825338617916753947478428112667749221042344115337966323617308194461362091351654521821618876140744500369790059050291309872265386955063959846406168150591827874423994909308948570402560600492048882528399429738439076477600659547643482800409382815603410175491105142457498166120432937013922495593362706084338765775236757500171326509229347369581045603471461836)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1050918240884522394712243288145301529107500,305894243776030252389768301,20527650699663621501297363111517296,19797929612346304102956218670292083,5709682303027043301730011855023843929941482638,93911516530302307902515932470795498444848496516299,304676020473101509591964877,20447154954256502023191889649474767,307093872112330767941442769,5709671416650001251754816520731342321277639890,1904751844767696128088897867989039579721912223228170086804851425960650820165704917,37339579102378276297943,304675871025422751275326680,11374741344233143026665970424520516869722545372,10304702164991035066639934303804637,20528274684314352480884928457841887,3763492480381246631096749006048,20122408532576675077981542426746083,20365391421621940093055818898742502,276877220794718876200475879,297423793991242609478180072,191033303774046917936159990,31731822944967077960952,1372183346195922718956495583632317604076810,769334106551909769835147916924331208693080332742565203,276871612317917347922943320,20446986576275353113437286687448412,310731571052452810933017949,2525618940281203519462140943711,6302385009278752691433249129422742011798125372953393503596,11240904201946077245576854656297719891614702958,1399410587604719117339360319156311261322646,6302385001971244499314276300403300279323570457333327601119,85080734143412216007620714575462931937,10142403264402074464414031326223842,3464772796395093259627694526969658805008866806493312808943051531492846,6302385007817251048651846084197604952316507355701213797877,15603949495577525305784763778064826815305540499466026329370524325542331706533403827711]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 38063680654032248816019568890983068788484259901855983117583112317548685217988034515476751632809639562558893722798434367122664217851459979127302630856793827966117697424977807343903846666829412375256258353942031904138079340698188040636910434168835204246627290275617830518676823562999814646950471059955543737188152321232152212704533539417398423252061838249185761596342263516901914093468770001353396534414817515682570225912408046255454363507769653473829803420479322693690034346190776973690922563790329836524853784543441061663899816589112691750856411780780151852363241306406294830191472356509081750598770362988618217717935344116373119759203032219661225194525292372633404705214183126168457711014337948567644739373436063300365767169372841760616157949357448886314448547228138197765447859950471516189949665138217482637899805288111298414719349914095890899335963575215214332658700662006621281190914420161341747676319894383750516690750727446417175178500177839481044099043577153000386107680792126815876707338350550028211725894638086165923904418572059669524195199350977288958317867590880004189750986536343193314256053786993095153684678616321643857174370607119296813989408409543925516078660691684543512050084623597074148023448664702848117384059958175652764603078718791427083323961165068555313022087581072678695836820375227786709981201197852877116198390880989601878918531141676276565796894007648614885371768466231366808844894735270507328197096866258254379741986734825611389974499523886900295461462289827253763552692354989608607969773906252329679745956885178538077098611296758396775360185511904330098178813490907965374228054033474627616628306909892613264682880817743026465331004059321061801174335866264063015669236699464180726736063067501460399079488590673132245412400716832130083456496204117076218086742030788814213705850706389349919788795734438656090063187698931137140634486212561550985750929617390080239074477205318311230318880693301743823253072383624800162810792628467818670727905150137429394962849988361140192660393655417753087261230763155109184197130980076468962629636356943026516734826803139203894860641317025363546356156019723715047421319851509074409990429899806638465319559125919488695332369103086063499822307141892428219507337893640509657846726049061081190177132218151584687234231892393403799287487707012063510907147649729080168178589152624740029481687347496395990430633382951011802101443985223011404314140519912229188658921013129628301268427372470017889402958085508507807686231579705214247360372260167041984736352703693196550242617000748080659690279122096980596963032288353631985128383421797986838674135601686031461617701449193011866274103834286822958547351590537167349245531889137624511996259905575604662112946178499061708024807934680516006929241356071639798486809281079171982235353092807606441216503883870465425291057141804787270727741525456163363051717953316010677319262409967795754033631930370972330493182886150207255864876691759658908957153091174165304462046147673129341120459684840296045657)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1238086335986581322532868070987,769334106551909769835147916875967092232656877580590674,31140950614475461434964,279289906697023172663287384,2505867516734332337680407633510,20527680413851341809261250339544691,92816461081100220736602829895634927973297193426549,305892915628477941418532470,1388518230497209830032462206716756895014521,2525623776427347999349089083003,2505877188731220968504529133181,15659872394787220599589610325220991,37634745028553745440384,304677644146900954252746370,304677644146914148392279683,37192960029470448066180,290170534095339431124180614,34535439787401395216007,166172485690399667443894345171471867528,167502525477800362327216208232658149002,34977837320018503048845,2495990595001978371716375027342,6302376030178425233275431287563285613661312064160348905103,124962604658728680056650990933800525467,479966573761269555174186652,489637980318186588571836061,470295167276418912981229214,475130870554877429680053919,51629064367367660121369575665663379400774695383096766063582884,34535439787402737393317,25680894312502955253475,168167626213903181131345639724950920932,1747855073434908672326669942127351108083429,6302385000873423251344143649305264930569488361078825819933,10749961098618780020334642410341100172902014751,126291832664419537342446322012458721063,232513652925744156260851790526005808071522487132297659471078012592619099397928,1693697842749344786864759775032,20447125229178708088363862700465977,422945295861559945471200325283559536045592532199708681921618648947,422945295861559945471200325279571608441541573532442202792323325831,28383378339413189821484388245443207954894109308996367673925151584252993434,4314014412441134354080627149915626938888681172771959596520886426804129,257528799204083276832153506,38633489355135188202658091997436029017478635747849215078122895125677509684955655262943705669701339133589576359935]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1634701797322741305990794532439882405698685539159920922768088718029193405698725148954814800493252687462722205266192274435802587353277040144162998591597912331468615197324754178998127564873287968979804946666789350437348869331832162548586298118383260494206104853387065460657999508254375469711969470823444753660462281288895272770191069565525394103059685451933798304599981490855577471562009179252376646266358103859650760024088431043687908167335917451139232129717749920878542219778191136528140811153960275574158097267067629789710546782024169669738147340966166941849123087549413400668246676727791698392082916328995805956391432592435548979442441387000384991191736567609322050569682925261892355846939923803487117701060877322383778205468192879204082291709298382804721595288580492305693198559970911769093405329928249611591442540965397066855031196514258149008584637745031289761504433572031692785537568704280065719932822582996862272377593942089549720733699876177908416008069139270410515436764756826990655387174577245187154026888043169639441925507191091554109914409785986489823961058949251186153507633491812651205176795726456474193203971982864529043016494465298915661165843393721663858869931324555073051528592119919138595267014723493788518157917165960150495954203900232057685805771441362410213635509384015648606787059866056752324175539450487018035881552482095422631784461896308858523440203316865375348827348710206116753359042294406525710152815450287819482271938671413015532881302834440184291787547040251189790042698603435489935219392425560535270726701772436346012935321247920871288687110133690915413004320660238340671611020772757341138267578320258383652640531239342838058728048109520149986727293518190132267264689071836161364473233422606084078740166514382303961069900777136928995141655867725945734131795254423721939974133382068621130153787979086014391232969200978433505518020153110425678858787072328415326199054777467703060396413474500312567860758195882808856648857326434919066178949226621027383763375181085807165677187391203347640642813841944951641630623125092220182550522506977466912818311267579209623810841290226115039197627527050885547882250503166525239983610670516998911023278595479029411754084071425965647165020834429374267170843296162621514904914887651032297881417713699168683287794464418393515129186919785219971326779105511049110016290775328435901722683844010307260248153812851523807818839266893539623787573945416025996786890730000206302369183383743327349046980403042522011336841126902402640921573886672195370243347168227234294769451602453733770008842790381054707982784368903443049675790607693725847371831502898573419767669193345778241059817590283547488436227535308693981843173157675695173106689331577412057107451794781672964448885145056366469394242810639770426170188938055673692367364790082377990586564924850704920848431126594960466868886947965249143397859850528912145375093098918601953020175870378572381610573962699609354082708485409134351842499007746434020144159435198790473059310905423784598732454910105846606855778890348317185494094734558476)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [769323143594773152973635956268373424481601359549702520,245252951054120384636087392799660188026,310730685608737273411412347,37339579102378276823427,33797732176031713468804,302267762221753456221331845,308303683645916501410685318,2416739454484507192292116963719,25962752021863399948954746429088136,696982703006230871793214337769265763066249,34387865826016434921867,20528066697087207211840612428816783,31731660751601301823890,305895129976414305964138899,33945864616753132085655,276870726549887653323350425,305892030851352330064142746,36750364191107796836764,218840516320954376820498845,36454369571815103013279,34536232493501968687522,19797493857452180284992900574355881,103688059845187285229966930424191525296,167502200899823163720375942702526013873,301056917940763950630969779,25680894418056071520693,5709557067813683793562351248828859055162466742,93911516530316929654284391192204033409170524742071,277154422952948692408208216586257211834,103690007105082594604852082070420070843,301056917670449016942240189,17688380782841574923493763877577151,2416686261453080042056167858624,32470161148235592409538,297423793991242603572076996,301056475146855184633569733,278086146560290297763209670,257525109368818199826407880,15416493386689754228425211498799561,2317695794469416295802854056395,2545509406827252449943020937676,152214456147500003997309198988722708953,162184477570773288781391427703577387483,103690007105082594604780015680289120732,301056770294751575146144225,2297877872327701888645745254882,2268133457181772439619415974374,257527913382010391804912103,301055736844671911948755436,20203142048316287873857217230676465,93912721129925074983120034152689500082306190025211,6302367049616729838823362471397853245428247288423650304511]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 95323394939128228026925398094185618769265404876763017305814302410631260431683570391879922842026538942434841173513379727243220530898218996007880481851687471585961497875422778236975600256728298519612424254349204789399201510720814641416892631080853368198798915823441805006229713849914761738386516941322813496452010265409132310050999508439047733209208849238042872458280771178714014995635964928061817699184048479254065140146715007765489390626927843385826561643402472742599052576696791860244760902558907484625553544205830881637245390229134799218251545018302469206392007026563416083946676738267240088310403204357866871278703525874166618490897054048260742719278940823776046599003473584739668066977741780872071217240011461133939030529751226619692558936786869967048415204836899612376769477486466475578277646023254907593433542167131164958413089317578714130644249139259532179946298556609848342744770639144243186376297744242630482506740395303905709608321230350910869582712180419599689733221594313407540897801746833191076783337140450069700781910816248349181971868962183450354143964535347603204913346673750758879219866382427452320705685206594934347035348364784344704586142956490253944300780148897019598983266372701331195640412960988410240636646923365332759553321352901009060884914595722645329032115451819107206053377117539045771077683142888254773073106119422075105190968065859639312565905279339718123689312407813696474392185427764882108654520446744058129491347152846209107821048547933677251816893090152385290180444577860958512597717293232405285987441314213794769084143982389422677174056266089448183917426737284774040696725871182082667084735866365552118979743770252230319863339415436627618744947885542381516789835077978310665082603015132272791532364887801114302320720452584714709133627870680498423121317319215697265284130630585865636671189620308915395888703719413379938479144956280518569002461985577501731529384447021550461542546467654447482044834285442840011129592033934892165429663640145204101604468477294686099813921928336373517968532766887268664093922778572377433390424207932689302677928363190883692467338971413103610958045782470079165537718790177671350983423219450786343573688793657483165008220477891165657795370991130049621571296018024473151244133645934474527036999586986167025822136725279937193371754740441054672580698949090001753184120756460213906095016214808694022952125462926723064749843165602676806455422892127315895184999361177818273457487411267361202249199211077047096893084390769717371364712926983658094189799352597890025591918631742646333215131390861394683033459560426169076069975956820583929936363412703289576294472754371390437018695895121815472286321802399078332961670260227479067194286387790119963174510398645051862201355341701794283675147561270398967967757751293218491790274350132917805815210759945541342832536525477662312471488075367589966937667740772776601217822649046019094639040528088741084413305117720868047851038076232402472117720341000924129498499199613452906860821328829458973732398029254812029814835975657480017352)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2317695794469326098465712644826,169491823686779487982210296282384605922,11240621053782447811093171328805146005700256483,2367224277700580852878193599204,310731423965091309408527077,288958509042536836466877158,11463808170202918445131339412938892621760045802,166173459632335415518498164853682610924,93912587194757540707913662391288757839089443414871,20284657932486665673483461647049565,51629137927153621639433284475417640727994400481640562337653651,127827371964683171793900577084419384575218442972351686623796638002497267692469962763281307,20852842742270706388884535071122332,6302385000874493708894405005259012089008718671120962561019,17850659869129711178021373298779132,763345969905183048774807690138302171094157965753459711]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 361955245137368843724554094301203219491104142841710957552944539292360672374072966290953804240210064797381374974494725022765214052039200043241784039812060539854662688766188556912569772004588834750012073823627068370844088810641566771582228101386952070341296692992631016730631508866358694499742136929260606142196525203368644287207573629455722002347505074818250614775612551696554318152396499255931131093989912884561289593471763908816403712707912196966803948593444907431451814976972047203259904819455114344035921783383799411251283837603164449174971806833956347206056098956566024704340240014968981924584598634731172797030381809242040033933133541152851192885929952576469908387904399310415967051092276870991556806817245693847629213070518629957617919783188189922918148072662977260332470424189634082715512127659096814551628830961654207591490000546969152558613618179192799571308474300233667432337192723247033663429201737095831426609273188231694803974665525751435070367594403043850145569762510650903644349082908743033779985676911000210329154832538848761468757779172531689239155920536301253430321373060519088404659375998197222763836560079581532440411743108603799789223208077371931200691320544118423749271328983660756964421534458703216195820630350361643098938333753833796884743852867413886996452936679476646028752734448745864679080319430699841576302752933665028836234754325687641688902084954914510436439201726763861517479305219392050659116306828199868168043487853365939721475729426823670884744391321626170019354063393921532214542719200062117572755004016550159279487274369755686265846284330907360838788832626922347142068935353964547259348804936093447063419485433901789624532526330999273402921737452282684870201803920227791574514967483417524914444841088741002007750361826143213795609651495843822350740763782322606576262400421100122626286917769981639248853762337667863392325741900412422532973494606762207010164670701204300879170623304128297720509524919270623676740528436947696441379006670923451702608437877111155004990505171546805698711717507008512407150499695204884147942485686158171259532345141198036003641745200874168931544409984951410420743405868808817799123391220633698717537118325015669195019375619035662204067773047991855700285672888238160154947358071867888042418713668434956975076055658616161142142687585319465825672715619383863269558936215106208874528275769998143172748552901173556848848125476328627018724647300096743604336876387122010924139827155793276941980194933139619369422194128645788361521709237504690561181343820732767299567228142782958955230715859328612586007153512180894416460957433744719098869804191440612403155802382860496047417809761309279708875055901514994768590935185473902308959929451781612340764453608737216006116779841745264998105925265829660903875696659403364683238523767218504005034420531517340310717257974999429848314567484770503691887093)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1399390645776693680457359937287075021071797]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 438 s10 9216 (Replay.Compact.unpack 438 9216 146044541986624083875992180184262959610794208297412403331526320165136133261469433952684455071115784423530035629918284834618130717699962739093938806158918764216352465233794301418251121258042617481376744808097429321918990842730582690124491425336678338695099298309997492894847427615712039642959539459753091546593025692534692572591027723955124123195098556123650033108562461139371117653636594702480611112436715407892469610419313825467833893788672040561548236965852206862756616446073733526689975719213384241497832388657689403262009829495097034299191227226028175436710048917496009867417551452218067808298811235906261531040781133052187907854768715817340981904905713079329658888665206704021818275034562773026424892289811465387808034129452377068414742957762690461448287574182280325454874073820388749925999219444139596896585141309420403514224516929313449689470656911004740549794034676518802402461949524253214546578126662764809696593287009786241095463950087273546882296784127399664280977642476621623260320591508944899859657961304197061065791489581737280483016702682281221848349863431068240154067430585052273633583123596358611654632193807353294589967081149457112583762378282238324543397219532666052985495682104316423463701079877944996261471362519223408361783875517924583873857805309273002340608286990802504842074765690893843469688198249205226653635533529731483680323177683746972577930878747920222986800373791100740687329513779360638044811737046258834388507297167698570041131241853550581415405185578016814292095718711354298412337530682469114259719957697036465953083873843612300122043323222843193431816915888916056584770493380188889360155734070842447348527221516873207348310160697910569268351250060858414903457238774102223623866805897785543410673971827283744922189357126554969396753930033390198946371112501936276635379926165815060829857035415651342133505532300067459760557102101768224930952385115258160520125056245253405516810578533486356867375117887906959612047975037553123054204284611774769728799273239878328482236172022202046459088306567922759318536606580300632706272060378771468529264367916778777004245870266826382518097637537700691747244809279202127219857337624323279078675923308775160591877709911502903638875136473587972495532071824722641394187531961317529863084053786656538338256608841343135049112224894058538887473981167492315873913562029116678581235002695560318615367581233825290310249426291167677346020260604099292913609865948439364048627879735646777416761684)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284181455509571128116843779289271754066769202473898039941529600 := by
  have h := step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))) 9653
  rw [show get s11 9653 = 231584178528552284181455509571128116843779289271754066769202473898039941529600 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have bit8 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178528552284181455509571128116843779289271754066769202473898039941529600 : Nat).testBit i → i=28 ∨ i=45 ∨ i=52 ∨ i=58 ∨ i=65 ∨ i=113 ∨ i=156 ∨ i=183 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284181455509571128116843779289271754066769202473898039941529600 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284181455509571128116843779289271754066769202473898039941529600 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284181455509571128116843779289271754066769202473898039941529600 : Nat).testBit i.val → i.val=28 ∨ i.val=45 ∨ i.val=52 ∨ i.val=58 ∨ i.val=65 ∨ i.val=113 ∨ i.val=156 ∨ i.val=183 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
