import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 2348851203))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37935634227203) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 108312969388163) (leaf 7231862348606289805445))) (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (leaf 39035280089091))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 22541129293829)))) (.fork (.fork (leaf 22541666164741) (.fork (leaf 22541666230281) (leaf 40134926016521))) (.fork (.fork (leaf 40134926082057) (leaf 79791760533807327459983364)) (.fork (leaf 84122371432581) (leaf 92918464454789))))) (.fork (.fork (.fork (leaf 41232558546947) (.fork (leaf 41232692764675) (leaf 41233498071043))) (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003)))) (.fork (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (.fork (leaf 24740957921293) (leaf 24740957888517)) (.fork (leaf 42334217674757) (leaf 42334217805837))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 81000833945388945089052676) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 95118293049477)))) (.fork (.fork (leaf 112711552966797) (.fork (leaf 1171471) (leaf 25840603766799))) (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)) (.fork (leaf 96217938927759) (leaf 7600842263877932630150))))) (.fork (.fork (.fork (leaf 7600842271574514024582) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)))) (.fork (.fork (leaf 7674638247921714299016) (.fork (leaf 7674638256168252850312) (leaf 1204243))) (.fork (.fork (leaf 14844950634499) (leaf 82814444134824463330082835)) (.fork (leaf 83023128322179) (leaf 85222151577731))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 116008477155459) (.fork (leaf 85222285795459) (leaf 116008611373187))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 46730922074131) (leaf 15944596496389)))) (.fork (.fork (leaf 46731190542357) (.fork (leaf 46730922074117) (leaf 99516071190675))) (.fork (.fork (leaf 99516339626131) (leaf 117110136283283)) (.fork (leaf 99516339658901) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117110136348821))) (.fork (.fork (leaf 117110136283269) (leaf 1237015)) (.fork (leaf 30238247673875) (leaf 47830433718291)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 47832447000599))) (.fork (.fork (leaf 30238650327059) (leaf 47832447049751)) (.fork (leaf 84023517438318590189256710) (leaf 87421443301523))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7896026202252887867526) (.fork (leaf 1253401) (leaf 84626873552489231146975240))) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 119309428007061) (.fork (leaf 119309428072601) (leaf 7969714099905612644488))) (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 32437539397651) (leaf 50031738724379))))) (.fork (.fork (.fork (leaf 32437673615379) (.fork (leaf 50031738740763) (leaf 85232590831888008332066826))) (.fork (.fork (leaf 85232590957989897477251082) (leaf 85232590957989897410068490)) (.fork (leaf 87421711769747) (leaf 102815008792731)))) (.fork (.fork (leaf 120407194837147) (.fork (leaf 102814874558611) (leaf 120407060603027))) (.fork (.fork (leaf 120409073885339) (leaf 102815008776339)) (.fork (leaf 120407194820755) (leaf 120409073901723))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8043618172539877081226) (.fork (leaf 1286173) (leaf 85835946946058649289785356))) (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)) (.fork (leaf 85837127663781805736230924) (leaf 88521223397517)))) (.fork (.fork (leaf 103914654638235) (.fork (leaf 121506840682651) (leaf 121506572230805))) (.fork (.fork (leaf 121506572230797) (leaf 121506840682645)) (.fork (leaf 121506840682637) (leaf 121506572181645))))) (.fork (.fork (.fork (leaf 6936696433977169445004) (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732))) (.fork (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316)) (.fork (leaf 8117414157133615890572) (leaf 1302559)))) (.fork (.fork (leaf 52229017165851) (.fork (leaf 52228882915351) (leaf 86441664369572064459407374))) (.fork (.fork (leaf 105014166282395) (leaf 122606352326811)) (.fork (leaf 87421577519247) (leaf 105014032031887))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122606218076303) (.fork (leaf 105014031999119) (leaf 7010483411371519295630))) (.fork (leaf 8191075032088930599054) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)))) (.fork (.fork (leaf 8191210140627843072142) (.fork (leaf 8191210140077751713934) (leaf 1318945))) (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 53330676293663) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 35736342732817) (.fork (leaf 53330676293661) (leaf 35736342700049))) (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 88521357631641)))) (.fork (.fork (leaf 88521357631633) (.fork (leaf 123705863954589) (leaf 123705863954585))) (.fork (.fork (leaf 123705863954577) (leaf 88521223381137)) (.fork (leaf 123705863938201) (leaf 123705863938193))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123705863905425) (.fork (leaf 8265006124671624741008) (leaf 1335331))) (.fork (.fork (leaf 21442960056323) (leaf 23641983311875)) (.fork (leaf 23642117529603) (leaf 87650737709102135901454371)))) (.fork (.fork (leaf 91820295217283) (.fork (leaf 94019318472835) (leaf 8338730055520019054755))) (.fork (.fork (leaf 1351717) (leaf 24741763391523)) (.fork (leaf 55528088969251) (leaf 24741763391493))))) (.fork (.fork (.fork (leaf 55528357437477) (.fork (leaf 95119098552483) (leaf 99517145063587))) (.fork (.fork (leaf 99517413499043) (leaf 125906229436579)) (.fork (leaf 99517413531813) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (.fork (leaf 125906229436549) (leaf 8412490009117514285188)) (.fork (leaf 1368103) (leaf 30239321546787))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 30239724216359) (.fork (leaf 56628540153895) (leaf 30239724199971))) (.fork (leaf 56628540203047) (.fork (leaf 88859811120685952352403462) (leaf 8486322021408760414342)))) (.fork (.fork (leaf 1384489) (.fork (leaf 57727112241189) (leaf 89462576903014139050622984))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))))) (.fork (.fork (.fork (leaf 128105521225897) (.fork (leaf 8560081976655523119240) (leaf 1400875))) (.fork (.fork (leaf 25841543503907) (leaf 32438747504683)) (.fork (leaf 58827026571307) (leaf 32438613270563)))) (.fork (.fork (leaf 58827831877675) (.fork (leaf 32438747488291) (leaf 58827831894059))) (.fork (.fork (leaf 90068884478223274941366282) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (leaf 96218878664867))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 102815948431523))) (.fork (.fork (leaf 129204227498147) (leaf 129205167038635)) (.fork (leaf 102816082649251) (leaf 129205167055019)))) (.fork (.fork (leaf 129205167022243) (.fork (leaf 8633859947400709554314) (leaf 8633913991695749628042))) (.fork (.fork (leaf 1417261) (leaf 59926403964965)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (.fork (leaf 130304007577771) (leaf 95119232770189)) (.fork (leaf 130303739125925) (leaf 130303739125901)))) (.fork (.fork (leaf 103915460010125) (.fork (leaf 130303739076749) (leaf 6936768500368374268044))) (.fork (.fork (leaf 8707709976289488486564) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1433647) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 97318524510351) (leaf 105015240155279)))) (.fork (.fork (leaf 96218744414351) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806))) (.fork (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)) (.fork (leaf 1450033) (leaf 35737416622125))))) (.fork (.fork (.fork (leaf 62125695688749) (.fork (leaf 35737416622121) (leaf 26941189333009))) (.fork (.fork (leaf 62125695688745) (leaf 35737416622097)) (.fork (leaf 62126769446959) (leaf 35737416605737)))) (.fork (.fork (leaf 62125695672361) (.fork (leaf 62126769446957) (leaf 62125695672337))) (.fork (.fork (leaf 35737416572945) (leaf 62126769446953)) (.fork (leaf 62125695639569) (leaf 62126769446929))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 97318524526761) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 97318524493969) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 132503030833297)))) (.fork (.fork (leaf 8855301943827497320616) (.fork (leaf 8855301943827497287824) (leaf 8855301943827363070096))) (.fork (.fork (leaf 63225878470707) (leaf 63225610002467)) (.fork (leaf 63225610002451) (leaf 133603213615283))))) (.fork (.fork (.fork (leaf 133602810945699) (.fork (leaf 133602810945683) (leaf 133603213598883))) (.fork (.fork (leaf 133603213598867) (leaf 1482805)) (.fork (leaf 101716973740181) (leaf 99517816152213)))) (.fork (.fork (leaf 101716973625493) (.fork (leaf 134702591025301) (leaf 6936804533563976614036))) (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 1515577) (leaf 35737953558569)))) (.fork (.fork (leaf 35737953558553) (.fork (leaf 101716973658265) (leaf 9150449853405433495704))) (.fork (.fork (leaf 1531963) (leaf 67623924883483)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))))) (.fork (.fork (.fork (leaf 94905178124558541550665754) (.fork (leaf 94905178124558541550600218) (leaf 94905178124557991190806554))) (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)))) (.fork (.fork (leaf 9224218816401005428890) (.fork (leaf 1548349) (leaf 35738222026797))) (.fork (.fork (leaf 35738222026781) (leaf 68723839311931)) (.fork (leaf 68723570860077) (leaf 35738221912093))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 68723570745373))) (.fork (.fork (leaf 103916399665325) (leaf 103916399665309)) (.fork (leaf 139100906021045) (leaf 103916399599773)))) (.fork (.fork (leaf 139100906021021) (.fork (leaf 103915996946589) (leaf 139100905971885))) (.fork (.fork (leaf 139100905971869) (leaf 139100905906333)) (.fork (leaf 1564735) (leaf 35738356244535))))) (.fork (.fork (.fork (leaf 35738356244527) (.fork (leaf 35738356244511) (leaf 69823350956091))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 34638576148527))) (.fork (.fork (leaf 34638576148511) (leaf 69823216705591)) (.fork (leaf 34638307647519) (leaf 69823216672815))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69823216672799) (.fork (leaf 105015911243935) (leaf 140200551866543))) (.fork (leaf 140200551866527) (.fork (leaf 140200551768223) (leaf 9371810785588751548574)))) (.fork (.fork (leaf 9371810785588483047582) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712))) (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))))) (.fork (.fork (.fork (leaf 55531042054213) (.fork (leaf 55531042086981) (leaf 55531042021381))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (leaf 125908377247941) (.fork (leaf 125908377182341) (leaf 8412670172896167502018))) (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (leaf 807167736395659413314345648134))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14430052551) (.fork (leaf 15503794375) (leaf 13490512007))) (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862)))) (.fork (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 57729259987013))) (.fork (.fork (leaf 40136939708425) (leaf 48933703852103)) (.fork (leaf 44535120453641) (leaf 57730333745223))))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 114912455614661) (leaf 119310502125765))) (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 128107132035271) (leaf 128107668906183)))) (.fork (.fork (leaf 74) (.fork (leaf 202) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 14698520779) (leaf 13758980235)) (.fork (leaf 15772377291) (leaf 14698504331))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 1679437))) (.fork (leaf 44535388921925) (.fork (leaf 51132727140427) (leaf 59929625469003)))) (.fork (.fork (leaf 51132458688525) (.fork (leaf 130306155323595) (leaf 130305886871749))) (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693))))) (.fork (.fork (.fork (leaf 44535523139655) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (.fork (leaf 43435743043599) (leaf 1712209)) (.fork (leaf 62127843418185) (leaf 62128917192781)))) (.fork (.fork (leaf 62128917192777) (.fork (leaf 62127843385361) (leaf 62128917192721))) (.fork (.fork (leaf 101553310987325458780586000) (leaf 8855446076609906966728)) (.fork (leaf 1728595) (leaf 63227757764691))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63227623530515) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (leaf 133604958691475) (.fork (leaf 133605361344659) (leaf 8043744303020015894674)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))) (.fork (.fork (leaf 9003002017000365523092) (leaf 1761367)) (.fork (leaf 48934106488855) (leaf 47834326425623))))) (.fork (.fork (.fork (leaf 65427317907527) (.fork (leaf 52232641372183) (leaf 103367511432038939215151126))) (.fork (.fork (leaf 135804250415303) (leaf 118211661586583)) (.fork (leaf 135804116066455) (leaf 48934106603545)))) (.fork (.fork (leaf 53332287332377) (.fork (leaf 48933972287513) (leaf 53332287234073))) (.fork (.fork (leaf 123709622509781) (leaf 123709622493385)) (.fork (leaf 119311307448473) (leaf 123709622395033))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9150593986187843141784) (.fork (leaf 1794139) (leaf 52233044189259))) (.fork (leaf 51133398212635) (.fork (leaf 52232909840411) (leaf 122610379350219)))) (.fork (.fork (leaf 121510733373595) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (.fork (leaf 68725718605909) (leaf 68725987057749)) (.fork (leaf 53332555767837) (leaf 68725987057741))))) (.fork (.fork (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 68725718556749))) (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726983244)) (.fork (leaf 105180088500219139439820828) (leaf 139103322218715)))) (.fork (.fork (leaf 123709890977949) (.fork (leaf 139103053766869) (leaf 121510733455517))) (.fork (.fork (leaf 139103053766813) (leaf 139103322218709)) (.fork (leaf 123709890928797) (leaf 139103322218701))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 121510330736797))) (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 1826911) (leaf 69825498701915)))) (.fork (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701855))) (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982))))) (.fork (.fork (.fork (leaf 123710025195679) (.fork (leaf 123710025162911) (leaf 140202833862815))) (.fork (.fork (leaf 140202699612319) (leaf 9371954918371161194702)) (.fork (leaf 1843297) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (.fork (leaf 8302034753247350751392) (leaf 1859683)) (.fork (leaf 63228831637603) (leaf 63229100073059))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63228697403427) (.fork (leaf 106993846205060452603936802) (leaf 133606166798563))) (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 133606435250403)))) (.fork (.fork (leaf 133606435217571) (.fork (leaf 1876069) (leaf 107598678076773038304280644))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678058756990325784612) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))) (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 1892455)))) (.fork (.fork (leaf 57731273252903) (.fork (leaf 61029808136231) (leaf 135805726941383))) (.fork (.fork (leaf 135805189808295) (leaf 1908841)) (.fork (leaf 62129454243881) (leaf 62129454227529))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129454227497) (.fork (leaf 57731139051561) (leaf 62129453998121))) (.fork (.fork (leaf 128108474212521) (leaf 9150666052579048063176)) (.fork (leaf 1925227) (leaf 59930564976683)))) (.fork (.fork (leaf 61030076604459) (.fork (leaf 109412288176133265261609002) (leaf 130307900137643))) (.fork (.fork (leaf 131407411765419) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 62129722712165))))) (.fork (.fork (.fork (leaf 68727060930667) (.fork (leaf 62129722712109) (leaf 68727060930661))) (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 132507057873069))) (.fork (.fork (leaf 139104127639781) (leaf 130307900350637)) (.fork (leaf 139104127639725) (leaf 132507057823917))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590605))) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 8855504637150434525356) (.fork (leaf 1957999) (leaf 69826572574827))) (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 69826572574767) (leaf 110621361574202983892762670))))) (.fork (.fork (.fork (leaf 132507192090799) (.fork (leaf 140203773485231) (leaf 9372026984762097385646))) (.fork (.fork (leaf 1974385) (leaf 62129722695729)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)))) (.fork (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 141303419363505))) (.fork (.fork (leaf 141303419117745) (leaf 114)) (.fork (leaf 242) (leaf 7986913395))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8255348851) (.fork (leaf 7852679267) (leaf 7852679219))) (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896947) (leaf 8255332451)))) (.fork (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330419))) (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16443662563) (leaf 16443662515))))) (.fork (.fork (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747)))) (.fork (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 64329148571733) (leaf 112434676557187076642734132))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (leaf 134706483732693) (.fork (leaf 134706483732661) (leaf 134706483601589)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69826975260775) (leaf 69826975260759))) (.fork (.fork (leaf 69826975260727) (leaf 65428660215863)) (.fork (leaf 65428660084791) (leaf 140204310421735))))) (.fork (.fork (.fork (leaf 140204310421719) (.fork (leaf 9372063017957162926262) (leaf 69827377979507))) (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 69827243696235)))) (.fork (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 67627683504187))) (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139105067229371) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 2072701) (leaf 114852675792889672658419804)))) (.fork (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224653533)) (.fork (leaf 9335178535360133824700) (leaf 2089087))))) (.fork (.fork (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358953199)) (.fork (leaf 141304358953183) (leaf 141304358887647)))) (.fork (.fork (leaf 141304358887615) (.fork (leaf 141304358756543) (leaf 140204310388959))) (.fork (.fork (leaf 9408965512754617893054) (leaf 2105473)) (.fork (leaf 70927023841393) (leaf 70927023841345))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023743073) (.fork (leaf 70927023743041) (leaf 70927023611969))) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926084087873)))) (.fork (.fork (leaf 141304359002353) (.fork (leaf 141304359002337) (leaf 141304224686305))) (.fork (.fork (leaf 9482770506747171700928) (leaf 9482770504547611443392)) (.fork (leaf 3187075) (leaf 3195139))))) (.fork (.fork (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3482023) (leaf 3514795)))) (.fork (.fork (leaf 3547567) (.fork (leaf 3293449) (leaf 3178765))) (.fork (.fork (leaf 3211535) (leaf 3244303)) (.fork (leaf 3293455) (leaf 3326223))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3457297) (.fork (leaf 3391763) (leaf 3211543))) (.fork (.fork (leaf 3227927) (leaf 3326231)) (.fork (leaf 3424537) (leaf 3490073)))) (.fork (.fork (leaf 3244315) (.fork (leaf 3277083) (leaf 3293467))) (.fork (.fork (leaf 3326235) (leaf 3391773)) (.fork (leaf 3440927) (leaf 3359011))))) (.fork (.fork (.fork (leaf 3227943) (.fork (leaf 3375401) (leaf 3408169))) (.fork (.fork (leaf 3424553) (leaf 3457321)) (.fork (leaf 3195179) (leaf 3244331)))) (.fork (.fork (leaf 3309867) (.fork (leaf 3326251) (leaf 3375405))) (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3522861) (leaf 3359023))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3359031) (.fork (leaf 3408183) (leaf 3424567))) (.fork (leaf 3473719) (.fork (leaf 3359035) (leaf 3391803)))) (.fork (.fork (leaf 3440955) (.fork (leaf 3350935) (leaf 3375425))) (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (leaf 3506497))))) (.fork (.fork (.fork (leaf 3522881) (.fork (leaf 3227973) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3293511)) (.fork (leaf 3342663) (leaf 3490121)))) (.fork (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3244363))) (.fork (.fork (leaf 3260747) (leaf 3342667)) (.fork (leaf 3211601) (leaf 3391829))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3424599) (.fork (leaf 3490135) (leaf 3178845))) (.fork (.fork (leaf 3277149) (leaf 3211615)) (.fork (leaf 3244383) (leaf 3277151)))) (.fork (.fork (leaf 3318163) (.fork (leaf 3342687) (leaf 3490145))) (.fork (.fork (leaf 3514795) (leaf 3228003)) (.fork (leaf 3391845) (leaf 3424613))))) (.fork (.fork (.fork (leaf 3539301) (.fork (leaf 3457387) (leaf 3211631))) (.fork (.fork (leaf 3244399) (leaf 3285391)) (.fork (leaf 3309935) (leaf 3375473)))) (.fork (.fork (leaf 3441009) (.fork (leaf 3457393) (leaf 3482023))) (.fork (.fork (leaf 3391859) (leaf 3228021)) (.fork (leaf 3252619) (leaf 3449251))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3391869))) (.fork (leaf 3416479) (.fork (leaf 3473789) (leaf 3539325)))) (.fork (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255))) (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (leaf 1138823))))) (.fork (.fork (.fork (leaf 9664782352) (.fork (leaf 10604306462) (leaf 15033491552))) (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 17046757502) (leaf 10604339230)))) (.fork (.fork (leaf 15033524320) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 86871082516496) (leaf 123154966773776))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136349106503696) (.fork (leaf 86871619387416) (leaf 136349643374616))) (.fork (.fork (leaf 95668115193886) (leaf 100066161770526)) (.fork (leaf 123155906297886) (leaf 136350046027806)))) (.fork (.fork (leaf 102266124582956) (.fork (leaf 136350985551916) (leaf 138550008840236))) (.fork (.fork (leaf 100067235512366) (leaf 136351119769646)) (.fork (leaf 138550143057966) (leaf 125356540198966))))) (.fork (.fork (.fork (leaf 136351656640566) (.fork (leaf 138550679928886) (leaf 139650191573046))) (.fork (.fork (leaf 125356808634426) (leaf 136351925076026)) (.fork (leaf 138550948364346) (leaf 16643981391)))) (.fork (.fork (leaf 16644694136) (.fork (leaf 136353669906516) (leaf 136354475212896))) (.fork (.fork (leaf 139653010145376) (leaf 136354743648356)) (.fork (leaf 138555109113976) (leaf 139654620758136))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 16] (by decide))⟩⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)),⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)),⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [7, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 13] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩,⟨(m.upC 5 1 [7, 13, 21] (by decide)),⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [13, 21, 37] (by decide)),⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩,⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 8, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)),⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [9, 27, 43] (by decide)),⟨(m.upC 11 1 [15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [13, 14, 4, 28, 44] (by decide)),(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),⟨(m.sepC 13 (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.upC 13 1 [12, 15, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 1 [12, 15, 29] (by decide)),⟨(m.upC 13 1 [12, 15, 45] (by decide)),(m.upC 13 1 [12, 9, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 5, 45] (by decide)),(m.upC 13 1 [15, 9, 45] (by decide))⟩,⟨(m.upC 13 1 [15, 5, 45] (by decide)),(m.upC 13 1 [9, 5, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 46] (by decide)),⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 12, 30] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 6] (by decide)),(m.upC 14 1 [12, 6, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 14 1 [12, 6, 46] (by decide)),⟨(m.upC 14 1 [10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 7, 31] (by decide)),⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)),⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),⟨(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 18 0 [19, 22, 26] (by decide)),⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩⟩,⟨(m.upC 18 0 [22, 26, 50] (by decide)),⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩,⟨⟨(m.sepC 19 (by decide)),⟨(m.upC 19 0 [18, 17, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [23, 27, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [16, 28, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)),⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.sepC 22 (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),⟨(m.upC 22 1 [23, 20, 6] (by decide)),(m.upC 22 1 [23, 30, 6] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)),⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [19, 31, 7] (by decide)),(m.upC 23 0 [19, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 23 1 [22, 21, 19] (by decide)),⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)),(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩,⟨(m.upC 25 1 [24, 27, 9] (by decide)),(m.upC 25 1 [24, 17, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 25 1 [27, 17, 9] (by decide)),⟨(m.upC 25 1 [27, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 31, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [26, 31, 11] (by decide)),⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))⟩⟩,⟨⟨(m.sepC 28 (by decide)),(m.upC 28 0 [20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 13] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)),⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 13] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [28, 13, 61] (by decide)),⟨(m.upC 29 1 [25, 21, 13] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [25, 13, 61] (by decide)),(m.upC 29 1 [21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)),⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 26, 22] (by decide)),(m.upC 30 0 [31, 26, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 30 0 [26, 14, 62] (by decide)),⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 34 1 [35, 42] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨(m.sepC 35 (by decide)),⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩,⟨(m.upC 37 0 [36, 39, 33] (by decide)),⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)),⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 35, 55] (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [40, 34, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 0 [46, 34, 58] (by decide)),⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 13] (by decide)),⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 45 1 [47, 37, 13] (by decide)),⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.sepC 47 (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.sepC 48 (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩⟩,⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)),⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩,⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 63, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩,⟨⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 58, 54] (by decide))⟩,⟨(m.upC 62 1 [63, 58, 46] (by decide)),(m.upC 62 1 [63, 54, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 62 1 [63, 54, 30] (by decide)),⟨(m.upC 62 1 [63, 46, 30] (by decide)),(m.upC 62 1 [58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)),⟨(m.upC 63 1 [62, 61, 47] (by decide)),(m.upC 63 1 [61, 55, 47] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨(m.conC 11 (by decide)),⟨(m.bitC 3 4 (by decide)),(m.bitC 5 0 (by decide))⟩⟩,⟨⟨(m.bitC 6 1 (by decide)),(m.bitC 6 2 (by decide))⟩,⟨(m.bitC 6 4 (by decide)),(m.bitC 6 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 7 3 (by decide)),⟨(m.bitC 8 1 (by decide)),(m.bitC 10 1 (by decide))⟩⟩,⟨⟨(m.bitC 10 2 (by decide)),(m.bitC 10 5 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 12 2 (by decide)),⟨(m.bitC 12 3 (by decide)),(m.bitC 12 4 (by decide))⟩⟩,⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 14 2 (by decide)),(m.bitC 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 18 2 (by decide)),⟨(m.bitC 19 0 (by decide)),(m.bitC 19 1 (by decide))⟩⟩,⟨⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 20 1 (by decide)),(m.bitC 20 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 20 4 (by decide)),⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩⟩,⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩,⟨(m.bitC 21 5 (by decide)),(m.bitC 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 26 0 (by decide)),⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩⟩,⟨(m.bitC 26 3 (by decide)),⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 28 2 (by decide)),⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩,⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 5 (by decide)),⟨(m.bitC 33 2 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 35 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩,⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 39 1 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 42 2 (by decide)),⟨(m.bitC 42 4 (by decide)),(m.bitC 45 0 (by decide))⟩⟩,⟨⟨(m.bitC 45 3 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩⟩⟩,⟨⟨(m.conC 4 (by decide)),⟨(m.bitC 46 5 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 48 2 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 49 5 (by decide)),⟨(m.bitC 52 3 (by decide)),(m.bitC 54 1 (by decide))⟩⟩,⟨⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 54 4 (by decide)),(m.bitC 55 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 2 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.bitC 56 1 (by decide)),(m.bitC 57 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 1 (by decide))⟩⟩,⟨(m.conC 7 (by decide)),⟨(m.bitC 61 3 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩,⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 7 0 (by decide)),⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 47 0 (by decide)),⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 7 0 59 0 (by decide)),⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 28 0 (by decide)),⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 59 0 (by decide)),⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩,⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 1 59 0 (by decide)),⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),(m.pairC 59 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [9395408896,36243148801,37316890626,39464439811,43759407108,39464570885,43759538182,43759800327,28589718409225,81366276542474,151735020720139,46182978195468,151736094461965,81369497767950,151742536912911,433245435105296,362878838411281,59379802542101,332092513292310,464033908625432,340889143185433,464034445496346,94567933251612,94568470122525,367281180872734,376077273894943,57720213537,62015180834,53959954467,62015639588,57718050853,62013018150,178140481753128,230917039886377,160547220000810,195734815412267,178140479787052,230921334984749,459649822396462,477242008440879,512426380529712,442056560644145,512428528144434,398961164933269543421546549,58794086454,55033827383,63089512504,63086891065,34536232497912903700539,178141555494972,204530908565565,239718501879870,204529832726591,521224621297728,521223547293761,521227842523203,486039173369924,521223545458757,21745864775,25503961161,29798928459,21206896717,32174977212080062009422,195736424386639,191337304133712,261709271634001,208930563919954,543217001664595,472846644777044,543216462696533,208932176760918,204533591281751,208931637792856,490441517404249,486042931925082,427975384820241810414702683,230925091967068,244119231500381,543222907768926,543220758188127,239722258862176,244120305373281,521231599505506,525629646016611,31947657316,33021399141,31410196582,31408623719,33021464680,31947067497,33020809323,33020285036,33019236461,26576785518,3664450022650534889795930886255,66311590000,65774129265,65772556402,67385397363,66311000180,66310475893,66309427318,67384217719,67383169144,60941766777,60940718202,56645750907,302267762492004626020765820,274909317206141,274909316681854,257312835670143,556418657849472,556418657325185,556418656276610,538822176313475,538822175264900,538817880297605,279307900653702,279307900129415,279307899080840,261711418069129,261707123101834,560817241297035,560817240772748,279309511921805,274910928015502,274910927491215,274910926442640,279308974526609,279308974002322,279308972953747,270508584964244,270504289996949,560818852565142,556420268658839,556420268134552,556420267085977,560818314645658,560818313597083,552017925607580,552013630640285,379611858025047785011482783,25962752060549764190518612958613665,25962752060549764298613802255945891,295012731564574974149791909,196734912055399041382967610202922291367,2505885644570463920013420826793,2525699939344351588941450088619,25962752021863400147132925538177196,25962752021863695240977312612389041,311907879299243541086212275,23909610725211147210932,2416152758,4026765496,6174249145,10469216442,36780085436,38390698174,40538181824,44833149122,3490025668,4026896582,7248122056,11543089354,37853958348,38390829262,41612054736,45907022034,129757137703123,120959970414804,120959969890517,411265941475542,398071264547031,398071264022744,411265404080345,411265403556058,391706724319651455163306203,33650680691584670011612,33650536567599693697245,394124871286943072905269470,33945864629959086248159,191337842970848,186939257491681,472847183614178,481643276636387,468448598135012,481642737668325,226526510551270,235322603573479,222127925072104,508035851194601,516831944216810,503637265715435,516831405248749,25962752060549764190503219527389423,2525699939344351588937154498800,2525699939344351588937154597105,2337514919485463383937099796724,2476167837747515523381427867893,2525699946428766109927489310966,110874169591,379619974628471217820340474,2079954478262363281442927644925,111947911423,102821105920,110876397825,29856974723800339790458176694391042,461828554846805744978694404,473913975381508598435877125,494455678061052546466844935,2525699944067294602927847411977,2416735834053376898483818205450,116243075340,33650536567599694778639,110874038544,229719520423821944277668113,102284431634,3773395991840173693419877044499,696981374102783336584288512231770890440980,113021522197,696979375635865440794415236090395668844824,478750269027835068952154393,27747218134252147839259,470287788290532664729211168,8600633083084023788327799076557091,67797605706495997883648211980384342311,664302963572076130396118206641637491347755,3070244840157428127491185905964,24015492190628864552925920927945005,302266581756288517379789102,111948763439,111950074160,3783299521305122734857978089777,284125610047548079492993331,299846219936483630902153525,2357267556681259363553881133366,1881880445346907620353327534391,299841497570000761255694649,299841498002418893250695482,3169281252668854067275066937659,2525699946428766116524558979389,24339961183164980636176186984206655,114094805312,23762234963962502844738,23762234693481031799109,696981374102783336584288512231770889916743,555392668548685884668290331002590109765961,2476152119350389026202514788682,24501695552863879513411458949484876,29856974740725743986936144111046991,30830530399284500837764638853992784,25151356598886822673028006196384081,86177976658,70456386216624323759461067773664432470,111946928471,86177124696,115170382169,3179184777706134175467579642203,461828554846790351815905629,24177890131257704209623073411109215,116242420064,479948568225676996370370914,479958604479581744309408101,70457359891139638563532955323616924008,110873776489,115168022890,29856974723800339231959038557589868,4248764971648702732978275488109,305895130246575282252058991,25151445798269497118827035401425265,114097164658,227305210955793596409876852,276871759909884336914338166,3783299521305122776637540635007,3783299521305122741453168021888,102821302657,696979375635865440794415236090395400507779,22717170344465971189690463112794502,3763492480381300654491941310856,111947452809,577178715886586468701461814261532128842124,113021063565,3763492480381408776077034000782,374776154674522877107835280,3070166259093691429063660081553,127895220370994013727906730510039206600894300590485,257527913670278155382722968,1383073708244919693518825412262765475565979,114094018972,113020539293,25962752060549764298607203038302622,20528274693986792055417305246896544,24015403004543193405159708329284001,302259497341767517918794146,302259202175810550217937316,25962752021863695240977312612127141,461828554846790343225610662,227301225972649727527653799,29856974723799011120428926998319529,37339633152170875228587,1350402613336522240233946066489203586142638,251480184924657299323392431,25151356598887265412911167240442288,29856974723800044570495402229895601,295005647150034184015810994,23041728506159402222755220095013299,3080149569840360739476367479220,25962752021863695313052503131984309,2505862675569808703868814102966,34831632655246777520568,111949287865,3070233959382329738058779627962,696981374102783355927101626065837685215676,374784271350003903954096574,489630011036498777707057601,3466348180898822679940456747459,3783299521305122770042350178756,361484464525216039005655495,29856974723800339718409370964758984,379620269776376397172642249,299847252287594820502065610,26043881735241000870702729293337041,304674690433802035743035858,23909826915584906826196,127895220419994674564521869248765150071068923040213,36601258895891119215063,2476109802223759500190170059224,2505820363166608626787749040601,305885979580635431469421020,696981373615926245292694270235690526577117,37487062721259958669791,220050178208687569570337248,33059484033738884518370,23909772878986988360163,32321614270791040504293,37191986873674107359719,3763492480381300700669818606056,696970071039894946381681397786508253991401,25962752079892577412450068075024874,3763492480676610709047746138603,37486702611429177889261,459410703171527897864081903,2505892906980809658449489990130,22717170333583424789525594193957363,85080896402675740690495679971961868789,2416724952245188739340851319287,2416724951802412891149093474808,85080896402675740690495677771059335673,5709671416650001142840272022768066078206071290,25962752094399687247816819125555708,374785156793719442012574206,3836152894397854896007806636844285509870162431]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2265704030693863797065259338643083735989664847111135421816847757308189664122350895990163339209978782236992101380066388849957164100004628477200163842208007240184689898258895033111112193828651554235167108595382484188469944870050863850999843720812862543602548491121249813538588468251129717512162115253580972078657035896004710714633567325082232498857602020976854855384483972588163218824447818613392398958351537426043378007619873129494621245410395689205858805102323889945394833631375760400953736806110202062205275033702018170056901767584010798625893341172462469058720123857399243664838994066776148256110897957919165059417954184071332588163317128113498467480289374870930139363664497669146207616156830595928493148367823901462066388582771664602049270667855324688260613368001139869321929501356772492021107361010518917357484850793589592783428207674409496084184403424297225181613470662054841451779765802747080817495484140909537405055169779157160147419638329348757611391126228836730749084607535657237703845811549175272716392460839580393185460859989613708719022826244455883282658630201923635640075123827108683741167940570923401634008278702897118940987521098351851795108337535177263192789642166307228819022908971057653973075413637635113285344323576649616543643685396210562985742649173996307595913590098343929303771684352995559582786273644885830903813469260017592366364071129795302516082820852333273984251262432665114686293625204931123025450215146936528917749883557405899436327469386107744372191327080294157788572574431817354063466328168212215113300505248302873626735468634472534928736500471171498621513410760935680865018453983068083062352016941192274495369860847867158030274280437591943810945683315908691237360450139400352581314946285362379675844871275094830727534137902421246110585198048154208893381298858931547369914936480998881064695881530145207125960736747134476133267117691098747228918118992894649656642722871340905916152164877638592625695481451922763376869956088266762809503100555499180339759043859192186146056397486345053286010684935311486166219943836719380895741584888695941130247123161016592214929252748179743754402941912495183439771216794404165919586540883222587074787672708737315882544484288953536276041429687400891846084801588005540536925978330629392016224814798492458046570637685214437448600094465739557436852007939122199348552068098333383793264091911721190625678765007717467088716167770068831094693852749479728178399462150961472644444086276472516403660820140560387469041054279195376591862568377074537357270369244576697819474196897340188920167034577278240854957830122041212622029677111261834496994808889397580207774997278968620220073007870577049027664149735268308255256512666089224108413503857498266114487088364882391929726928025739423070839130257153909348754468164598754413137036933195939335554585542456940959207168303618092208132269082489892149410255968757280659670078600501470778242982541061391097827144861126011335748098880376410844476932138085441800593880315557452596649759240377021809634389423176929924463081676130597675046974671542391981573688512165855571733480233725400799893734447920609169889334222867432717250992168812527155411193729053985381116320823309369611175502034273713427027229449751362989581619206153680805241524081234422950394846703263890998862466895715130268213171865191605401523040527822254038955814881711888001481195430381564980296938059342938991100126799340346439172641366079218251447363889701603059238187852290314531156082292190392856031933541522163803376086461086852744393765626368851167834940358590653895013579742147565233336599283501816583553986157128144470243908471230018055268408676559439563715674794441750879060168471820021668756282826973625024874467172458504063008947971085577416405884515005804424073199772489428325733106792467766298664174203610496900238787606343375009167024055611243909020248540078369493258170347001728296373308603637585940164636884748652163485654261269658002810473029885719206163542887065855653921760116601940534425771993931018857173826918713023131642983579462705455132145955394530545387793638759416712288249240051238046523066191007308740570727929673160379662866881578269281083079197881498697879993965035464675589661016920950453694375176152334084056832596904782780564996680064704342088352714954938743489385510796710847251426689655158393772199069256171308649021442)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [468280382616925646485327670351186534470144,2515794008853211715218513334786,299847549129044782556647939,2456363213199232814432225333764,3763492480381408751883483222536,3644650234838908650420291539466,32174472690159508328971,34535655966782998516236,34535439789602838221325,31584104809011551474190,33945288085635041661455,360275538129065881879253520,360275537912893099765469713,340930363831959589640278546,340930363327552033328271891,442485446296811935570006549,360275538129070279925764630,336094069753274360757031447,355439244482743809409618457,423142632894712303955415578,423138205676134613663027739,308308554216915279507526173,308303831273901288814711326,305885389230775280165753375,2773092083064675681564833223201,67796956609947007405797159546214552098,493257378863210619048628772,4248735956100614165207198208554,4129915477421837873158001594928,113023029809,4169524719433412293938318610995,105504936500,475112864947218479671546422,475123491568991181428036152,106578022969,106578547258,479959195063670864927068733,3931847489282982182408936886847,484794898125908214825685569,108725244483,108725637700,109799379525,109798986311,109799903816,299848139496921537030394441,299848139496921534882910794,299848139496921531124814411,299848139496921539177878092,299848139496921533272298061,299848139496921541325361742,299848139496921531661685327,2515794007967389640124266189392,36602556090932803670609,30255578934535570723410,34682797512225863111251,4863988760683450966,4863988756925354585,36601475095064464855644,36601475064278139277919,32470161148247404024417,37339633152164432024163,295012731618624756815860325,16876549545730557081346493460517478,302264663006639271734514281,2476144861072528324441068769900,37488252071820866032238,2456355956692439659128314139247,388083340809480362934342257,2525699944067294602927847084658,286545674791597047582167668,34683139858365310702198,2347406355559875410397355840119,302267467019816075650634361,164843420389682744896333561140044632699,63810651965122397204138449283530166911,2179039251643550627919248626305,2476109802223759500195002421890,32764300128355721908868,264782796933714012697236103,308303831273901288814613128,34978161647371867460233,2456291877425353621063954338442,2179001772729533281170834887307,696982703330749378297483459456909171987084,696981374102783355927101626065837685740173,28883389355890008650011861386039955,2416745504574418062178744144533,2228558062140731386156382818966,3763492480381300674281539539609,29856974723800044570495395517993626,2971262829455368706821523378843,305890702469599640033039004,2337458098201018016701543387805,3109858921414632362678089487006,164843257991719150007302556642015187616,1350386662438303636057059380008102185931425,287759176754973586400645794,295011108088942715088802467,295012731672674566862410404,2416724951802412882353000190629,295010370201160965587341990,20122002480990677818005080740991658,2387033729982698209565729755819,34831632655242214118061,25962752096817538851017280992875183,2456336613879325860250185896624,2357267556533577324573147828913,2179001774795568621825156584114,295010370201167567220511411,19797899952564673418709661704131253,23041728512206245164304390127391415,3109856503562993133419739550392,28042438110221288936122,227305653569578170133058236,25680714168521618854591,25962752079892577412441265270198977,1862070986719092325309359887043,3763492480381156550297638572740,67797605706495997293460516603259196102,2357323175976059072650696004298,34481304692310739782954165007094476,62276107467147748232643990811998510291053158996045869745509075,28883300220580402643788181124977364,2515794006491740223627067134677,25962752021863400093087530717975254,2228556853214911784722152952536,23041728512206245164304391738004185,696981372966780223431342817348940668375773,308303831273907890179969758,37634727000958949561055,25962742176372263129399068762051297,5620305079047159135321445132250311042361594597,27599482034482358162150,5709671416650001251754816520731342320740635368,5709671416650001301324402345093825744422081259,374785156793719442013098733,3070240004454149668973682397934,257528946742000473762337520,164840823785654062487844232932213134067,1350365394546893024430634582884320185946869,164839525671818093968869165560489480951,299847252287594820502065912,577178715886279451109385750502753301631738,19797493857452180447155474391044862,3763491271455481086042254512897,631635859755516942799583184777927449514756,696941491907749485809496385997084092306184,443686401555536114834608906,3119763660248158914107237438219,2505892906980809517703680070413,170825919827323707006247409921770132243,3070233959825051595825124315924,305895129976429699126924053,2456268906801565083612946895639,2337458098938887726866921722649,3763492480381156539303864472346,305885979526585640750289691,295005647150023188899533597,3070244839271966386558696985374,25962742176372263129407868882031392,2248773312146818621128288048869790425092906,2079970197102013431823213237036,305893063778893483495559982,85080490189924980418096507144166085423,1272149491666300458289085926913464087531104615779210036,3070166259093691409269766525749,295005647204103770776638262,20122309490118501878728010797683512,284125314881608709078586169,1350385334346132703347064783459481410081594,11062367537365355390794515305992329002464580412,227304768017763046341251902,67797524626382444011397843746247807808,164839444482748884889196634011822986050,264782501767774641478079300,3070196483124643542324197757767,24015373314535170207209913720804169,291385954213784485354705739,25962128094038823589387852846207820,478752777568851908727477070,33507511276721658901699567054590799,3644650234838800546445638767441,11062476438357648722855154062530005076111266644,2456355959792105179449657135958,124241020251881724878482384709882280823702773994338,276871759855834540557341539,253907698650631610280138872415893885798,33797822254624552358760,295005647150023189973275498,2931567749578026543114636858220,7847119553978543295698450590941413391988785671016599556993,299847400960540079474611075,957900334261021177112234153735351757825074358454621095,37634727000954654069676,49819542540862188464179060138872641100503972826997914705105910,159667617012126147971978731778208871051214466160514012713337363311130065189970780012258616993063061227605745671083081855957398412669067858943]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 195109062591815071566806205811493234554609066653573631689584329605817395992778173931514050138827594365933945281830110624057056736770455656309798051997801601555260068346569780182709174261326814582001297339045591911102089639137193252024991841415371507315856077767398404833842009388228720518210732332165254695264525740420970675659535930725816882297382460691564922421734497088917259997379355962793004687496379339385612458871037584268827631347914955778053965777541482031808547003747948056004869686397577730410891376020863588846081020878434621971121983390964878498047771957695488525989890387066193825893596591016920407712966397542307931690306731023504540269779737576166673359007531507922375626875329412710220617154974827556224964185496633472499845054494186847957739456684935821910912018869012276826656668956902314655442888073788698853559803280254273927710184575898982774818909856126531481611400543207125619094421065197319084815132869885130147231300765536750104699035645306897441669959676753072866176310986295635373670857380975106749047956551784838232635743597653910143388952940752194947816476377375553863652806601804393858996972959268601277736184481580238901041555628949584642570830548158370145046888063527153546658225957448764354413920267266393315397359995347353563948476191397951134705300865358561407562780679906903142899059362533730404986938524794467834228839266999206560377425910961135653686667663224201614849538589689849433679881672934864162076904039331935913602094839149565100041158366176987485816425106320058443478878191569476592688954124397008275465682583450585255093443668405966925517268093837615898714239167206962991656976096418023097891124107417603480930244777001213775279839110506652625383230516393779821805019935427424741729994644581303760238961391703003202859518932194041223251683553721527243276340648821323479671409119259590317773165355000029385104890218933243885754768290064749310065261058560403695894126814455474640307324125717010525585740290095155578844008570968196173389682057136861738258491107642861501892189529031897583187169293987083617273640221058830750807242988095809145432798934910233637356190420667482446265588086892641256554012821253853962609764375170700664389632571967807009155693136928357570353402822612025767543728308531634333033348929811414473848039898957990193051021815700567629624201453991800117519560572373868731007840251531124911289882792925404432724050598008802907483781118607153803423849034918157460896345761262400952968497707265828975825499153766889571938820306106673724571655721672953585015107086030838180392383990557214518001066491490862234877170486459483733992363381063204289306391056911643067285428456656021817778903573266972492670221454501186071475696280987660101804038364989311239814279564460121398689649439543834472122171703333394158543771400139061476794868319108103660596105363029077783136449928859833175990594531304439583932600810145469035233093794248350846437793118169987729701184220507490966828622268723939924027678987336956010029068328853717253014081595575215132618033001927242848973584897729450863223187693709274278600955438613289100966772592549122167616400597132350049450962774283401033025572779529595581637529729551675061656280749021320378464359153015292933596956719663842704749668071864294706840226189797631569145064267880375509724203729906107939144957464858075122294896716098962180321711063739091471862057414326178499757066303472760433445801903869933160495251471615137733408693471913975848291616528823865511256214131534418369447775080118838078598323355848555340929675454935807591413074538675565605719995219643071573165690060182622647018655367588921390528544093279657698176798704)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [754365770239901012780273596487279790258885058173375542,25962752021863400093087526422352952,299840317068524611945894969,247857539806734889492550715,555392667169343382335576779598782557099069,1862054061462415769927009309760,307104351286022945397314627,31436639006588096058440,37340461887071689806921,35569556421802632582218,2456268905473309438313311769675,27156868263103848158284,459410703171512495842432077,308308554216915279507199054,264782501767774642820322383,302264662988605082016060496,2951402603913293970901254083665,3525804362961725590651708675154,2268179400643084937144448980051,4209143639198070324804252406868,3525793483957514632296224035925,164839444482748884151254806872333227094,2812711000024906160495431029847,2812711000024906160493820417113,1267792054142494204109090362460,24015492193048044501874462109602909,7789386226204146541703005213365342,1350386662276044353182036272859673884628063,57163132643667681455728475384666264672,70456386216586847059251190246918001761,85075865711395200756815505926088332386,696981374102783355927101626057038639699044,15612209517943605191394862202922440310777484389,15612209523925131172426983630989572082039034982,37339633152170874705001,11062356648329613891050704945646785575979324526,2505890488096026644871816942704,2268132247813176961412035646577,29856974723800044516414816594990194,2505890481159294193659815924851,299840464011891867379537012,2505892904176598281485359748214,691534862065506381993547226121776928298105,299840463885670129385903226,307103758846479370974958715,3109858921414614328486222697596,37191987108970669970558,696982698705854903083654755735878830331008,3070244840157428127491186431105,83086161893841705527436692252888700034,3525797111177911513331960943747,251482546378121309394867333,305895277892620658929308807,2505874764828293120124231488649,430393531643407235837727883,1862074615858022673997233525901,305894244640800547561444495,19797890041790804217986280237175954,17850550900179861893186884204631190,299839283726515924628968600,299834856075577276946224281,164843420389682744896333567739530319004,164843257971913316386040653414412326046,374785747035486605189780640,461828554846755158048347298,168167463885290828205068842364569392292,253901135869125508853240999,3783299521305050719057461843113,2505855422014891020492617421994,1842265156787323341012868404395,2505855422014873001692840203440,2505890487653160568561155708082,3763488851832612035582506210484,3763492480381246611295070229685,3763488851832612105955277444278,379621450331966117467985079,2505885649293406934004113478840,24502408684908899866776931010024634,295005647258153567937762494,302259054493771569484633279,2505890488095828387532166141123,164843257833264035970808989521222046917,2387033729982662174168150742287,91354914815085577664907315382312470371849748616468,742385840961762419908743293957323066958998961084568945,2456299130980271322033142109600,3179184777706134175465432159699,93912765725949021992820585591691815214029710857700,15603949493768053311770379938479237959320598857428249284448493456747247094678962312688,2179039251643496560531780015601,116070898748993955215152627,19148783571140220876688954304927220,308310915688318925056415222,85080896402679367467954523859485955575,14136488675615699802672603162478493900939287905820640478165649531450725887]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 256915756651000314259584481977475726940052289313944401035018020628104610023626219488496038749256720539317429425677545430864026717361941170801454033053336865551714953057890840405928975886415236106828578512339533972723695231593643725530874734029495684832512637787847036565115506222575913430655315489441090743753004375775572181063146504183265241220857867785697354703882107423479828663047577402082393574612038676406799184327544348298504874498696529133144225271532885430027593009315793462261552676667727279890539204608548698294981041359678066508134725860185844871424615359020242294788794048030743917130774352743422029235030331696058346338129416819009540364172221751764076166518433799589054309719297547831059520524012301316616369145065065783922603682586404663695679503245474171853747101655243078252842730167779831030315531915650000783961090304802011176107557803991595187978508003690399438332681372293948017158367077632897288361858300835259479232016566226934357669561500482579140466376432519548320515250101133408251125303551318919097177441438665454657272358697854643743691551248170252619356400875805676601728605095536615950707127243441616751323366612372439760874693736206822709203507395796650773044201673906261474632411624040451003975157647144539655312986214250809951699208264514290076007140447990039279710070681549301578615915562677826385137844302386633033197854929537683874992884269653259621701156851298811096057808726788793534211733357455592675099203046003762809255825389582406059158173565142526390896406273243200480034853500267287760320312815828797149410575164079039150834872829155482596076817519774240121986968267890952711013662597456035266070791772925827360979252083602254702479964112898737041843682914814427642100111817586471659930720451736555182131591768529109562852886534513153760404279298310207846388523775040059566793273182797409084977067965794441723417428410439884920333420118842701173243916598336428428767685065077145701106171581664817907303023883649843710901006441390053671067534241769089931441468564067041728648130246043509345373732977059678268115185145287356969928844817588686034847202979092256319282034931499021399920952800691592782139318116804275890482624013572531403179023715493220579013217585140908683022766520484429693898371946531950172551205409943233901092117904751949562703485717773233756771874774552767096829237375963825948778861324045744465641682333114115805274352657333834380606772985847847719616341585404873002648865996840625934532655806714038771298735768242265226466589162683299397432986747506039491186140844663585921235048931155960738686104762555124879342061429626057612594372314101197498321775974562236149320693934810129008971409413721249909312318923210996630995421865082325827881683452024451061317337079662578562962470579464252109102880957949142941998796512034335547697850495948819629286108125588785085795906738975190867888634205360430389322523610395748199510212757762718364098934194734005622987253677603301443103745855908478761119778195303902289984993408695469257503589873085894122237011573719694701431215069630593727937601080123840643328689327161111682808812765723151816829633125174648997991705337546420091843989400938044156551802422807293424308249948644024104543262657880399687446427579854693092744)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [25513133222168874695677458120313057114057592465028437794133506,85080734143406172115689785660422919685,1350395969873821370035318596316473759372806,227305653569578170133157383,22717170354137377494408116401018376,25962752021863695240961919449339403,4238861446611476667983706723852,3842681952546502449131768649229,94229992974,227304768089831635495458319,305895130102515090966091281,168167463885254556003207769402925389339,305885831952626452662228509,257528946850100063522166303,295005499630151179220686368,93912765725949021587162460976302240700036988409378,85075865770817532749033080858889459249,461828554846766162560095796,1747775317402283200554601264791981019764281,2179039251643928925887216883258,17850382531872038398223483368838717,2505855422015125207673240852031,696982702600533162111968560114199327708740,4090275999424091667344141686343,3070244840157428127488770414152,383170292933779820497694561782765244086701916571965022,29856974723800339592247008747099745,29856974723799454220641849069540963,3109815400085126236027799541352,3109815400085126236027799639657,268405146651481248755062379,2822581878899608025295053919852,3525789855851890215112350799471,24015403058946036131662312263226992,605605139883166880044376828590667811396142599250076459524844459635,473917517606792294112368244,305894834918598698457634423,305894834918607511730525820,78429725772089539681106878219762538146,1350320193898105833318794412369147886442147,1350320193898026597900216473178346660959908,4040936119541529680242276701861,3922093875770133173851960776358,3971611477341548384847925745319,3852769233570151878457609819816,3892383314827284047254381794985,4050839639854515527399782880938,3931997396083119021009466955435,1350320194222664001059068567131459384645293,11061855707484289644271722659039170842006263471,1350320192599952383266509692164102988895920,1350320194222782857811426331300392044009137,3922093876213107206811306268338,1350320193898095935843995355697960357861043,11061823028412633721621803043990693655299266228,1350402613336522240233946066489203585357631,5783356187161425705730529472423903129932750592265282775851173989783373,299840317266700586930935631,2505890487653160537772145776465,227304768017763045266855902,769333376827213950274568567307707248216481006823446495,2337458097758224101338476222432,1388516896563130455956341294404259360282593,3109849250008075445639590811618,25962752079892577376419072032872419,696973396706349789276969820066295390443494,22067737062483081221959263700817896,3070215825937757376390993778666,26861594019615182002156,513810151120622790387406829,299847252377682208361977838,37635321559668350359535,227305210955793597484275696,5709671416650001301315939864410575332089272305,3343342778547469352220942226730700439941915133652240397026546891102200,20122012407481320579512578385516539,742388766552261130051711579369284252020521492106319871]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 743402561414828846237324362202167861792348544920353945386796634267683345608270020177588512219529979911377770713710270234805420937639439386040544842317904569358027397123334387030289045990146112330200652878724899395433979923029361058782335621639392313613634264784362496601540398240557894979616400072831359819505794926235202552812794797789347629844053310153700809710950936440718189652324023961636015912623150704355074710995549994120816027546564433605211072777880883369934173296350674185415476605443421209303588403808774688914035424861449686167303087962408231999845810702287722950939097552682263076891912917488617933961796477966998772726842359485145228130368964705095677570406102627298091463345416531211242322504660075609761086066176547615651780154741798941622628455047561800471640143254533771672987977958310648369631251479969110574042573149395605109652678895811085111076523829431177192692366781643658265128208477496657613082573098780640459884499662978068069897176827170643633001792697495692905567245157648886373099040114247845177996778088552897009835821626072930106535753955107184318516833237088191859063824014613084186053866089905452794067052163283707730096122768047333344007444648968451431123082020585024693601151602561913459639411008538222331987671973210383784290919181218258107320366106194333796687678423811759390999402277977152297080335436875515042042210740967675941092231394474507726118771840790425035066779135698542407689706949155125134529802414446546793963733601919661750452848687861434130901718227666912163813771118877220102886134392090786632286784347719702042664695358740153595824616490492854920160561765053641125448823712970037268435160791023598474885996155191013156269998393401801689229828522969472306183289551239562711687748391261825246022878364817966971123016455412280142664404660148064820310668831355993832529124094872124954320363059037094693410776424040273321218083056107253209141605660897187408130249037569320144892575089803656622751362988278315767312255844068139424937394281272790794922238925694709061084807107651819812736341850401556698020913867657125735676876373078525610006487760099401329286837613330595573684015057621509963202189418915567819611062751429389179967239794912783561695182986916406646719506728231390476376554671086704865922626493270486177922186422663336667518757326877273964409646525956834179909182825745816071380098332979159261341330030921524369374349534287375770529842151957087502212998581067147478053236108964873917341178324396875109059065679676396129241522997568313374506214367964637940340452046230128015789833183540116680912042378281611319531092989822168369520584575688348716448116056818200620968087752032686229376712594137053845792712562171587901388890693425979349560685112919367576351984393324556518670192043357244452548012860650451191748615978337689698490591678795815248644793149488299051044672837907203933280634472951504864768680336794183143031526086146615090370545235619804360965641455005091462767723600357560835848870193716733591545356177090642966869001955987156463694865789538276814551699956407560052280984199902372157299797194179037910656060557500260652305975592617138673061227896564527925568871029802408)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [26714002281350650697765,29856974723800044570495393638946901,696981374102545643634264981916586035648598,222469064811362123680356440,3763492480381408787072150280285,22717170333583424789534391629158494,299840464462251830116391038,22716853391916786698027702912456833,2179001773910124906287098075274,20122468022616926476728328414566539,2248670961509706490331322045985120718821521,769333376827045170220575781829829414411194849790564499,769333376827175838649473422199799350260448648783763605,769333376827208505756697832292291834222762098532063382,31436620998791220074648,27747164064665387047065,227303882646116099047168154,305891440447448977056438427,305890112173789270858406044,20528254868805487775332724320770205,459410260233429169751365791,2931578636846685117654940915872,164842121849948249000298134509711005857,10142353746806848819267174078388386,10142413171556249846133802480867492,9573941134288273868821874663757989,8276074915343749669611879468177574,10385831735697826784416854743259303,85080895838114635157125884663571355816,85080896313541645765621162123046721705,83086648671663730686843616574586755242,33797804233626825136301,92085665312487916599154491758701146271832527902895,9168609895973645505203130618910897,380175310703648249740319280444387830959365997758027957,76738893533598781790229243341108335907884463138305784956098756,36602447800010035337421,29856974723800044444341829394274543,19797979183146072394007623774640371,286548627387671304760989950,11061823035725659793847612214382781674463369474,29856974740725743986942751649831172,164843257833266453970328449129794771207,10385831787687245000189298854500676,138856482705440239831624089187067256615732996512072,3109852884902137712962876283211,605605139883166880044376812261767470751811574472005061377399232928,2505855422015269322861316970917,85080895838114635157125884663303543217,93912542413597389298582393622762402570294598605236,299848582218779310354602421,336095397918854265183115704,70455412472758985807693058785398692281,295005499630151179220654524,147561671156641343425593460808686705087,24340010752750362258767647353641409,90618454270542344164768904158320796238928410712514,305894243776030252389767620,20528254818029717799703176265079237,29856974723800339592255804840253894,3783299521305122776650426030536,24339961177118580614634365438302665,2297828300170289037179321850315,252573441607618231214372233678394137037,46773717306586240691852218624334817233959721376218,1350324183042674301391541647095094547257819,605595495312485939839629280353416983570892698534177569328716782045,14006555826428095419675884380261923514299488734,302259497341767516307954143,84416119897888222538150001747999332834,11062356648329613950476662534659532683267021285,224367935871365806217955583414348256726952635597438479254461143617938493053439]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 6780653506617585591674026445466767820003635393186626548386453459215161891141432264660299883556681418867908635409240717582834014819074191567758023141166287100426526487196475276743781084720422739004236377987750952978010721632486800743453592354932234857556444659919218214995767433911290251329292724856136717916276878417003952913307746920450527803620551003679225945984778253415667117952074954271142242939986048094611837271289926842919410943254509400032005212446606161591845826612260697851614035079733910594956769695045461192916827696288049253288147043904421058128487286604429645672859838931094259321380166303977884447970369167938981340947740595426775597167071730133131606009859976593722681944962057355134904023335243633374594748449812863104546775060868473302682636786144990405260394375098547390485755973061634009544690316442453019127163122026111185222199392872555620331556025001140304761726897775883403681468495266240316602204096528723740521017821112255483526785965468745844658231661593475721199968539068751486339305323248630914934966855709418050050954763746758767242573906177195247383136164997129960819005956214459327700082218043121605466821866274008654442558866391082503669930370309575733445382445125694995438030479890096634074754907762607907479366943841605424168205670495857860921820302829886345771008344354389992928808114794658531431644172341670497444803562956881100244644194573598135634334778339745775223703865045674951507294571929491349456008503577210308868395493324318951065370591410624080296828488445201709217058008971873150122402370388576372492174614182175830879743168542591785332061884501517681765062016132477802077589920609530940496426605023023763796322798362939698583380758501599809200513267777380092581936585901180919483456885044263255461564255030813806299285364639287985234662778755141002026904032778633473723125294448091323448465696986876231444478197196296536187085966753462358826620376745956796551085263702733552464852133933901583620053285806104693711547500056479538635824247367504620770844061647248714815081011357393303654354913607002487310617115847488533131741161990212930842999185184455736857885260442980881886433008684787150725832904405113796419270802133338566067816478510346420129654141756416481654762979679192727498509971890602441042347277654084569021144954461839261217351793519194278319167292313557668177905562039870490228453080301822068642648453429460647721218727178036698784987029106762461272426325897442056214115580678209070779759664856144674325743761864446767858989823908394052263498217851577790023072474061557911991587231462083744685253724820429534687168263398257154799925092245641803203754531359991072503032724334763484126161482912615324896521166279389398642131127184209896996898879326387617697959719678090256896387537059289105781073622041723515487757572959991948823109595687688437294806814968590670504658699718077805601591124282008389212325412079071068738464242339426102038604043590691162789196505191723088882510496371377006756811585277455202054949612050470477531559171222621122551479733334169533631616032330669582323567664980927074313808778385805308588942646744820911135704859252156739759452950452228947127650900223418576757082775665450357298456937939965689196971440)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [422945295861559943644233955854426210510584326877543617768327518745,29856974723799011120373950611495519,3763492480381246631096749005408,379619974628471217819818593,29856974723799454148540266781776488,92085665475824118065518189946520638450265815292523,299846662568260596524948077,2971186667128732985183248456304,2228539928253491229706305444469,227305653569562776970369654,1361294311185114701760650240459165461650040,2416734624242149623488997399164,3070159005391055660314035690114,6964417075428641393206928157983529838569284669926546217612,257528799168047884085926541,769333376827175838649473422180451076784162415641401998,1361294311185114682417689390490142356806287,93912542413597389298443741915050438298081200216720,2525697521345030314090529430161,459410260233473144847768210,25962722369331634563323470496045715,1862087914927247936883016473237,769333376827213950274568567288358974740194773681085078,769333376826974384842034880317867956607431107058899608,290177175950145438522710681,299847400960540072492800666,299841498110558060865264283,299840317122515023129090717,20122477883819966574422865615395486,20122012401437577051273352321571487,290170534095339431124179616,275659882268902548737268385,34535439787401395215010,290170534095326230542195363,299840317122580993826757285,299839727006875037797325478,299839727006927814355458727,299848286512355195747703464,299848581263877637194259113,305894834107862794666121898,769333376827045170220575781810481140934908616648202923,299841498002418893250239148,299843858753279579473189549,299836774915307306667612846,299841202746458109166099119,299841202674382922942126768,299836774987382492891585201,299835004027876230550657714,769333376827208505756697832272943560746475865389701811,164843257991719148088787109981965392565,1350386662438303636055140864561442136136374,494487260724428164965735098,479980150889052614869260987,164839444482739211564052197333053872829,164842121849938576412987464966043212479,20122477881401967199058654446099137,164842121859836052098280516012373056194,20122012400228503639691734960970435,2456349909554476281368231156420,92085665312487915381843476821359279966761492716229,2456291878458371297984558537414,20121972793400063447389961100597959,20122259995491243817059578826595016,34978161645170424453833,51629113491057069754206945857921769607188369911420437671484118,20122418465115489703475776383097560,24339485793635942417332294083844828,20121338872583297283345928731892445,164834008083821288895768195057095678686,164834008044185443874938077931064400607,479980150889202166706477793,489651557446119200104127202,478771225069596334698666724,484815854167669480572197605,475144447610752447174548199,20121338877419590929672398174296808,164834007885729118846535521124386740969,164834008083821284321083779756828564202,20121338877421362069419418204773099,478771225123670312794036972,20121338872583149907635289838459630,1350320193897798779453188448089088276601583,73926408677144394536667093333821734489597862798988204437707504,86178722786328579570807955748198656169758744717533016962407154,164834008044202371345097803776809048819,73926408677144394536667091340547786930410700177738925755112181,164834008153165277747029248094302149366,9024076093919365701669890885851040237708280892773046196983,164834007925348034626426594110577187577,34156746505225290970786595963869947,252573928623278292400632431446867745533,85080895838114635157125880259350731519,24015492190628864552934718363147008,164834008083828544960560119114724416257,164834008083828545255762071887652264708,4233221793421677982875842095204304979888241753223270148812379834456878,3922093875770259316426189216562,3109834742898240070094595463988,25962752060549764190501019967265589,11285527438509498233835089965977350471379852086,164842121859832424878081799957310217019,90623137873548976667540846909508342559408892812095,20122567051774702195179239554816832,2505892906980809647452494666561,2505885652245102108008663391042,164834332741043577488221553512040241988,164834008083804361425644515604314594118,443712376300772088632187719,3070215825937757376390993582921,85080734083975371739830841334800849738,36602484024541598980942,305890554319074137398352719,51628966287656333127904261871909723645292357047454870954875728,6302385010741280043243286318698244988839524908146063874897,284125610047548080298367826,20121388415577329127563277385538387,2228549599512852503118748752725,10385237513598046985390305850465113,33507134947786305012396238086380378,164842852066229718428332432609404689243,85079273245348761317871070309357362012,36602556090932803672925,696962762638935165121800108964654170938206,605595495312506894484863676969286544760083971474923193366898416485,2486041130340668893880459795302,90618766584440904397140292490048504986071949810557,9024180898202135550754950699199444175563294536428258892674,10013596406579386767364153681732567501528430911622418621565105145557635170602871627705884357073804,5709682288401640689646366534165284651285617549,6081322480735799819550209863911028812071974717184117873550,2525666087502454565110855277456,10142323978210235342823097411902353,2773053392567967126222205524882,83085918386032233683047832667863653267,164839525642094233513406392156019891093,5174360963117194438887455758878790776087780249,10385237513598046967382504410749851,3070244839714706269717056494492,40641526692552807558771732460136974097396745094338812108180753392574176163,2080014540567569833150925644613477519563684,15254214270175963456093280316824487,164834576129958822193746354424584838057,3783299521305122719464814517163,305895129976396709213674412,143608950566552842522834103287360293257862721215405,361505420566968507585272750,2456291878458515397782695320495,299846663649124513536056240,299840317068524611945896882,1350395969305913913222625222547218179562419,36602484024541598981046,164177183591027513535765223579480529852,20122596739361774322672202171718604,3464761270430049103763154584490980413254893357437466692182777421929425,85080896313541645322899304354017483730,3464761270430049103763154584534544533860853490457170126889084542819286,7356720942533740093104518939540620721225850716763628051416,2931578636551375060898769279961,430394269459054414750063578,164844312488845610474262333279925246939,299847400960540079474613213,422944492367946053420696499128118730471373615124675010266126916587,17264161148455417179910897979994259659332714997937949232432528754543407250995047665488596733443007618372167803728943932382402245303770111]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 835398319798088821465350566769489780480196997374394011725983276835183311290784372038939372015833527760590528282967684407516147688873871919816252167458750130709098159874261127630612049468172543277920548077416843601613403976028740294741606766551064041457625989326072073448262096775565306021534542667256222655835768847351435737741790095114546988539149699171724552807626365340454177194604202950602916077321826233023890970298593434877141924091240159606221177334365280979783952133996166156959927176692552896639797631764076230777713684188781364685526891224904835708066593975857991994554779664789924441895996749797234174990847965796037719337986043482328665781796963527619666814111039277150648131909079677644969362278615585966699742134146485385040485573522016923822409186710685985946531713137748640588671571307240685444071760750100170210837195330205258200474453987230260954922396087386357271878476585177802609392965740240136470999050847770889450468523087945010382001060683479356471577945850172908794118422469731337189914084341088054966986505047426904789120232248411117926800484115655953510326786396023938940092008723473226533690687941002287009093260540939199870045136504336567061513696357923694840723349451126249924532996996032644857625148620201886454209710969589489894350482514873556734425014573432353335853784657913642871141496893759365353206364123694050263931569417043500159412934784792916794874671857752814520690572276815246353191379185000418737589055245127157908243219345729192522919540801360064992431061088248436930012058124795876419336555951752798409147991512558446934961439943817413197348117253577153559074189142409758656593015626317324097479071442451672186583545178638309732462319852432735625659501108675680073032602736294605442533503544170626261494618759007092020897289077000883988400358938309236357147930975771057607150217876827660422953659022159971363880986770281600964232677285736955013294463199560739771109615128954026197324216085272594711001546762057664247706136451611000923508272971982205816746269597457369819890638788673370368172307987024560590016873083675560381479983729726109495904574219289903101546663336855215168506476528614625768942163601318304460068005492229492432350428560900924550909184222623449704591792644644725947462922463728963538492456217050848250864440198355241179053080381921093394020513261815999068519347779513933978548024653389983296109821396203265959720903724806332141209832737284354872899902919524434657912505274686059389471649543812248988118109409657354822532313918119270000639275473183492084701682075067202706077420710836391479623710457145943937191978544956898182368915108082330634406439985527711085378829209471225037160400245048101000667891404873025502619420773593785829300359115573711126999868728798856154754402475450502299571297857044356075901128531853514238354287974991388216263271087611514912492797166837640260682658920975931907567232551638927295506053049199620324254650864191903111289742099011143649133815988131781913710755001171481058967633189884314000461578166121560987438358809590043564657475090600891270056350198979491461609493047938828671210163218830019856691232237868144236997121454378011560082596315303587277241426373443124587518496330732603868560446974406755211379057519446244798977727152959445651928629449460011508428209682063304358237932785113970221808579472412705650221922431028375984350872052341557331363278908253514773915920079211348951091716781376882358403180056321862612128745598457051458180448654882781685735987376709935083473536716461291065083000629932166282051875305627073160120716739065773676770525036282221928767983505095659677342565031515695091120)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1306842482686674560739539740471879649369160,305889669397868521534168146,769334107578092505422605754302768198814294017549049172,23041728536385499426359923345759573,422944491019293103486713206119274498627669643431874322370315722073,422944491019293103486713206119274904295674804527374486616149368157,769331549905375238123383840862130465062643115251506526,310731423965091309408525663,20528254877272395623007671396605281,3464761277058913738619221714982358449607538569462303183934849981095276,6302382017951302460230340070547091016502216341046936509805,205409857716068844798047349601926434673082975610685543464239974987216984074007416675376502,28383324417874351036458344242211545491289860214702923823249347343930924485,850146744309551061737957313753519138945503899589057992,232516193631226683690666756032197025266136931940092687020175815016457161317886,3343242390314207047327751593970227373916915641847661047577893990768127]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 18280753876658817799271821199890840672154551432536789134473977451841463300482857996086813490025608209948203213109949108561392452894204401015540448045692445584592306521548199514015032394005849046158145589786521346242748909750848587070675787274708564753742367650185817640089064220477193516907160344357823087592568884047828777795461887454466022806841988627701268917905632246952997265497955477460047955659517927727980818748861292367956778256180916437405624776615495678679219440439538747360781449089703128739040274053373589581615710984238878569254538402204361821869154079481772786328303400662085604170833309661878372798908185839292352247109356657061959606626509994504466575107206966237970958824759807661415194798353552017380868959880779220696174530983414363917143135165087719999754439354333223204302143100139468266308146497482409355170096180030351789931377950682800661778006302862165119182477047700748001996389481495257561964398346575776307053231228693316447267131818315477826732689756350517730611325444911167443028134151887829169167802196477539492531666091172456172632304231902375864521611788402561223077603752471015212471288793374351049753301946910784108905207853046885077732019330184131715932623930529102726560130154276633118206259029560400729639447567613406570308580772593587256134797017215653617855567065061117148790148499943650417323647945259070536541735320361360749157365088076347958035900939418945947576828732749509227120504393439572671384050398558642521396916754845463732115835392268498956487620311537986796617117592130692193416225088045919973214356653999339876882859108327885231726982689768110202384391919187946559139665833249780127271394910815777558054450316470349473415739996504253153370059132785707626192177375358679850344278123171820271608657893350545313031988058499351868189900797313858968586959352463802825153868587387231522943337762035747634922556548654196251938126596134018659601682636536697312546509606678239038486184904334217016822352582592533989753350473926366700126886373694820003590838467605704299129710549811393831877219073077486994418774328756284453506535517704827709359819316729231456847813597957560943646483626524237216922107772176780211118291941851284478212481753119437598180518263762343516912634970994425657655430418957598422348122034748282324075487230557133844828410624956180765493626505317019377946362014640501479758628722851847173132167784143660794146154654066841250875505184926919133879987688182450662313621647387697252656991742974239451964069250810598449628232203076782913010132482884780408113245237614588349460276838134458185124985643275070926170705302452114264231656446045435517089401327836997075233139490682094997797243585864468313248023377679175231589545487494109125996034147977095550328431924434308178998713543833624731497196308414200737352122752749502993002248375506820939703472362544500938794366765329307681984)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [93912542713052518410196032627017522178934575505198,299840317194642992893009711,423142632894703492829912880,24339961197672090489566136931360563,299840317122543610431414071,3464761270430049103763154584534545863088849262070874464165511919083324,1350389985346033825144010533003291721604931,6302379022966574193293723525528992810011180138859194523467,20122012411110606921717260605988685,29856974723799011426673701659516750,305894834972659502546689871,769333376827115948952895337010881522853254424436186964,3109815400085126236027799707477,164844069377236189452178335991022231383,3644650234838872595242509934425,3644650234838872560057064103771,20122418490502341547462247667081052,31436620992189586906973,2505862675569754654075947458402,3464761270430196238309259181168951910927834639302744174619683095617381,295005499576070600296898407,20122418460279638833012885954502505,20121338893137988020197964874751851,28383324406358429845567477456970991322643500668352673683716928415607332725,277154422952948692408208216586257211256,13827812346607658502214046374500497129739689851,164834495000326452806584673717125062524,2456368043589344499583877390209,304685907207250112625549186,299848139623059710528987013,20122487838121216371858998300516232,20122567004618920429908718540693386,164834495000326452806584664919958298507,11061850262967878995164601258595747191741259722,26861594224124881772492,164839525701528654468834379579176787919,64484470351368434122408384514969067239743317283802339223773152,3070196483124643542324197957601,769334107756503911528721474450469358989199817888276456,20122418498969544777401103499927529,20122468008104798460431977218973677,1350402616013800313960595282177025650335729,164839444512465489723256056402744319989,302259497323739918826577910,20122567011874984230924302937759735,11062193311462073176189360197153693510642573304,286549955661304589926703097,310731423892980938812465146,232139881090491981160161275,2456343868172419610710168346620,299847992139194518105268221,11062280433053898971227023328616738619737546750,769333376826974388830205893164862336748111017893208063]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1769653560724993166335080798134312972187448570546423268974269919439263857610975380920517919084729040369734496115066690869929094149824745960466079909498386396486338316757167029865309345452751325468759969408263459021443624603753184391926627899225961760954058755544279974336334499908656266616193731986842845623982262228182639214859672408694236453870663882383193408203328053539035299110853933998776995751717394727805960322048994335264228804476346806702958281140729062897781671041599531494289163247120961872298862022687272925908653473714289732819609230002096072983210529692153629274254058022046666115240164181318769128346055439645758252353396025503618669629111718871060084405824144014412175275699598405728678836675004428307061486977645411285819570664009131420266496274068869341232065392948576313955211368310663092484165135812014197961804099401786411619696108849099672792483971161233235765925823425816207130418458405872375454152984985232133145148711771730531449052097465609086041544961929027974110592898505139874490666777477469277895166862245894183935359036657246284327358950969927000815732972423389380845694122762007128607812933651430731651247538419627161018068806161411093908603320563212449119734122855466805125540668205934503398406969779420521531446095986967007513027675506722276132974267018469545397328780475927697355187411192200213950324260427371910195553615968239160871793205449541354924908148741274867402514476870058264251704346985160878818763018999564568702399379065346188778776784095403263203619853244489144521135985457789130167016321339079551154843255597238461430784920488343067594117362511240965154756357184458059681669496591196933036039101811116837886823889431773300817285415821269055672925309228007213528777921300897975459583964065609529066773948744657354943738696782040120331827784636089595462502881979942485068540578729036582794546930084060670563155764411835488984810749590163820561130489850125487512586019644148824669171784289274472951803055911724661275257100974734000359397602476488655082638601594226030610977468837464775825072667800562508644568839342053967241644398734045964052853774536027161422569123250582320963887395888376211868919444408817799292870255440505127538570973004808766890617933968530720930802764979057742043067732870454854267777990873047791475643409281671105844923931775674453164508946036189611273263732865419402524383587686497180493158405783671240501963556467896874981031482980687814660679682676832340244034305787061998678227773376690440176771683462787772101142283547680442668319131629224168098993087497080565950798652251654402256101708750949078783552877451238399386111918054563554841826096377649901521246933415305703245064235252154858595834566742846904391358262568208238095375273240027361755069367860323662067218387789972144278667389954880049343473205198654126181318837855355225909354327715996970505359879910580655541104839459296523613481564874275476277048747842379315030862621463001783579281473875681126618630737145236439493784119820392337982271478691997543469199148379788041585519261060)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [93912854928929815709655029542487332974903950614846,3525793483219680904740319928640,11062498208452303404258849969035896062999929153,478750268451299541000462658,164844068901855122156574792583380083049,6302364036728338949182984663684005239502941099089055752645,2931567749578026538715784061383,26043881732821378235887833511895501,33832327020623619624602995055174095,13203641914912256642042047860971860448208232914,742348935636694313909937727528201759196048934625386963,20122567013084353078645873849410004,7871639447188529528730811881252392055627938911689393349093,5709671412661667801437751461716731398862971371,304685908990675565065708012,51629088956150945916377874309793310580490539155910822878028270,14006555826428095419675884380261888324557971951,1350402616906632428008607967364633316598258,93912542413597389298423894979869824930923807121907,60266257961238225719824226302518918535121379703954168613511670,33507808469375222360948313726886393,310731276319030530442797562,1350395969873821382124133998527605858771454,2456330570283137329244879069695]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 392387955076564468290467083419930141654177321989240534937619873256576041058097107743822173488821492335340771958428550744788735477588093403750087959224970491033615522310818726642257597989761285295297051738565651780105227358586220231632104767249332347859668280462298901807746947617260265454974190834545949484518804624261162558155586026542384694885709655396180287126997830996006223541425211033952674760240027527245054875364986541676704043047322655462839624627328292171443019664457889695476009114999923483083092744404887087409817767994815978691849838423824264264079322644895073585484134364267377435538652966550326139324993280801166810142677929471107527159303156293119881205470442461849503930863813208189531867697463061172630617830900272100255212272680803724304896984053364522645232754297450683727142831906028021134351977862559362201176443719211000850659481868076672254835971626764201378356728996797531229158882752221393388736549480439972147908670802337151528352320335255702105788889372636732578143563523880742592806461512294465234735230478940197394057459949153809545233426095315861268576514606015088509067263721451050993150813715399090177394068262795425361483311010064070580517079766881818291233956334519695209340792353618663745026346919220991001522963793400538167366133771562230215096821858222299363179678997299046633063056639507175796241433714453815623898452395265324591475383594273798933117766255911550758076854735839195343983580865304401676456196919661914353120477858642685027370843511830343511338664868070217005589691946694097513244343308561265444623619301990992845557007038221672504912858471630148123840406895635885248590654114653774525724102513528192326515945587528645329843291100885264342008890652303831054457797123365173387762609329024336917576320348296023876433679183322915625603407391556282584406931149781864625070744797274486136515173535347357570447393733928633484989420276657405359829479791134818478942470286750288571467370583004574213002831733153322317819892445963865870898448965496088508497023883701613307709106148636431154059420008456990248697747753697719249850971679111437436755137643145605337841436503530782520876651455227660279358515625616133903907604480370751677958005911321216085009340161949604520732514406358230487670572227060388645341416910305580611941414789369626344294301836303454374428186936757214203704051102342499404559119060769745986789440779275598667211485009634900148118381204273918082535787907289972848369124938752104097058004630435304130751376895638391519932930192055543852244849091012862221590197211246074236372339396252623983681286044150377678891485592149274442855154322011861730336005163716576497150932339073377751586649008702205576220925332954540411177170330870661466385620379071858473911964653106928734906291866506571101254204775052386352302782287484844108985095063639871399855149620889409659036811604983052342741037341113814)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [90623985519669170762316447491489341849202171716105,299847252287445269740692090,7602081923773674337105258235721325814736472740467206300296,2456299133784500616635266507403,11463933400097337560842760027237874030806508172,93912542413597389298592294723159011046979972407949,6302364036728561962095441172748284264085327086210484511377,11463933400097337560842760027237874035638707198,769331547452238814460086796959552169126668865681794047]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2077719471235310771336921694535065570322128981581972007281821789007733429056646549770683639077883376853840374338759233834847404939701678689144500021294121123776627593223549677347037702249591396641027666285700711305358476611782043368225889570430552570342194185264449731597898758991205682021552343956323062176479836705857375567294591121040807978372570604951065800374519606477229779090940731629239164469711229279990507432232300615347477750911235820050264090957068593676976555351687535190676162979624023074678336829492438852788759013930975226741093508673190408383343140655829978096475644927750030785075928201076957190906932841906073383648864292847162502535093501619920174559217329496458124530687152092805765677489384502737914205890029200940076664185245812769819375650883236825311197994535946468585513385054878153633957182272095941925818859391660364478840869571693427254811447587292367515539927421480592293693639822880811638411909967419654530355733965875521935887544892077578872089399182673614346951074293468546304196566552792216048373059349868477010925263565860812277214152364266220400554570176142307957364573469550850342315976096296198393255760486040536039322145735567015643138730456454467883980415265410163209484616347246625342523003863808791626741824253372199001572147253556116520532652919646595273744835786432731631798067129757623885756168522502542467233596921511338029460415796214054052472627714407191418180855280759919149991850069304647194440440661587680546687814507792871167611200582680309316016367059861758825820168811942320441539731658848734091107365101983015528536421325154175084497021469981407353342011694776181929521906478220944772815988442737443627976841448068178854592208859030885871421310345200474019860178041263515665506503796221290540214542549280394510126990194576629470453496298605481007790478396323678727170438199468454958533114781089919171953687372472603884365422847537907722274399393063461376823228381414561465540423977589753283400693762339115811731517640286169565414154015863506948133421628840346888215369876336086838876845601643776496347713668804817695911855766022637185460787312756340665117704314719740902218361068062489235616877509605042886502698270711702644779446308124912651306458016145594307469748191063048460380858066461101406389597840012891410403317380376444012937409986970950270268922138015835324898678657520161252866392182557688113162343081201339802794407617672048225390193748297293512097796302159968491470582586890198825098592856325345490446319095491279561350263950530486876911027699905988740345800412357525884091956328935780861227396122204085552981971591712017178771901180222327693295485787603406750893373478183748573528409687412058188851017651718424568577291017214370045285425628634528995313154550809947867387571520436771665654079594525001510237726827316519895196120485017276477153948228248012498)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [272038565460624654140482560,3644650234838746474654217839622,526613087308974812042261845430710902959065187498974041980561302544,93912542413597389298423890143132664108752066356241,64283824134396339360627666678553577021365539725344785801192486,2505890480716464216506864772138,42187652886261825237262504704199512855597716565398312044429931251473097799,11463933400097337560842764749730563249577174256,11463933400097337560842760765233843328314025344,11463933400097337560842760027237874031612175746,93912542615051196736965752726253633557163586921910,117296970329205056523406550585508950201423151539677,2986042906932405182360710138491335527189653739634617844329596047179867399414637410086556159108149844760481350492042569215]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1086451488432584831063445991718410823865125832421979741989206259975876580298520099759993124197400988035895585177178978940210893788598353319964611984228980395984423316919901358394000816007332356107101389555187063909455598637157576993570473485402420821600121845123030704916781333870934593270105758059204903477438943643694552118039276971837439647690660163402971577377195709599561429619158666400790972483197570969686002037959341806341373105975294606067329877723019228315541126436305581999332571665086947556163776464134525771538792734536830464888452377146857083432710523529229497827294863087960525114309687228280037762790617049212247377519709152681972134777845756011328395835804831579659279200919947333988190780638062680787898058714177315365682302531324956239345271921109936720623976345539221822992637314255817636249579652769615585384050050244345845474527414238961839157985438565266469707067900927207141130308008167498533630100359453426951719449697209922108953672041732154992114151897612812064474527415053385036577305409784852130563039458701000092141939426099564974819822766710394544597385197849986029651342276999580522131349085728980250065799695061852144157920898781098820754713527107534415777014144859838709199758556522216704191107672037400743172190341900515910410126458881463817534993557518972287977069103662366172960336118099288399094107902024486496844808675933584280923013933027431469316844709258195453292087757617653129101618055841989556348236215432942893764208731100409970349267336817420232322569567353083171316665134995190839085252153540435113526126280857018081830540008740158060158886625288118535031898508467340544711489527354198091964074691793278580791914189830042886388563979644947514915278766786706831146078557707291733433744766580151440263676875094371259279437209220049001617958846326031443744068455897786215915928036621443522666351292662464155594229685635357216163610461079222316671116834197021502799455246194523325183960908625931886494328474985469272011060155501690617272353509128242496932331985006046571986926579765479623171591598717694566501764980106766718662459352793138459518286279199007588786102888274236890935907975119833946818465218225511252584611224909774401896754251286003004234857139280398467068822421322285887180653471570036077012845272850432200197683516067995753556844936911601073716293403259175187095190845188697939789469665520334554367204202228066986531771081238949467063423087760461091678713977539662077750947281697804034522036416463984677605693896356283913814206069519054270453562575929065999409903518035545104974038133436296142419636114363698630613011005795137842357078900660017542786332230155670138273092952836635496667081520430611853277731593188541374548221654250842178716808852411107791764703346510599723838471687654592584205020752723918315241569982807474332305151868144993344861639003944062286009876040228889998787705892381293591741316824828614476981749365849964017100548566)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1399405932629069526470063479887435794785877]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 86 s11 9728 (Replay.Compact.unpack 86 9728 8080101335755343904988438714507199980459170210293251712050739227069231665664077858176700178802505318551410661046821132500894921107558427798512170512233533172800940602155470837788467753088006757525888644476107332110570109918423811169741940536659980882636181880025340612134336040545361753977426203235835328008759259679839817970019851218067631941254221125237173374409373921652420272656524055567587060870843204834669835789068192739968718440927232)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 232036491323215657241801590886380566648245447191616817393052956818410678779904 := by
  have h := step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))) 9813
  rw [show get s12 9813 = 232036491323215657241801590886380566648245447191616817393052956818410678779904 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have bit2 : assign z 90 = true := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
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
  have bit7 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 60 = false := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 124 = false := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (232036491323215657241801590886380566648245447191616817393052956818410678779904 : Nat).testBit i → i=41 ∨ i=65 ∨ i=113 ∨ i=120 ∨ i=157 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=248 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (232036491323215657241801590886380566648245447191616817393052956818410678779904 : Nat) < 2^k := lt_of_lt_of_le (show (232036491323215657241801590886380566648245447191616817393052956818410678779904 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (232036491323215657241801590886380566648245447191616817393052956818410678779904 : Nat).testBit i.val → i.val=41 ∨ i.val=65 ∨ i.val=113 ∨ i.val=120 ∨ i.val=157 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=248 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
