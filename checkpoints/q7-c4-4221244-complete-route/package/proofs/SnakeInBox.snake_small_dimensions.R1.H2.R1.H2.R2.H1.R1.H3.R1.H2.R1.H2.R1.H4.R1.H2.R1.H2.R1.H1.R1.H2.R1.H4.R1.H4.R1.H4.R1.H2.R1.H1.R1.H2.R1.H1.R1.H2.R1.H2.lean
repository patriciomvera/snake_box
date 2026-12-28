import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit003456
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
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
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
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
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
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
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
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
end Cert003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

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
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2080702 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126453501706256) (lf 57349) (lf 57349)) (lf 127005338443943) (lf 119311039013061) (lf 7047028777)) (node (node (lf 9887797121271134789636) (lf 15435874339) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 16040452263) (lf 101553310987325458780586000) (lf 62129856946257)) (node (node (lf 1302681) (lf 126457259802696) (lf 1302681) (lf 1302681)) (lf 12685107355) (lf 16846135515) (lf 2072827)) (node (lf 35736342749201) (lf 1153027620231151776) (lf 123710025113761) (lf 3227925))) (node (node (node (lf 13221568645) (lf 125354526933016) (lf 13221568645) (lf 13221568645)) (lf 792726454291169416) (lf 1794253) (lf 893035)) (node (node (lf 113811198713999) (lf 131952670539816) (lf 113811198713999) (lf 113811198713999)) (lf 97318390276241) (lf 132505178546321) (lf 9445818464107210014896)) (node (node (lf 2214797321) (lf 14362173526) (lf 2214797321) (lf 2214797321)) (lf 95507501207548606221221916) (lf 68725987057693) (lf 139104664527069)) (node (lf 106113677910173) (lf 55531042054213) (lf 6913040483) (lf 3277107))) (node (node (node (lf 1368199) (lf 123155772080156) (lf 1368199) (lf 1368199)) (lf 1532079) (lf 14832771277) (lf 110016824881924623630434348)) (node (node (lf 3422724115) (lf 13087801408) (lf 3422724115) (lf 3422724115)) (lf 1482931) (lf 51132995510293) (lf 4501537042519412064306)) (node (node (lf 837756402579759250) (lf 15772467302) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100905906333) (lf 1826911) (lf 2105473)) (node (lf 123708011454609) (lf 56630687899719) (lf 9003056068993060733092) (lf 3195211))) (node (node (node (lf 110510650499207) (lf 123155906297886) (lf 110510650499207) (lf 110510650499207)) (lf 15906218149) (lf 14966989007) (lf 1957999)) (node (node (lf 46732801122309) (lf 15033172035) (lf 46732801122309) (lf 46732801122309)) (lf 1098981675319574676) (lf 999917878962176198) (lf 958517)) (node (lf 52228882915343) (lf 1564859) (lf 14967070935) (lf 17248821441)) (node (lf 125906229469349) (lf 7896134315035445444742) (lf 1071983720075411622) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 85772107743256) (lf 1106053) (lf 1106053)) (lf 11745419399) (lf 7969930299079227113608) (lf 132506789404873)) (node (node (lf 112710479093893) (lf 98967321215016) (lf 112710479093893) (lf 112710479093893)) (lf 26941189333009) (lf 114912858284177) (lf 4722875449008145956912)) (node (node (lf 1761433) (lf 138551887888456) (lf 1761433) (lf 1761433)) (lf 9224227824150620029082) (lf 14698569883) (lf 2056379)) (node (lf 35736342732825) (lf 1597507) (lf 123709890961569) (lf 3326241))) (node (node (node (lf 13221666949) (lf 131951596797976) (lf 13221666949) (lf 13221666949)) (lf 1044931881915957384) (lf 1925327) (lf 1941739)) (node (node (lf 1771031555610981269512) (lf 13087703092) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 132503030833297) (lf 8855378520966094717072) (lf 9445818463007429755056)) (node (node (lf 14563877013) (lf 125359358771296) (lf 14563877013) (lf 14563877013)) (lf 103916399665309) (lf 139103322218715) (lf 9445872513900345000124)) (node (lf 123705863954585) (lf 55531042021381) (lf 1876069) (lf 3309885))) (node (node (node (lf 13745036271623) (lf 15771861020) (lf 13745036271623) (lf 13745036271623)) (lf 1417261) (lf 13758931085) (lf 132507057823917)) (node (node (lf 1269907) (lf 123158187999296) (lf 1269907) (lf 1269907)) (lf 1466515) (lf 4280059003001081724948) (lf 2007219)) (node (node (lf 51129237069845) (lf 16108052592) (lf 51129237069845) (lf 51129237069845)) (lf 1564735) (lf 53332690001951) (lf 70926889525345)) (node (lf 319523) (lf 56630151012359) (lf 61029808365639) (lf 3178833))) (node (node (node (lf 84122371432581) (lf 15771877406) (lf 84122371432581) (lf 84122371432581)) (lf 8707709976289488437388) (lf 13893165199) (lf 16175194343)) (node (node (lf 99516339626131) (lf 876611) (lf 99516339626131) (lf 99516339626131)) (lf 1564839) (lf 123709622395033) (lf 7852433461)) (node (lf 10805829787) (lf 1564831) (lf 8265145767599913156766) (lf 141303419248833)) (node (lf 125905692565637) (lf 1646665) (lf 57731273498697) (lf 83572547584016)))) (node (node (node (node (lf 1597587) (lf 98966247473176) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 8560262142083443753096) (lf 132506789388457)) (node (node (lf 918828892453732493) (lf 109962437656616) (lf 918828892453732493) (lf 918828892453732493)) (lf 62126769446929) (lf 123709085556937) (lf 132507192074449)) (node (node (lf 14429708423) (lf 15435874388) (lf 14429708423) (lf 14429708423)) (lf 68723570860085) (lf 68725987057755) (lf 4722929499901061333084)) (node (lf 53330676293661) (lf 811075) (lf 141302345375905) (lf 3326245))) (node (node (node (lf 2617319431) (lf 92369446043676) (lf 2617319431) (lf 2617319431)) (lf 483375) (lf 1679437) (lf 1941613)) (node (node (lf 114910844559497) (lf 123157382692916) (lf 114910844559497) (lf 114910844559497)) (lf 132504104607889) (lf 6107603027) (lf 1007735)) (node (node (lf 972865490711117960) (lf 131956428636256) (lf 972865490711117960) (lf 972865490711117960)) (lf 106115557138589) (lf 123709890863261) (lf 17248936127)) (node (lf 106113677893785) (lf 112713432342661) (lf 4280131071041755430980) (lf 3195205))) (node (node (node (lf 13745036271621) (lf 92369580261406) (lf 13745036271621) (lf 13745036271621)) (lf 7315234853) (lf 8707854109071898083468) (lf 139104127590605)) (node (node (lf 46730922074131) (lf 15772155968) (lf 46730922074131) (lf 46730922074131)) (lf 4094074901) (lf 51682885648454) (lf 1859795)) (node (lf 121506840682645) (lf 12953575611) (lf 12913153249393756454942) (lf 8657969217)) (node (lf 55528894308389) (lf 118211393167559) (lf 4353927054535982366758) (lf 3228003))) (node (node (node (lf 110511187370117) (lf 12080021539) (lf 110511187370117) (lf 110511187370117)) (lf 7449468967) (lf 1712209) (lf 16175194287)) (node (node (lf 99516339626117) (lf 16107044931) (lf 99516339626117) (lf 99516339626117)) (lf 434217) (lf 123159866572952) (lf 974951)) (node (lf 8191210140627843104910) (lf 106115691421873) (lf 576514084926357584) (lf 3227907)) (node (lf 1026919682362613892) (lf 468414498119122952) (lf 7047274569) (lf 98965710602256)))) (node (node (node (node (lf 4630814725) (lf 109961363914776) (lf 4630814725) (lf 4630814725)) (lf 128104447402149) (lf 745539) (lf 1080992019110461608)) (node (node (lf 43432789811215) (lf 125355600674856) (lf 43432789811215) (lf 43432789811215)) (lf 106114751783057) (lf 123709085556881) (lf 141303419347121)) (node (node (lf 1253401) (lf 16912449620) (lf 1253401) (lf 1253401)) (lf 68723839311901) (lf 53332555767885) (lf 4612235521360850026556)) (node (lf 53330676293649) (lf 1859779) (lf 9445746397716005126304) (lf 3326247))) (node (node (node (lf 1122439) (lf 13087506460) (lf 1122439) (lf 1122439)) (lf 10994736881380318609442) (lf 6241755205) (lf 68727060930605)) (node (node (lf 7674638256168252850316) (lf 15772057652) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8855301943827497320592) (lf 14698602707) (lf 1007699)) (node (node (lf 102815008792731) (lf 15772450916) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472861) (lf 1008927827197264028) (lf 140754267521214)) (node (lf 123708011454621) (lf 1026932878448541828) (lf 130307497681061) (lf 3211591))) (node (node (node (lf 40134926082057) (lf 13087522846) (lf 40134926082057) (lf 40134926082057)) (lf 12685025453) (lf 6375989319) (lf 9298240007368016167084)) (node (node (lf 46730922074117) (lf 688195) (lf 46730922074117) (lf 46730922074117)) (lf 134702859460773) (lf 14564384979) (lf 2007157)) (node (lf 8117414157133615939724) (lf 106115691307167) (lf 123710025162959) (lf 17249050849)) (node (lf 99517413531813) (lf 127007083520135) (lf 1071984270166999238) (lf 3285391))) (node (node (node (lf 110512261177481) (lf 688163) (lf 110512261177481) (lf 110512261177481)) (lf 11879702671) (lf 62128917192777) (lf 131407143362735)) (node (node (lf 10671562899) (lf 13422461000) (lf 10671562899) (lf 10671562899)) (lf 335897) (lf 6376087635) (lf 2056315)) (node (lf 35736342749213) (lf 106115557105825) (lf 123710025212121) (lf 3350935)) (node (lf 56628003282983) (lf 110514274869385) (lf 7047258185) (lf 9664364560))))) (node (node (node (node (node (lf 286725) (lf 15771762704) (lf 286725) (lf 286725)) (lf 11342766215) (lf 114912455598217) (lf 132506789404901)) (node (node (lf 86321394720901) (lf 1925155) (lf 86321394720901) (lf 86321394720901)) (lf 16040583343) (lf 101553901283135817486237712) (lf 4722875450107926216784)) (node (node (lf 14429708441) (lf 13422649416) (lf 14429708441) (lf 14429708441)) (lf 16845873339) (lf 14832853147) (lf 16980599003)) (node (lf 53328528793617) (lf 9445602264933595480224) (lf 141302345490593) (lf 3293461))) (node (node (node (lf 11074117765) (lf 126454038577176) (lf 11074117765) (lf 11074117765)) (lf 1044931881915957412) (lf 1925325) (lf 909419)) (node (node (lf 927837190414786694) (lf 138549740404776) (lf 927837190414786694) (lf 927837190414786694)) (lf 132503030833321) (lf 132506252353681) (lf 8892402629997261095088)) (node (node (lf 17593863929864) (lf 15772336214) (lf 17593863929864) (lf 17593863929864)) (lf 106115557187765) (lf 68725718556749) (lf 139104127525053)) (node (lf 123705863954589) (lf 46734143692805) (lf 106993846205060452603936802) (lf 3309875))) (node (node (node (lf 1630343) (lf 125354795368476) (lf 1630343) (lf 1630343)) (lf 1925295) (lf 15906513101) (lf 110016824868412175078228012)) (node (node (lf 369322658980069395) (lf 109964048269376) (lf 369322658980069395) (lf 369322658980069395)) (lf 12550840499) (lf 522468140014780484) (lf 2056437)) (node (node (lf 981871590655615122) (lf 131956831289446) (lf 981871590655615122) (lf 981871590655615122)) (lf 7084401006900703232156) (lf 53332690034775) (lf 8658067569)) (node (lf 7084274890716363292816) (lf 47833655336967) (lf 9003074083391570215076) (lf 3244363))) (node (node (node (lf 92919001325703) (lf 125354929586206) (lf 92919001325703) (lf 92919001325703)) (lf 12684992653) (lf 16040730831) (lf 62129856897103)) (node (node (lf 83417800140907063963435012) (lf 15033983072) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1098977826827436180) (lf 123709622509769) (lf 8389566565)) (node (lf 279240771163602958) (lf 12819325087) (lf 14967070879) (lf 141304224686305)) (node (lf 125905424130181) (lf 8486430125394151096454) (lf 1908841) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 86871619387416) (lf 1204357) (lf 1204357)) (lf 15503581351) (lf 8560226109437932765320) (lf 132506789404841)) (node (node (lf 112711552835717) (lf 105564391079976) (lf 112711552835717) (lf 112711552835717)) (lf 62125695688745) (lf 132506252353743) (lf 132507192107217)) (node (node (lf 1302675) (lf 14362001492) (lf 1302675) (lf 1302675)) (lf 1548349) (lf 9224371956933029675162) (lf 16846119099)) (node (lf 53328528777241) (lf 565315) (lf 141302345474257) (lf 3227941))) (node (node (node (lf 13221798021) (lf 138548666662936) (lf 13221798021) (lf 13221798021)) (lf 1044931881915941000) (lf 1794243) (lf 1958123)) (node (node (lf 2951695233922430500872) (lf 109963242962996) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 106114751733905) (lf 8855446076609906966672) (lf 1007733)) (node (node (lf 10805780617) (lf 126458870415456) (lf 10805780617) (lf 10805780617)) (lf 139100906021045) (lf 123709890977949) (lf 9445872513899808129212)) (node (lf 106113677910161) (lf 97926090784102505085681668) (lf 59930162520133) (lf 3326269))) (node (node (node (lf 22541129293831) (lf 131951865233436) (lf 22541129293831) (lf 22541129293831)) (lf 4094042157) (lf 15906611405) (lf 139104396091597)) (node (node (lf 1728659) (lf 125357211287616) (lf 1728659) (lf 1728659)) (lf 12550824083) (lf 522468140014665748) (lf 2056419)) (node (node (lf 33537319477269) (lf 16912449643) (lf 33537319477269) (lf 33537319477269)) (lf 35738356146207) (lf 53332689936415) (lf 70926889525313)) (node (lf 417827) (lf 56630687883271) (lf 4353927054535982596166) (lf 3211601))) (node (node (node (lf 92918464454789) (lf 131951999451166) (lf 92918464454789) (lf 92918464454789)) (lf 1433647) (lf 16040845519) (lf 132507192058063)) (node (node (lf 86321931657349) (lf 1925187) (lf 86321931657349) (lf 86321931657349)) (lf 12752142502) (lf 123159866687688) (lf 16980549861)) (node (lf 14966595743) (lf 12819226783) (lf 1843297) (lf 1157563658807279808)) (node (lf 125906229436549) (lf 44535120453701) (lf 57731273498665) (lf 85771570872336)))) (node (node (node (node (lf 106662426886276) (lf 105563317338136) (lf 106662426886276) (lf 106662426886276)) (lf 3837138962656239321096) (lf 745549) (lf 128108474212521)) (node (node (lf 918828892453707908) (lf 11274977320) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751783081) (lf 132505178579145) (lf 132507192074417)) (node (node (lf 1761439) (lf 876628) (lf 1761439) (lf 1761439)) (lf 68723570860061) (lf 53332555816989) (lf 4722929499901061333052)) (node (lf 35736342700049) (lf 1614019) (lf 9445746397716005191888) (lf 3227943))) (node (node (node (lf 4764803079) (lf 98966515908636) (lf 4764803079) (lf 4764803079)) (lf 876591) (lf 5436448837) (lf 68727060930661)) (node (node (lf 6493974569610265067656) (lf 125356405981236) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7084346957107568115856) (lf 5704933395) (lf 974931)) (node (node (lf 32437673631771) (lf 138553498501216) (lf 32437673631771) (lf 32437673631771)) (lf 139101174472885) (lf 139103322218653) (lf 17248805055)) (node (lf 123705863938201) (lf 125907571875973) (lf 4280131071041755430948) (lf 3227973))) (node (node (node (lf 40133852209157) (lf 98966650126366) (lf 40133852209157) (lf 40133852209157)) (lf 4094009357) (lf 5436465223) (lf 139104127590573)) (node (node (lf 46731190509587) (lf 131954281152576) (lf 46731190509587) (lf 46731190509587)) (lf 33538661720085) (lf 64877494984786) (lf 1859763)) (node (lf 6936696433977169445004) (lf 12953575599) (lf 123710025195735) (lf 8657838145)) (node (lf 55528894341157) (lf 127007486189767) (lf 131407277777063) (lf 3178861))) (node (node (node (lf 110512261111941) (lf 12885426211) (lf 110512261111941) (lf 110512261111941)) (lf 7449600047) (lf 62128917192783) (lf 132507191861423)) (node (node (lf 702645114753925252) (lf 16107724912) (lf 702645114753925252) (lf 702645114753925252)) (lf 434201) (lf 1794139) (lf 974935)) (node (lf 1318945) (lf 106115691421857) (lf 576514084926357536) (lf 3252619)) (node (lf 1026919682631049348) (lf 468418346611163144) (lf 7047274537) (lf 105562780467216)))) (node (node (node (node (lf 9463472261) (lf 10201235480) (lf 9463472261) (lf 9463472261)) (lf 97318121824393) (lf 12175328519692063703106) (lf 1049465172316979368)) (node (node (lf 9961593105864873598982) (lf 126455112319016) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 132504104607919) (lf 132505178579089) (lf 132507057660081)) (node (node (lf 18143619751945) (lf 123159664394326) (lf 18143619751945) (lf 18143619751945)) (lf 68723570810925) (lf 68725987057749) (lf 4722929496601989447740)) (node (lf 87045020344130017658339344) (lf 1613893) (lf 9445746397715736690848) (lf 3162411))) (node (node (node (lf 11208302727) (lf 109961632350236) (lf 11208302727) (lf 11208302727)) (lf 1433773) (lf 7315497029) (lf 68726792429645)) (node (node (lf 7674638256168252850312) (lf 131953475846196) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1466419) (lf 14430134419) (lf 1007667)) (node (node (lf 120407194837147) (lf 131956697071716) (lf 120407194837147) (lf 120407194837147)) (lf 103915996946589) (lf 1135030266232520860) (lf 140754267390142)) (node (lf 106113677861009) (lf 1630279) (lf 9003074085041039229124) (lf 3227975))) (node (node (node (lf 79791760605869319544422404) (lf 109961766567966) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 15906250925) (lf 7449731143) (lf 8855504637150434525356)) (node (node (lf 46732801155093) (lf 1597524) (lf 46732801155093) (lf 46732801155093)) (lf 134702322458773) (lf 122610110881991) (lf 1024117)) (node (lf 8117414157133615890572) (lf 12953575599) (lf 15101321431) (lf 17249050817)) (node (lf 95119098552453) (lf 127008023109831) (lf 1071984270166999206) (lf 3309935))) (node (node (node (lf 110512261243017) (lf 14362001443) (lf 110512261243017) (lf 110512261243017)) (lf 16040468655) (lf 53331750363153) (lf 16040714415)) (node (node (lf 1253523) (lf 117661166649416) (lf 1253523) (lf 1253523)) (lf 8254890043) (lf 8255168603) (lf 8389615707)) (node (lf 53328528793629) (lf 141300197728433) (lf 123710025212065) (lf 3227913)) (node (lf 10846892702916925472774) (lf 119311039013063) (lf 7047258153) (lf 117657408552976))))) (node (node (node (node (node (lf 155655) (lf 131951059927056) (lf 155655) (lf 155655)) (lf 15503532199) (lf 128107668971721) (lf 128108608659657)) (node (node (lf 95118293082253) (lf 16107044899) (lf 95118293082253) (lf 95118293082253)) (lf 16040452239) (lf 123709085573321) (lf 4722875450107926216752)) (node (node (lf 1253511) (lf 15772221512) (lf 1253511) (lf 1253511)) (lf 12819325083) (lf 14967070931) (lf 16980598971)) (node (lf 53330676293663) (lf 1153027620231053472) (lf 123709890961617) (lf 3326229))) (node (node (node (lf 13221601413) (lf 10201423896) (lf 13221601413) (lf 13221601413)) (lf 8560081976655523119240) (lf 1695939) (lf 876643)) (node (node (lf 927837191354310790) (lf 105565196386356) (lf 927837191354310790) (lf 927837191354310790)) (lf 106114751766673) (lf 8855446076609906966728) (lf 9445818464107209818288)) (node (node (lf 10805780629) (lf 131955757547606) (lf 10805780629) (lf 10805780629)) (lf 106115557187741) (lf 51132995575837) (lf 9445872513900345131228)) (node (lf 88521357598865) (lf 55530236715013) (lf 15504023779) (lf 3178813))) (node (node (node (lf 13356032135) (lf 126454307012636) (lf 13356032135) (lf 13356032135)) (lf 1925307) (lf 14832738501) (lf 139104396091621)) (node (node (lf 1220755) (lf 12885590080) (lf 1220755) (lf 1220755)) (lf 12148170899) (lf 522468140014780436) (lf 2007267)) (node (node (lf 981886983952621714) (lf 138553901154406) (lf 981886983952621714) (lf 981886983952621714)) (lf 9298023808194401632412) (lf 53332690034719) (lf 8658067553)) (node (lf 8264866511433774596240) (lf 56629748359175) (lf 9003074085041038983332) (lf 3293515))) (node (node (node (lf 110511187370119) (lf 126454441230366) (lf 110511187370119) (lf 110511187370119)) (lf 15906349229) (lf 14966972615) (lf 62129856897071)) (node (node (lf 86321931657363) (lf 15302418532) (lf 86321931657363) (lf 86321931657363)) (lf 9002857884217955877012) (lf 123709622509721) (lf 8389566549)) (node (lf 423372451981025306) (lf 12819226783) (lf 14967038159) (lf 141304224686273)) (node (lf 99517413499013) (lf 8486466154191170060422) (lf 62129454243941) (lf 3277179)))) (node (node (node (node (lf 1597573) (lf 10200834072) (lf 1597573) (lf 1597573)) (lf 15503515783) (lf 8560262138234951729288) (lf 128108608430249)) (node (node (lf 112711552966797) (lf 11274838056) (lf 112711552966797) (lf 112711552966797)) (lf 62125695688721) (lf 123709085573265) (lf 132507192107185)) (node (node (lf 1761427) (lf 15033172052) (lf 1761427) (lf 1761427)) (lf 35738222026781) (lf 1810525) (lf 2072701)) (node (lf 35736342732817) (lf 581699) (lf 123709890896033) (lf 3260709))) (node (node (node (lf 7231862348606289805445) (lf 86871887822876) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 385069) (lf 1925339) (lf 1925347)) (node (node (lf 114910844559503) (lf 12080283700) (lf 114910844559503) (lf 114910844559503)) (lf 132504104607913) (lf 1728595) (lf 958563)) (node (node (lf 14563942553) (lf 15033262176) (lf 14563942553) (lf 14563942553)) (lf 139100906021021) (lf 139103053766813) (lf 9335178535360133824700)) (node (lf 123708011454623) (lf 97926681079912863791333380) (lf 59930430971973) (lf 3350935))) (node (node (node (lf 40133315338247) (lf 138548935098396) (lf 40133315338247) (lf 40133315338247)) (lf 7315267629) (lf 14832738445) (lf 139104396091565)) (node (node (lf 14161240211) (lf 126456722931776) (lf 14161240211) (lf 14161240211)) (lf 1482805) (lf 1761367) (lf 2056403)) (node (node (lf 88521223397525) (lf 16913358972) (lf 88521223397525) (lf 88521223397525)) (lf 12953575611) (lf 52232909938719) (lf 70926889394241)) (node (lf 811043) (lf 98530627489893313900199942) (lf 4353927054535982596134) (lf 3211615))) (node (node (node (lf 110510650499205) (lf 138549069316126) (lf 110510650499205) (lf 110510650499205)) (lf 3288719399) (lf 16040714383) (lf 132507192058031)) (node (node (lf 99516339658901) (lf 1597547) (lf 99516339658901) (lf 99516339658901)) (lf 532533) (lf 123159866687640) (lf 16980549813)) (node (lf 10671579279) (lf 1581121) (lf 53332690051153) (lf 3162371)) (node (lf 810742502202318980) (lf 40136939708425) (lf 7584161895) (lf 86871082516496)))) (node (node (node (node (lf 1089541) (lf 10201096216) (lf 1089541) (lf 1089541)) (lf 97318121824421) (lf 745551) (lf 132506789159081)) (node (node (lf 17043571204103) (lf 117659019165736) (lf 17043571204103) (lf 17043571204103)) (lf 97318524493969) (lf 114912724066449) (lf 132507057856721)) (node (node (lf 1761415) (lf 1925204) (lf 1761415) (lf 1761415)) (lf 68723839311925) (lf 68725718605909) (lf 4722929499901061201980)) (node (lf 53328528744465) (lf 1630403) (lf 8302034753247350751392) (lf 3260711))) (node (node (node (lf 2617368583) (lf 105563585773596) (lf 2617368583) (lf 2617368583)) (lf 483363) (lf 6241787981) (lf 62129722662989)) (node (node (lf 7674566190327676371080) (lf 126455917625396) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8855301943827497320616) (lf 6107619411) (lf 974899)) (node (node (lf 50029859676187) (lf 126459138850916) (lf 50029859676187) (lf 50029859676187)) (lf 106115557073053) (lf 139103053652125) (lf 16040845503)) (node (lf 106113677893777) (lf 125907840311429) (lf 4280113054993776934948) (lf 3260741))) (node (node (node (lf 40133852274697) (lf 105563719991326) (lf 40133852274697) (lf 40133852274697)) (lf 7315365933) (lf 6376005711) (lf 130307497500845)) (node (node (lf 46732801122323) (lf 138551351017536) (lf 46732801122323) (lf 46732801122323)) (lf 4279914870218672078868) (lf 64877025181766) (lf 1728691)) (node (lf 8117288054694580748428) (lf 12953575583) (lf 15101321435) (lf 70926084087873)) (node (lf 88253503491431971867082756) (lf 127008023060679) (lf 128108608413863) (lf 3309933))) (node (node (node (lf 92919001391241) (lf 1597475) (lf 92919001391241) (lf 92919001391241)) (lf 11879702695) (lf 62127843418185) (lf 16040911055)) (node (node (lf 810731505810817156) (lf 16912449603) (lf 810731505810817156) (lf 810731505810817156)) (lf 532521) (lf 6376104027) (lf 7986798679)) (node (lf 18144022470681) (lf 141300197744829) (lf 576514084926259232) (lf 3293443)) (node (lf 1368103) (lf 468418346611146760) (lf 7584161893) (lf 13087408144)))) (node (node (node (node (lf 10000343173) (lf 117657945423896) (lf 10000343173) (lf 10000343173)) (lf 128104984289447) (lf 1695949) (lf 1080992018976014504)) (node (node (lf 96217938927759) (lf 11275165736) (lf 96217938927759) (lf 96217938927759)) (lf 132503030849681) (lf 132506252353737) (lf 141303419314353)) (node (node (lf 2214797333) (lf 125358687682646) (lf 2214797333) (lf 2214797333)) (lf 68723570810909) (lf 53332555767837) (lf 139105067180221)) (node (lf 88521357631641) (lf 46734412161093) (lf 9445746396616225063072) (lf 3244331))) (node (node (node (lf 13355786375) (lf 10469670940) (lf 13355786375) (lf 13355786375)) (lf 1532077) (lf 5167947789) (lf 68726792429613)) (node (node (lf 7674638256168252833928) (lf 138550545711156) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3557187603) (lf 14698569875) (lf 811091)) (node (node (lf 102814874558611) (lf 138553766936676) (lf 102814874558611) (lf 102814874558611)) (lf 139100905971885) (lf 1135028616763637916) (lf 140753462083774)) (node (lf 123705863905425) (lf 47834058006599) (lf 9003074085041039229092) (lf 3260743))) (node (node (node (lf 84122371432583) (lf 10603888670) (lf 84122371432583) (lf 84122371432583)) (lf 12684992677) (lf 7449862223) (lf 9298240007368015970476)) (node (node (lf 46731190509573) (lf 14362001475) (lf 46731190509573) (lf 46731190509573)) (lf 846776247694688404) (lf 14430134471) (lf 958565)) (node (lf 1302559) (lf 12953575583) (lf 15101321423) (lf 17248952545)) (node (lf 125905692598437) (lf 127007486173319) (lf 1044962122311188646) (lf 3342703))) (node (node (node (lf 6198790635083801870468) (lf 15033172003) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819226791) (lf 62127843385361) (lf 8855513644349823500462)) (node (node (lf 14429659283) (lf 123158724870216) (lf 14429659283) (lf 14429659283)) (lf 12819341499) (lf 14967087323) (lf 8389615675)) (node (lf 35736342749209) (lf 869299194305052832) (lf 123710025179345) (lf 3326221)) (node (lf 10847144907794593103878) (lf 114912455614601) (lf 7584161865) (lf 123154966773776))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138548129792016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127004935774343) (lf 8560262142083443769540) (lf 128108608659625)) (node (node (lf 112710479126669) (lf 16912449571) (lf 112710479126669) (lf 112710479126669)) (lf 1450033) (lf 132505178595529) (lf 4722875450107657584688)) (node (node (lf 14429659271) (lf 131954818023496) (lf 14429659271) (lf 14429659271)) (lf 16845856923) (lf 14967070875) (lf 2056411)) (node (lf 18143888220177) (lf 1153027620096835744) (lf 141302345474265) (lf 3244321))) (node (node (node (lf 11074183301) (lf 15771828248) (lf 11074183301) (lf 11074183301)) (lf 1044928033423917192) (lf 1794255) (lf 1007723)) (node (node (lf 1187857) (lf 12080144436) (lf 1187857) (lf 1187857)) (lf 132504104607917) (lf 8265082710607389065360) (lf 9445818464106941382832)) (node (node (lf 10268876937) (lf 138552827412566) (lf 10268876937) (lf 10268876937)) (lf 139101174472891) (lf 68725718556701) (lf 9445872513900345131196)) (node (lf 106113677910169) (lf 55531042086981) (lf 1053968771944571074) (lf 3195197))) (node (node (node (lf 1122313) (lf 10469859356) (lf 1122313) (lf 1122313)) (lf 128655344124076) (lf 15906480325) (lf 132507057823949)) (node (node (lf 10403094675) (lf 117660629778496) (lf 10403094675) (lf 10403094675)) (lf 1532083) (lf 522464291522641940) (lf 2007251)) (node (node (lf 1286173) (lf 16107044971) (lf 1286173) (lf 1286173)) (lf 9298010295745849426076) (lf 53332690001999) (lf 8658067521)) (node (lf 303139) (lf 56630687948871) (lf 1892455) (lf 3342667))) (node (node (node (lf 110512261111943) (lf 10604077086) (lf 110512261111943) (lf 110512261111943)) (lf 15906218125) (lf 16040714439) (lf 13503521126143666798638)) (node (node (lf 99516071190675) (lf 15436636262) (lf 99516071190675) (lf 99516071190675)) (lf 1098981675319459988) (lf 119311441666201) (lf 7852564565)) (node (lf 423372451981025294) (lf 1564847) (lf 14967038111) (lf 141304224555201)) (node (lf 125906229502117) (lf 8486466157489704943750) (lf 7047274597) (lf 3309947)))) (node (node (node (node (lf 1597575) (lf 92369177608216) (lf 1597575) (lf 1597575)) (lf 1035923583082487942) (lf 8560262142083443769480) (lf 132506789388489)) (node (node (lf 918828891648401540) (lf 13087604776) (lf 918828891648401540) (lf 918828891648401540)) (lf 62125695639569) (lf 132505178595473) (lf 141303419363561)) (node (node (lf 1302663) (lf 15301640276) (lf 1302663) (lf 1302663)) (lf 68723839311931) (lf 53332555817045) (lf 68726792364093)) (node (lf 53328528777233) (lf 680003) (lf 141302345441489) (lf 3309861))) (node (node (node (lf 1105927) (lf 10469269532) (lf 1105927) (lf 1105927)) (lf 876589) (lf 1053962173398220994) (lf 2056427)) (node (node (lf 114910844559501) (lf 117659824472116) (lf 114910844559501) (lf 114910844559501)) (lf 132503030800529) (lf 5839167571) (lf 958547)) (node (node (lf 88520954912905) (lf 15772418144) (lf 88520954912905) (lf 88520954912905)) (lf 106115557138605) (lf 139103322218701) (lf 9445872510601273245884)) (node (lf 88521223381137) (lf 125907840344261) (lf 59930162274341) (lf 3178821))) (node (node (node (lf 40133852209159) (lf 10603487262) (lf 40133852209159) (lf 40133852209159)) (lf 4094009381) (lf 15906480269) (lf 132507057627309)) (node (node (lf 1220629) (lf 12885778496) (lf 1220629) (lf 1220629)) (lf 4094074917) (lf 531476438915366982) (lf 2056371)) (node (node (lf 103914654638235) (lf 138554572243056) (lf 103914654638235) (lf 103914654638235)) (lf 106115691405471) (lf 52232641437727) (lf 8657969249)) (node (lf 1351717) (lf 98531217785703672605851654) (lf 4353900032388126785574) (lf 3318163))) (node (node (node (lf 92919001325701) (lf 11274616867) (lf 92919001325701) (lf 92919001325701)) (lf 7449485359) (lf 8781650092566125265038) (lf 16175194319)) (node (node (lf 99516071190661) (lf 1925315) (lf 99516071190661) (lf 99516071190661)) (lf 3557105689) (lf 119311374549144) (lf 16443547829)) (node (lf 14966579355) (lf 4722659250934311682080) (lf 53332689952801) (lf 3187075)) (node (lf 1026915284316102788) (lf 468418346611163204) (lf 62129454243913) (lf 92368640737296)))) (node (node (node (node (lf 4630683653) (lf 13087473688) (lf 4630683653) (lf 4630683653)) (lf 92919941079177) (lf 876623) (lf 1080992019110461640)) (node (node (lf 25840603766799) (lf 123156577386536) (lf 25840603766799) (lf 25840603766799)) (lf 132503030849705) (lf 132506252353741) (lf 141303419347153)) (node (node (lf 963857191877623942) (lf 16107044948) (lf 963857191877623942) (lf 963857191877623942)) (lf 68723839311917) (lf 51133398294557) (lf 4722929499900524331068)) (node (lf 53330676293657) (lf 1728707) (lf 9445746397716005191840) (lf 3309863))) (node (node (node (lf 4765048839) (lf 10469531676) (lf 4765048839) (lf 4765048839)) (lf 876603) (lf 7315529805) (lf 68727060930637)) (node (node (lf 7674638247921714299016) (lf 12080472116) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8855234388183685070992) (lf 5839151123) (lf 1007715)) (node (node (lf 32437673615379) (lf 15301697636) (lf 32437673615379) (lf 32437673615379)) (lf 139101174472877) (lf 1135030266232520908) (lf 140754267521246)) (node (lf 123705863938193) (lf 918844288368394372) (lf 4280131071041755185188) (lf 3293509))) (node (node (node (lf 40134926016521) (lf 10603749406) (lf 40134926016521) (lf 40134926016521)) (lf 11879686309) (lf 7449747535) (lf 139104127393965)) (node (node (lf 46731190542357) (lf 13423370312) (lf 46731190542357) (lf 46731190542357)) (lf 103915996881045) (lf 64877494984774) (lf 1126034062429536434)) (node (lf 8117414157133615939732) (lf 1581247) (lf 123710025195679) (lf 17249050865)) (node (lf 88255274414894044026257412) (lf 118210990497927) (lf 131407143297191) (lf 3211631))) (node (node (node (lf 110511187435657) (lf 13422362659) (lf 110511187435657) (lf 110511187435657)) (lf 12819243183) (lf 62128917192781) (lf 16040911023)) (node (node (lf 810733704834072708) (lf 16913031292) (lf 810733704834072708) (lf 810733704834072708)) (lf 532505) (lf 8255152219) (lf 1056873)) (node (lf 18144022470673) (lf 141300197744801) (lf 576514084792041504) (lf 3326211)) (node (lf 25841275035655) (lf 114912455614661) (lf 62129454227529) (lf 109960827043856)))) (node (node (node (node (lf 11074084997) (lf 123155503644696) (lf 11074084997) (lf 11074084997)) (lf 128104984289445) (lf 1679555) (lf 1925227)) (node (node (lf 113810124972175) (lf 15771959336) (lf 113810124972175) (lf 113810124972175)) (lf 106114751766697) (lf 123709085524113) (lf 9445818464107210014928)) (node (node (lf 1677893641) (lf 126458199326806) (lf 1677893641) (lf 1677893641)) (lf 68723570745373) (lf 53332555702301) (lf 141304224653501)) (node (lf 88521357631633) (lf 55530505183301) (lf 1859683) (lf 3309867))) (node (node (node (lf 11208351879) (lf 117658213859356) (lf 11208351879) (lf 11208351879)) (lf 1925293) (lf 14027432133) (lf 110016382146554406048989228)) (node (node (lf 1204243) (lf 12885450816) (lf 1204243) (lf 1204243)) (lf 11289668610479358230546) (lf 981902380672499858) (lf 679987)) (node (node (lf 120409073885339) (lf 15435915366) (lf 120409073885339) (lf 120409073885339)) (lf 139100905971869) (lf 1135030266232406172) (lf 137454927200446)) (node (lf 123708011454617) (lf 56630151028807) (lf 8707908163813707907236) (lf 3162443))) (node (node (node (lf 92918464454791) (lf 117658348077086) (lf 92918464454791) (lf 92918464454791)) (lf 11611185293) (lf 14027448519) (lf 9298226494919463764140)) (node (node (lf 46732801187861) (lf 14362894422) (lf 46732801187861) (lf 46732801187861)) (lf 1098981675319574692) (lf 14967038151) (lf 958549)) (node (lf 52229017165851) (lf 12819325087) (lf 15101321375) (lf 17248952513)) (node (lf 99517145063557) (lf 127008023044231) (lf 1071984270166769830) (lf 3252619))) (node (node (node (lf 7379382255801213173892) (lf 15301640227) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11745419407) (lf 62128917192721) (lf 1974385)) (node (node (lf 10671562887) (lf 125357748158536) (lf 10671562887) (lf 10671562887)) (lf 12685107379) (lf 14832853203) (lf 13946297033705294348346)) (node (lf 53328528793625) (lf 1153027620231151792) (lf 123710025179297) (lf 3326223)) (node (lf 11745435815) (lf 128106595147913) (lf 7584161833) (lf 125353990062096))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x133a37fc6270dfd 0x151c26749518782 0x1a40094953878e 0x1b24173405d80ba) (w 0x79419d82dd85ba 0x77c16e495581e2 0x12bc269495781e2 0x97412f815292b3)) (q (w 0x1c4435c84c292b7 0xd441ad824692bb 0x194038801292bf 0x135c35984d092c3) (w 0x1cbc361872a89a3 0x1ace19882e089af 0x1342395c56509c1 0x1b142e2472f8782))) (q (q (w 0xa1405145bf8b7e 0x171636985da8147 0x5024b1c6cd0e6d 0x512063c14d018e) (w 0x5360aa815b0602 0x1ad635a86bf09a5 0x1afe2ae8555085d 0x13124b2c7010e49)) (q (w 0x3bc0094967895e 0x1f643ca496981ce 0x22f432288b28f2b 0x1914487496b9176) (w 0x21b24b6c9171232 0x25be49988d5035a 0xd3e1a78359048d 0x1ca21acc5a10b95)))) (q (q (q (w 0x21824b8c7010eb6 0x1ca24b9c1bf034e 0x1bb44b849758e02 0x1d842cb49778666) (w 0x25ee3a9857492f3 0x1d64380833d0e51 0x25fe1b5824692fb 0x260648684e911f1)) (q (w 0x260e47e84e71235 0x260c27284e911f5 0x261635e85b49307 0x222c46186131195) (w 0x262610285dc930f 0x222c46188cd07aa 0x1834466498b918e 0x262e44588c31316))) (q (q (w 0x2322265c6df0995 0x21824c6c8c309d2 0x1c9a4c7c85b09d2 0x24e412349918e02) (w 0x24a24c9c1d903c2 0x1b7c26449958bce 0x265e0d8882c8993 0x91a4ccc1d9048d)) (q (w 0xab41c3499b853e 0x267e24e859c933b 0x22b24d0c64509ad 0x1f3c3e249a38dda) (w 0x1e7e11c841b0f3e 0xdfa4d2c671048d 0x76416e49a7855a 0x26ae33886a09353))))) (q (q (q (q (w 0xccc39449ad8c8a 0xd741c249af8dda 0x257c1bf49b1834e 0xe024d9c33303b2) (w 0x1bb439449b586ae 0x1c1412349b7867e 0x20f407688ac9373 0x103421f840e9377)) (q (w 0x26fe12b8246937b 0x270629a864b09ad 0x20824e1c4af098d 0xb824e2c8290bea) (w 0xd8412349c7867e 0x22c40df88a49393 0x24340df88c49397 0x246c0df88c6939b))) (q (q (w 0x2746156822a939f 0x274e0d981b11191 0x27560d9819d10c1 0x270a4ebc63109ad) (w 0x1c0c28549c38dbe 0x1834103822893b3 0x13f4222842e93b7 0x27762cd859d08ca)) (q (w 0x8aa4efc7511051 0x76411549e18546 0xab41c249e3853e 0x279e15186a893cb) (w 0x4c24f4c6c30e75 0x4a4f5c1b101da 0x1bb44e3485990b2 0x3ec00949c78582)))) (q (q (q (w 0xab411449ed820a 0xce41c349ef8c2a 0x18cc38d49f18362 0x27d6366873e93e7) (w 0x1b5a4fbc0eb0261 0x61440549f98e16 0x27f6380873693f7 0x1e744ffc7df0ee1)) (q (w 0x98432e4a01800e 0x8aa501c5bb0b82 0x281632e825b04c2 0x281e195833d048d) (w 0x106c00389ff0f85 0x26664cc82e293ff 0x1f0a504c1e505c5 0x1adc2d94a0b8fbe))) (q (q (w 0x283e035822a941b 0x16f2508c6510b75 0x1c1436b4a138ca2 0xc2c1704a158596) (w 0xcb41a08246942f 0x1dde3bc87769433 0x16c23bcc7070dad 0x28762618a1b8d7a)) (q (w 0x271a50fc2c70dad 0x3c44e34a2181d2 0x289638186d69447 0x1474513c0df0989) (w 0xd341c04a298dd2 0x232c1d088c29457 0x28be23c8576945b 0x1a8422f864f085d)))))) (q (q (q (q (q (w 0x1a7a518c3950d4e 0x197c519c6a704b6 0x1c241234a358d3e 0xe1419a834e946f) (w 0x15d251cc1a1070e 0xe842614a3b88fe 0x28fe06b8832947b 0x1a520c4710aed)) (q (w 0xdfa3b8c7730ee2 0x27e213ec27d04ea 0xe8445947738972 0x10ec38849f99156) (w 0x291616082de9487 0x91a523c2c11171 0x280411c4a498402 0x292e0f38a449403))) (q (q (w 0x1c423cec79d0471 0x2242526c4c50d72 0x1adc2d84a4f840a 0x1f0e3e1841a94a3) (w 0x91a529c323048d 0x20d452ac33b0652 0xc0c4cc4a5791a2 0x1c524ccc62f0d9e)) (q (w 0x296e2618a598d72 0x285252ec5410e7d 0x9741704a158976 0x28fe06d8a3e94bf) (w 0x16f2530c08302b5 0xe6c2634a638ca6 0x1dbc3b6800694cb 0x1dbe28e84c48edb)))) (q (q (q (w 0x1ce2533c51d0ae5 0x18bc51b4a6986ae 0x29ae2a08572946f 0xc22536c39b0985) (w 0x1c0439c4a6f858e 0x994181834494e3 0x29d61b4873e94e7 0x1cfa35dc6bb0e29)) (q (w 0x8144454a7786c6 0x29ee03480b494f3 0x131253ec4af1451 0x5ec2b94a7f819e) (w 0x2a0e31987109503 0x29ea542c27f0165 0xd8439f4a7b8106 0x1c2453b4a878e12))) (q (q (w 0x2a2603d813094ef 0xd12529c32f14a5 0x32c25f4a8b84ba 0x1a9c22186a0951b) (w 0x2a4613f80a4951f 0x18b44778a8d0dad 0x172a546c62f085a 0x2a5626a8a938d7a)) (q (w 0xe141c0829914a5 0xe04329895e952f 0x2a6638083330e4e 0xe041c382a512bd) (w 0xb7a54ec3311537 0x96c39386cf04ae 0x2a8629384c4953f 0x4ce09981350f3d))))) (q (q (q (q (w 0x4d60058009022d 0xada551c677048d 0xe141c0827b04b2 0x291417e8344954b) (w 0x1382553c02701e2 0x154c2704aa98ab2 0x95c16e4aab8972 0x156c39d4aad870e)) (q (w 0x25345294aaf86ae 0xcd41234ab18666 0x150439d4ab3864a 0x2ade2af873a956b) (w 0x28b455cc6e7098d 0x1f8c3d84abb9196 0xb0c0f782de8f63 0x6e41c34abd847a))) (q (q (w 0x2b060e782dc957f 0xfc2561c6bd0b9d 0x176a562c3e9145a 0x7c1714ac78b4a) (w 0x2aca564c0ef0262 0x2b2e1c2838706a6 0xa6c1238ab31455 0x166a566cacb054e)) (q (w 0x83a567c48b0ab2 0x2b461758275020a 0x4ca569c07113ed 0x18cc3894097812e) (w 0x1ce42e982ea8267 0x11f43f94ad586ae 0x3ec4b0805d1186 0x2a2a56bc8c10262)))) (q (q (q (w 0x2a2e17182e105fa 0x15c56cc47d07e9 0x2b6e13a838480af 0x257c52982a5070d) (w 0x2a5e0e08a9706b6 0x91a56ec6cf05c1 0xe1c1a68353054e 0x82c1754adf8702)) (q (w 0x20744ac881a95c3 0x1cf437885410ab6 0xbac10582811046 0x209c52983530ec2) (w 0x2b8e17888110582 0xd4c175876104f9 0x2b9617888110582 0xbaa573c1390611))) (q (q (w 0x2bae1608ae986ae 0xb72576c2f11022 0x2b02577c01d003e 0x1d845574af1819e) (w 0x20a2579c6c3155f 0x1ce43f4866900ae 0x20641d08761152e 0x2bd641085fb104e)) (q (w 0x4d42bf807d081d 0xe0455b873b0b02 0xb043b08a9715aa 0x1d8439c85d715ea) (w 0x206c020820f15e6 0x209c10886c30dde 0x2bb457282f11022 0x4a03ec35715c6))))))) (q (q (q (q (q (q (w 0xb840138041018a 0x2b8c576807d148a 0x204c17888110582 0xe0203ec2f9102e) (w 0xe12571c1bf0ec2 0x17cc4804ae58ec2 0x1b7c48c4aed8c02 0x18ac39c4af58db6)) (q (w 0xe1413a8a53146e 0x2b8c19781bf0ec2 0x1b7c293896695c7 0x2be6322872695ef) (w 0x1352571c35715c5 0x2b8c5754afb8782 0x26fe13b89be95c7 0xe1c17082e70586))) (q (q (w 0x2bae379895885cf 0x2bf62f086cb0e71 0x2bfe36286d305bd 0x2c0636286d305c5) (w 0xe14581c27b0e71 0x1ddc0034b0592be 0x2c1e14d8a528eef 0xbaa584c47d0d11)) (q (w 0x29a256dc35315b6 0x17ec49d4a698d86 0xd4c5294b0b8bfe 0xe12586c387070a) (w 0x19a41074b0f86ae 0x2c4639c82eb0ce2 0x2722589c3610606 0x7ac17149c986ce)))) (q (q (q (w 0xa041754b158dde 0x1c041b38739162f 0x98c536802c9633 0x149c1088b13068a) (w 0x27ca58dc83511aa 0x12bc58d88d30e86 0xb6446a88c50a4e 0x2c5446586dd0dda)) (q (w 0xc2c17a88350582 0x15ec22886be85b3 0x2c4c39d86590b02 0x19661a283610606) (w 0x19641958b19048d 0xb8c50480230056 0x2344460821105b2 0xb6617a82c1162a))) (q (q (w 0x272439d854115d5 0xb7436181e5118a 0xb0446882d905c2 0x16842e642d985ea) (w 0x6cc09582d88cb3 0x25a44f68109118e 0xbd457188c1020a 0x19a417485e085b3)) (q (w 0x15c46946bf9622 0xeec1e088cd0d7e 0x1fcc4618a2d158a 0x11c02e8961118a) (w 0x2b2409886c30d8a 0x2c5446585fb05b2 0x3ec4f68969118e 0x230410881050212))))) (q (q (q (q (w 0x15e57182f50582 0x28b216cca5f05c5 0x149c261839b0812 0x6cc2c8812b106a) (w 0x1a2414787f28d7f 0x1afc0988ad700ba 0x231425784d50776 0x2c5437988cb0c66)) (q (w 0x3ec4f68969118e 0xb043a081050212 0x1d6446a86db1182 0x1763ae88d30bfe) (w 0x1cfa35fc30b1581 0xbd402e49618cc2 0x1b5a02bc05715c6 0x4a4170405d8606))) (q (q (w 0x1d643768b19140e 0x8c0ad49698582 0xbac1058a5705ba 0x20d446689551392) (w 0x135428685270782 0x27b458a8a2d0986 0xb042748129025a 0x1b7c2b5898d1182)) (q (w 0x231c37988c5095e 0x23444b488d509ca 0x173a02bcae300ae 0x1bd41e089ed8b42) (w 0x1f417a80569413 0xb0458c8a0680af 0x297e51b873880fb 0x28da02bc2f500ad)))) (q (q (q (w 0x150455a873d04f6 0xd5c1c2825915d6 0xbd42b589cb114a 0x22943b082f100ae) (w 0x22b4178805705ea 0x91a55ac2f100ae 0x22ba562c337064e 0xbc455a8ad78212)) (q (w 0x26d44524ab580ae 0xbc417a856b1396 0x22943b08ab500ae 0x2ad602b82f105ea) (w 0x2b8e37480df1541 0x2c4e11d8241068d 0x2c6e562827b14e1 0x9ec58ec6cf0e71))) (q (q (w 0x16942ec4b1f95b6 0xbc417c88109643 0x15e02b8ab51647 0x1cf439d8671146d) (w 0x106c50587b2956b 0x18cc31b87b3875a 0x1d1c3a8894e9417 0x29dc4bf8ab4964b)) (q (w 0x2c1c56f497f8cd2 0xa9c1c34a77961a 0x1b2c2e14adf865e 0x1c9a586c725160f) (w 0xb8417386cf0c52 0x24f2173c3330702 0x7ba593c9090742 0x28a594c02304be)))))) (q (q (q (q (q (w 0xfc54840a388da 0xf9e1ca83e6807f 0xf8a33ec62b0cf9 0xe642d343e3872a) (w 0xf861ca83e08b4f 0xee225fc397097d 0xe4c1db43b98726 0xf961ca83e4876f)) (q (w 0x197232dc6290cb5 0x18a432f465d8c52 0x29ce38e8a728cbf 0x190a359c0ed0d65) (w 0x188432046438c42 0x18fe310863e8c83 0x7f20fdc1c903f5 0x72c15f41fd8392))) (q (q (w 0xeb61c583ac857f 0xf3a1e6c38d0799 0x71c0ea43cf871a 0x199e311866683ab) (w 0x168a1d5c38b0755 0x71c0eb45a38c4a 0x25f6376897c83af 0x284a4edc06713b5)) (q (w 0x1bac5314a138dd6 0x29ee0d78a7a94c7 0x2542504c5e91411 0x1bd44a949518dea) (w 0x2a463758b0c92a7 0x2a7a550c6e51541 0xe4c4ee4a9f867a 0x28c611f8a3093bb)))) (q (q (q (w 0x28124ccc6c31331 0x1d8454b4a058c52 0x174637a85d0952f 0x282a586c37b1635) (w 0x1bac54c4a0b8c42 0x2bee37a8afa9533 0x8e2003c775000d 0x1e8415f42398f36)) (q (w 0xafe3d182be8eeb 0x106a3cdc7bf0835 0x1f1420d47a18f82 0x106e3e3841a8f47) (w 0x1bfa2d1c7d10b45 0x1f9c37f47bf8fca 0x8e63f082388dff 0x1e9a3cdc7e10f35))) (q (q (w 0x1f8c3d047a78fc6 0x1dee3ef877a8f43 0x1e2a3c0c7df0f01 0x1f7c3c9478b8fbe) (w 0x1eee3ef87ba8f27 0x1e322d1c7df0b45 0x1f643da478d8fb2 0x1ef63ec87bc8f6b)) (q (w 0x1eda3c1c7cf0f05 0x1f3c00347b78f9e 0x1e8e3e787a2800f 0x1e423bfc7ad0efd) (w 0x1eb43cc47918f5a 0x1e163d687848f33 0x1df23d5c7ad0f55 0x1eb43c4477d8f5a))))) (q (q (q (q (w 0x1eb647780128f13 0x4a212c4250025 0xe4c0094397872e 0x1f0643a80128727) (w 0x4a3e2c8ed0025 0xe5400943898712 0xe661cc8012872b 0x4a20fc41f0025)) (q (w 0x223c009442b8856 0x1f3e47280128f8f 0x4a3e8c8d70025 0x230400947d991b6) (w 0x1f8647b80128fbf 0x4a3f1c8f30025 0x239c00947e591be 0x205e40b80128fcf))) (q (q (w 0x4a43ac8e30025 0x1fd4009488f9152 0x4e41c80128feb 0x10ba008c011085d) (w 0x3c217400d801a 0x10be0e685a2801f 0x2c322d1c6ed153d 0xe2c505483986e2)) (q (w 0x23063ad8a989153 0x235e08280fb0fbd 0x236e38d86310b85 0xb8c16c801f03dd) (w 0x12741d9841091bf 0x3ec1c948e38c1e 0x1b8c09948e5820a 0x1c1415183428267)))) (q (q (q (w 0x191426b87250d52 0x1a7a473c6110dd6 0x3a476c647092e 0x1ca2477c5550aba) (w 0x7ca479c65b04ca 0x18344ed822704ae 0xd1417048f7840e 0x276e367870905b2)) (q (w 0x282e0f082c505c5 0x1b0c36481051621 0xa443198b089533 0x127430a840e953f) (w 0x1b7c36e890e961b 0x22ac1e088b49637 0x182c33486a09657 0x153c2a687a2965b))) (q (q (w 0x23941ca840c965f 0xb8a472c0fb020a 0x1bb4598c2c103be 0x22ec2fa88b29667) (w 0x218c2fc885a966b 0x17d42fe88fe966f 0x276e36189da9673 0x2cee48785f5122d)) (q (w 0x2cf62f385f51285 0x2cfe18a83191065 0x164a479c8f30e49 0x22ca5a0c55d0916) (w 0x22ca5a1c6dd0dc2 0x24225a2c8ab0bf2 0x26fa5a3c93d0bf2 0x8a411382eb06c2)))))))) (q (q (q (q (q (q (q (w 0x814334860b0b8a 0x59404b81669693 0x1f1a04bc1670132 0x223a04cc10501f6) (w 0x2c220b2c10501f6 0x8142ed41678bfa 0x18442d28b098cd2 0x20e41ad83849697)) (q (w 0x28ba41cc381158a 0xb7a3aac755032e 0x2af41618b4d804e 0x2d3e3d783aa957b) (w 0x2d4616e8b2902b5 0x1b8c2d986b70e21 0x12cc25889fe96a7 0x2d5606b84ca93ff))) (q (q (w 0x16d25abc4770aed 0x1af416e8b59839e 0x1b9c26584c3019e 0x112c130865a96b7) (w 0x1ca412d89b896bb 0x1c0439d49b989ae 0xb0c55e82e096bf 0xa9414c8246957b)) (q (w 0x11cc23b841a96c3 0x2d9607487d896c7 0xee25b3c5450ae5 0x2b9a5b4c029088a) (w 0x150439b4b6b8586 0x1f543214b6d8cc2 0x143c26146438f46 0x143e2878b6696df)))) (q (q (q (w 0x91a5b3c44b0cb5 0x1c143944b7184f6 0x146628c8b5696e7 0x1d6c2b3835d16bd) (w 0x2dd6225872896af 0x1f7a5bbc3d10e55 0x2de6006800f0022 0x2f25bdc3a107e9)) (q (w 0x2d7a5bec08300da 0x14342624b7f8eb6 0x2e0e31886829703 0x21fa5c2c35d0705) (w 0x2e1e0e381cd0b66 0x16c25c4c45d0d05 0x146c2bb4b8b8c66 0x1e963d28320971b))) (q (q (w 0xdf217dc2fb0472 0x146c5a94b8f86ae 0x21fc4438b918c66 0xd5c39f4b93838e) (w 0x1c4431382fa972b 0x189c38842fb8e36 0x2e6637e8714972f 0xe2c26143138626)) (q (w 0x1d6c4c84b9b871e 0x1e6c3e98640973b 0x1d7c5c246418c42 0x120c3cd87c88fa7) (w 0x1f264a388f10907 0x27f25c2c2c105c1 0xda45af4b9f8eae 0x2e8e31285b29743))))) (q (q (q (q (w 0x281a5d2c75716bd 0x2ad25d3c62b0502 0x1d7c1ab837f065e 0x45408687e09753) (w 0x2e5e3108b969757 0x2872125c24b0e35 0x2e625d6c63b074e 0x6843e94b99861e)) (q (w 0x2ebe2b388548fa7 0x2ec6137826d0cb1 0x2ece36e85a10b65 0x131426583a713fd) (w 0x11742e54bb59736 0xcc44264bb788b2 0xccc5c24bb98666 0xd5c1bf4bbb8dda))) (q (q (w 0xeae21983aa977b 0x1a9a5dfc7451231 0x16842d84bc18cd2 0x1bb41998a449787) (w 0x1d5c3ad88d2978b 0x253c3af88d4978f 0x19a439e4bc7978e 0x18241ea85d89793)) (q (w 0x12842054bcb8cd2 0x27b637889ec979b 0x1c4a5d1c6211745 0xac1c94bcf94a2) (w 0x2f4e23d83f497a3 0x34008800f0f9d 0x92e126824a97ab 0x1cec39f86690ed5)))) (q (q (q (w 0x2f5e3788658849b 0x177a5ecc6ed1231 0x23445bc4bdb8cd2 0x10cc21b8a1c96f3) (w 0x1d4c3a288d497bb 0x2f8633789fc97bf 0x26425f1c4fd0a71 0x2f96376833d0c9a)) (q (w 0x9c0f782611739 0x2fa655e824697cf 0x25d6376875712e9 0x25725f5c0110729) (w 0x15ca21bc433086e 0x1bec38a4bed8a36 0x182433485da97df 0x19b410585da97e3))) (q (q (w 0x2fd63ab8be497e7 0xd5c5d482a71569 0x3c3f24bf78ebe 0x2fe64918011001a) (w 0xba45fdc6cb0e7d 0xf543348bdb0bb2 0x2f944e4873a97fb 0x130a5ffc7010eae)) (q (w 0x281c5f44c018962 0x1d7c4af8ab497d3 0xa6c4af8a5e9807 0xfc252fc75f054e) (w 0x18245fe43a5874a 0x30164b184e097fb 0x83a603c7050e4d 0x3c5e84c09822a)))))) (q (q (q (q (q (w 0x2dbe2588b6e9817 0x15ca606c4670e7d 0xa6c1234c0f8a42 0x18bc39b4c11854e) (w 0x11ec3fc4c138c56 0x305e5f2895e982b 0xdfa60cc6cf05c5 0xc2c52d4c1b9822)) (q (w 0x18cc50e4c1d96b6 0x1fb260fc6e70a36 0x2a76434882d153a 0x2fae1e883d717d5) (w 0x1042610cb630aed 0x1bec3884c238762 0x26f41dc840c984b 0x169e31685a6984f))) (q (q (w 0x30a62078021080d 0xb82615c3b9080d 0xa0c33e4b4d969a 0x30be5af89fd185b) (w 0x1b41d884950811 0x30ce33086589863 0x28d261ac3b90811 0x2af460d4a358cde)) (q (w 0x2f4e02a8bd2957b 0x224a60dc79103a9 0x35c5504c378a36 0x30ee31d85b09873) (w 0x15d261ec6e3073e 0xdc1e64bb7976e 0xeb43db87d4879b 0x131412a80170c7e)))) (q (q (q (w 0x30ee2198c3a8f6f 0x257261fc3d7072d 0x3106371863b074e 0x115e22b84530b95) (w 0x1ac3ef4bb7976e 0xeec1f74c4380be 0x1f5e3eb8666988b 0x3072623c36705d5)) (q (w 0x6c05c4c1d8dc6 0x152c2ba4c498176 0x30ee3718c3a9897 0x20f2626c1ff05d5) (w 0x1382627c51b0a42 0x9440ea4c518ac2 0x19a430485d898a7 0x2c263058b0898ab))) (q (q (w 0x315e1d480d90995 0x1adc39f86610b99 0x316637887150df2 0xf8262dc46707c5) (w 0x137e021846509be 0x12fa62ec0c90289 0x108429d4c5f8196 0x6c049453b8a7e)) (q (w 0x262049c0b90176 0x222416086ed1592 0xd5c445453f85da 0x318e569809898c3) (w 0x4c2630c2ed18c1 0x2ab2632c07101de 0x2ab63b0895f065e 0x2224633cc650131))))) (q (q (q (q (w 0x31862748c6118d3 0x262173c6ed05cd 0x31ae274813100e2 0x1032634c4e918d1) (w 0x2b4401485d70ba6 0x2ba409380990e72 0x964123830305fe 0x227c1c083851626)) (q (w 0x222c3b08c630e1a 0x13a463482cd05da 0x20e2093cc6b18c2 0x228c29f888b0ece) (w 0x13a444f8c61024e 0x14fe3a389f2824f 0x98c016839b14b5 0x2c444e481e505ba))) (q (q (w 0x264082812b0eba 0x149c29f88a1024a 0x226444987470632 0x1b6437686ef1146) (w 0x6fc445889f0d86 0x79616081b31062 0x227c50387591631 0x49416081e505c2)) (q (w 0x2a1c2eb84088a7f 0x90410785910b06 0x175c2c08c288b23 0x164439c873b0ba6) (w 0x90418182eb041e 0xac29f8a8b068a 0x4ac17182d905c2 0x6fc0928099020a)))) (q (q (q (w 0x79416084e90366 0x16063b1872483cb 0x222c17681e51111 0x2b22093c127037e) (w 0x1bb429f809912d2 0x1c920f2c89f0582 0xd5c41c453f8c8a 0x222c0df87670b23)) (q (w 0x227c0f2888905da 0x20e63a58a9e83cb 0x2624b4c3a11839 0x2a840678a87962a) (w 0x1b9452c89691132 0x2a1a54fc2c10a4e 0x22640928a878582 0x1d1c4448a9f0bf2))) (q (q (w 0xc64093889105da 0x6cc41881bf1116 0x2c4644981e51146 0x16542cb875d0951) (w 0x55421384210a0e 0x3ec00d8069029a 0x143407681310132 0x17e454f89691062)) (q (w 0x26200dc15d1122 0x20c4076813115de 0x214254fc30b0632 0x2a7c00d8c618202) (w 0x226444487471126 0x82c1e0889a8037 0x29541b382eb09aa 0x149c067883116a2))))))) (q (q (q (q (q (q (w 0x12bc60e84c70a1a 0x224c44a83a10de6 0x22642fc801b09ca 0x1d1c36d8891113e) (w 0x26200dc8890582 0x222400d8a8701de 0x794451812705da 0x2bdc418401b9622)) (q (w 0x26408480eb112a 0x2a1e06781e51146 0x1cf412c870916e1 0xd5c1c083850e76) (w 0x2bac2a0889f0ec2 0x2a1c09884e5112a 0x6c4458b111126 0xe14324895e950f))) (q (q (w 0x19a452f4a9f8d42 0xe0417f8ad096e3 0x1da45888c1106a2 0x227c00d888b16e2) (w 0xfc61d083f086a3 0x2a7a60ec6470d51 0x226c44c83510cd2 0x17f42f885f91142)) (q (w 0x49c448889f0bc6 0x6c44587611622 0x3741e18a00953f 0xc4c1f9863901a6) (w 0x11f40b38af70a4e 0xcc43f7826b1062 0x21bc44f8a9714a6 0x1b943a1889d111a)))) (q (q (q (w 0x20c458f8ab2911b 0xdc4446888915c6 0x2c3c14384af113e 0x22443b089b50ec2) (w 0x49c58783511142 0x11c58881e51146 0x6c4458761150e 0x118c60241e5953e)) (q (w 0x12a44dac45f111b 0x110458783510162 0x13942ad859b0b2e 0x49c3b081e5112a) (w 0x2a1c00d888b1622 0x18c42d8401b9126 0x1bcc2a484d28163 0x22642fa88a0824f))) (q (q (w 0xd4623d889083cb 0x2b141bf868d1739 0x3182500ca710ce2 0x1d6c2c84a878a92) (w 0x2a7e2a08b7e952f 0x11414085d7041d 0x2c463ad8a708baf 0x256258fc4790ae9)) (q (w 0x42444a86f3153e 0x228c5438bec953f 0x225c0848895153e 0x4c254fc8930036) (w 0x1fbc0758c0580d2 0x21440bd81831062 0x31860b980990202 0x228c4508a991401))))) (q (q (q (q (w 0x2a7c3a087450e9e 0x6c44b8c61113e 0xbb44454a9986ae 0x1d245c84a999532) (w 0xcd45828ab2953f 0x1960328396960b 0x1acc4ad86ef03dd 0xb743e382c50192)) (q (w 0x27ac198803915de 0x15ca0f7c0ed0362 0x225442889eb8a92 0x3186084810118c2) (w 0x318e01c8aef0f8d 0x2e42634c47f0aed 0x146c4514ac19582 0x225c3a989c718c2))) (q (q (w 0x222c07688930036 0x7be54c888903de 0x3e407f80690f8d 0x172a0d2c1a50262) (w 0x1f1a5c8c663077e 0x3fc0d280ef01ce 0x20c428e8c60834b 0x7bc00d8893112e)) (q (w 0x318600d88970ea6 0x305c5ce86451579 0x228c45086ed0666 0x1d043a2874f18d7) (w 0x9ec15b4c6d913e 0x31c62a08a6698df 0x2b7e56f895f0701 0x2af43618c710e75)))) (q (q (q (w 0xd5c44f8adf02e6 0x1cf40b98a6a957b 0xa6c338835b161e 0x147444f8abd14a6) (w 0x1fba535c01b112e 0x5ec0c78851034a 0x2af62a48aea834b 0x3f456fc851112a)) (q (w 0x41c56f4c7381f2 0x17c444d4adf81fe 0xd443f74c759122 0xecc307841086a3) (w 0x2284448875f14d6 0x4ac3f7847f08f6 0x31cc3e384710376 0x69428e857715be))) (q (q (w 0x222463681ef1062 0x224c630888b1532 0xd42535c01b112e 0x29ac0988c6500d2) (w 0x2b7c63987c701de 0x20c40d2851d0aee 0x222c636889303de 0x225c54c888918c2)) (q (w 0xe409841a58036 0x6c543889683df 0xd460d284e7112a 0x2baa535cb010b81) (w 0x139c44a889306a2 0x31ac4454351834a 0x1d043a9874f0e8a 0x1ebc1d64a87913e)))))) (q (q (q (q (q (w 0x33c4b3476d8eda 0x256444947af8dbe 0x2b7e0b985729533 0xd440d2810909d5) (w 0x79c2de401b8036 0x15242ba41a58c92 0x31863738a3c86a3 0x2c5a4b4c5f912d1)) (q (w 0x1bd44ac4b178506 0xbac0fa8a0898d7 0x6c17b880e98db 0x31de235867c98e7) (w 0x2a1c63cc2f31111 0xada543c01b101e 0xdfc13d825b16c2 0x280263dc89f1622))) (q (q (w 0xe845aa4c7d982e 0x19dc58e8ae896ab 0x1041074c7f8416 0x21440bf85729903) (w 0x2a1c57588950226 0x6c4078893186e 0x54427e81429907 0x31ec0b58309018a)) (q (w 0x2eec5ce8b5f1402 0x25dc1ab82c10b22 0xbcc44486ed0666 0x320c451875b0e02) (w 0x222c00d880f113e 0x1043e3415198e6 0x13122c8c2eb018a 0x9443204a0181b6)))) (q (q (q (w 0x31ce12d837e8c83 0x2aca5c5c6e31715 0xd741c0873d04f6 0x222a51cca390342) (w 0x2c5c51b4c7b85ee 0x320e4e4873d0e76 0x321600d8c7b101d 0x321e0d58b6106f9)) (q (w 0x102c0148bd105b9 0x174c278857708e2 0x294c10784e118c6 0x228c58b85d7186e) (w 0x1b0c36386ed0e7e 0xd5c543856b113e 0x1f1c2a082c115d2 0x21440bf8151021a))) (q (q (w 0xbcc4448c850226 0x31622ebc01b101e 0x226c36d8c370bda 0x294c199820b1146) (w 0xd5c543889f0616 0x7d42a08bf71142 0xb04642815115d2 0x6c40782f31112)) (q (w 0x2d342c88b8498c7 0x33c5604c898582 0x2252560c5f512ce 0x30dc56080410bae) (w 0x1bb444c88931146 0x318c64486d90dde 0xd5c5fb8ae91142 0x321417988890582))))) (q (q (q (q (w 0x203c0a88541150e 0x73c5a941518036 0x259c06782dd0baf 0x2a1e2fa86330e86) (w 0x225c5438aaf1129 0x224c36c86c302a2 0x1bbc44c86ed1146 0x3c41ab8590950f)) (q (w 0x149c41881b916a2 0x54444b8a870a1a 0x1bb445186ef0d92 0x2bcc44b4a879126) (w 0x15045fb4ac182a2 0x2b0444a86f312b2 0x224e4498a871142 0x294c58b876114d1))) (q (q (w 0x225c44f86c91126 0x2a6444a489382a2 0x226c2a0855b0de2 0x225c3b08c7f1906) (w 0xd4c160832f02a2 0x2b620a8c89f14a6 0xd5c6444a8780aa 0x26fa0a8c1511126)) (q (w 0x9d41074893869a 0x224e4498a449533 0x31e2560c49d0d51 0x54600d880f02a2) (w 0x2d5256cc33b1495 0x3c458a4af38a4e 0x318e1488686986f 0x546407815118f5)))) (q (q (q (w 0xe84265401b8036 0x16842f285b298f3 0x14442a1857298f7 0x322624e859a990b) (w 0x13e42624c8b89c6 0x36c26344f989ea 0x32361c5838f0dbe 0x132a647c06f13ed)) (q (w 0x2a02648c0d70a3a 0x138c2c94c938a92 0x1d5c3924c95893a 0x32662518598992f) (w 0xf4e33a83d30bb1 0x1cda64dc1e105b9 0x2240a64c9d8cd2 0xe3c1c684d48113))) (q (q (w 0x32862ae873c993f 0xce426b4ca38cde 0x329e15689f0994b 0x1782654c2ad1361) (w 0x30a46154cab8cea 0x1c0419b87269857 0x28ba656c6530dd6 0x6142b94a2f8e92)) (q (w 0x1cea3a6c74d195f 0x512182c307060a 0x1b3425c873b06ba 0x10c2704307860a) (w 0x1cdc616873a9963 0x32ce0318228985b 0x14fa65ac34f06f9 0x81c2ee453f8dd6))))))))) (q (q (q (q (q (q (q (q (w 0x32c265bc3d90b4a 0x6fc2cb4cb98d9a 0xcc464d4cbb8ece 0x32fe15686a8997b) (w 0x2596375864512c9 0x301a660c55b0b25 0x9dc3524c078c8a 0x238e03888e29987)) (q (w 0x1702662c2670cb9 0x154c4ec4cc78b4a 0x2be63758af893b3 0x33262aa87070a15) (w 0x332e23084630e79 0x1972666c3d50bbd 0x12e46584ccf84ca 0x1c0419f8af899a3))) (q (q (w 0x335624386a699a7 0x186a66bc6730d41 0x19bc34f4cd98422 0x33761f184e099b7) (w 0x130a66fc207044d 0x1c045574ce18a36 0x1bbc0738a0a99c7 0x339624e84109417)) (q (w 0x42446e86f3193d 0x339e1028226993f 0x1bac3808645192d 0x33a61388666992f) (w 0xb8a639cc731321 0x164a675c2c10dde 0x156c39b4ced8eb2 0x2f862ae8be099df)))) (q (q (q (w 0xc22678c1e119d5 0xcc441b413d827a 0x1834039822699e7 0x30a422383b899eb) (w 0x122c51a4cf7880e 0x1f6251ac75d083a 0x2454007800d0022 0xd8e1b18b6a99f3)) (q (w 0xa741238a3714aa 0x3bc3ec429d8552 0xb0c16f4b6b81ce 0xa4c4cd4cfb83c2) (w 0x19b414b86a09337 0x8a267ec4d71432 0x135267fc201052e 0xf41f34d01895e))) (q (q (w 0x340e203841108ce 0x20d2682c02b03d9 0x9c40fd4d07867e 0x26222e7c5cb0b9e) (w 0x17bc5c84d098b4a 0x6640c287ec8bdf 0x27ee0cb89fa9723 0x342e06a80e10eed)) (q (w 0x205a686c51b14b5 0x209c006800f0022 0x14a425c89d89a1f 0x1b343ac8ab693b3) (w 0x17c42fe89429a23 0x34564e48a709a27 0x1c9413282fd048d 0x1d4c2b94d178e52))))) (q (q (q (q (w 0x9c00e82209a33 0x314625c8c509a37 0x347623d81830ae9 0x1ac0ed82a10449) (w 0x34263038d089a3f 0x3486142846d0cf9 0x2c14691c6cf15b5 0xd5c3b083811566)) (q (w 0xb8406287c0960b 0x349e0778b149a4b 0xb0408280fb0f82 0x34ae12c82209a53) (w 0xbaa696c3531899 0xb8c16c82191392 0x2e1a697c2c11106 0x185443f88850c66))) (q (q (w 0x178c17a886f0c26 0x80c3e04d318db6 0x34d61d085b49a67 0x7340e38d2910fe) (w 0x34c443b86db0bc6 0x71c69a4d3190f2 0xbdc4064d35839a 0xb7a698cd311a6f)) (q (w 0x220c0ff821914a6 0xb04698887315d2 0x34ee17c886e9a73 0x1bbc694880d1a72) (w 0x34965a68d249a73 0x21f469ec7450ae5 0x5cc17c880d037e 0x2ea43af8a770a82)))) (q (q (q (w 0x82c13a85270c32 0x220c1988a53105e 0x21cc1608ae910f2 0x2ea64378d391a62) (w 0x2ba413e8ad5041d 0x21f45c988849a7f 0x2e4e3a087610ebe 0x2ea469286c31a7e)) (q (w 0x10443c870d0bc6 0x34c443982c115d2 0x2e4c1bf4ba99a72 0x2ea40ff821d14a6) (w 0x21cc1ab8ae91a72 0x220c38688791a62 0x2ba25c9c5e30582 0x2e4c4438bc50432))) (q (q (w 0xbdc4394ba98582 0x4143e04ba99752 0x34bc07380ef1a4b 0x20345c988870dda) (w 0x2be45f44ba99752 0x1d5c03e8b1917ca 0x1c0437682c11106 0xb840738d2497cb)) (q (w 0x221c37682c1169a 0x82c30c4be99726 0x281c4e48d2905d6 0x20345f28be9067a) (w 0x2e4c44382c11106 0x2ea469d4b939752 0x3bc5994b939726 0x41407d87c09753)))))) (q (q (q (q (q (w 0x2bac2a08c5897cb 0x21cc41787470a4e 0x7fc2f38a5314aa 0x221c185888105d2) (w 0x21e416e8ce7044e 0x3bc0ef806f1752 0x7240848be510f6 0x21fc36e8b931106)) (q (w 0x7411341c99a52 0x7644e44be583be 0x2f943e08039044e 0x3145c9888305d2) (w 0x21fc3198b5297d3 0x149c37787430bda 0xab44438b4d110a 0xbdc4398bc514a6))) (q (q (w 0x7443c882f0456 0x1f0444081df01e2 0xbac02081ff040a 0x71c44180c517d2) (w 0x7244068b930582 0x220613b82228f83 0x34da5c9c0d715ed 0x32408b41c98392)) (q (w 0x3246994be98406 0x91c1a6830905d6 0xb7436181df03b2 0xb044418a5305c2) (w 0x34b40e488730f82 0x72616081c910e6 0x134a3e0caeb10f1 0x1bcc39f8d258a82)))) (q (q (q (w 0x2b1e1058ac69a53 0x2f2a623c20b188d 0x15243e04bcb8b4a 0x404084884f10f6) (w 0x15c43e82f9101a 0x2ea0e4c1c910de 0x1b5a05dc4a3037a 0x302417547c1946e)) (q (w 0x14bc32d87269813 0x34c60f38a629a5f 0x259a699c66914e1 0x7641114d378dbe) (w 0x34ee22383b69a73 0x34fe23d85210aed 0x32d24b3c51b12cd 0xc8c67d4cb5834e))) (q (q (w 0x150469e4d418dde 0x27926a2c1731a87 0x22140df8d4786ae 0x1d043a2874310fa) (w 0x176c23383e09a93 0x353633086829a97 0x27aa6a7cd4b1311 0x19bc66a4d5182fe)) (q (w 0x81c1ec85dc99ab 0x35560ed822a9aa7 0x213a6abc2c705d5 0x2c1443e8101157a) (w 0x12bc4418ae3105e 0x21c4176887310f2 0x15245f64d598392 0x6fc0d3887d109e))))) (q (q (q (q (w 0x21cc6a48d5902e6 0x21c417882ed10de 0x3422427c8790392 0xbcc4064d498776) (w 0x213e0e48871109e 0xeb61d687b50f7d 0x1ed60e482f310e1 0x266a3dfc50d14d9)) (q (w 0x220c4f881b11456 0x267e274899e9107 0x21c437485f91a69 0xbb443949f18392) (w 0x72443881bf1457 0x21fc4f8887694db 0x1d8c536853f133e 0x131406f882e90ef))) (q (q (w 0x21c4374850d0a66 0xc2c16a4a6d8392 0x27c443f86eb0e52 0x21c437481c70396) (w 0xc1d6487f8392 0xc2c4eb4003846a 0x16a42fa82d5170e 0x1ba40e5887f0006)) (q (w 0x1be44068877110a 0x71c06f884f110e 0x28aa001c1c910e2 0x13dc29280030ece) (w 0x1b0406f84c5098e 0x21c437481cd0396 0x12bc53687b50392 0x220a001c84f110e)))) (q (q (q (w 0xbb443788730672 0x71e0e4887105e2 0x72e22782670cb5 0x71a0e6c4e91511) (w 0x221c001882f0eb2 0xe3da880d109e 0x8d60e482ed10e1 0x8d4439875b038d)) (q (w 0xc43e8a29105e 0x213c44387b5101a 0xe0e48871095e 0x2b120e3c30b06fd) (w 0x11842ce41c98ce2 0xeb61638ae6846b 0x21e227bc3571621 0x96c32d40038006))) (q (q (w 0xe3798002905f 0x135a427c06f0261 0x42443d486f8a1a 0xac1db40038006) (w 0xc3da880c90e3 0x1ed664f88148007 0x3312217c391085d 0x32343da480d889e)) (q (w 0x21ce3ad8cac902b 0x2d0243bc7571a65 0x179c4f648798eba 0x21f62f38bd690f7) (w 0x301a43fc6ef15b1 0x13a447148838dd6 0x221e3ab8cd2910b 0x33ea471c60b19fd))))))) (q (q (q (q (q (q (w 0x17dc41c49d78dde 0x276e38089da9073 0x31024f6c5e71765 0x10a451a49f18a46) (w 0x26ce3ad89b29457 0x296a47bc00911ed 0x18843214a358dca 0x28763738a1c8c87)) (q (w 0x2f7252dc6e51759 0x1abc52c4a6d8dce 0x2a263af8a768d5f 0x2a5256cc75f182d) (w 0x6c45824a958dea 0x2c162fa8b8a95cf 0x2f3a5a0c6f31a01 0x1b9421b4b878dc6))) (q (q (w 0x2e2e3a28c0e886f 0x33f25d6c75f18f9 0x1b6c62c4bb38c16 0x2f5e17a801a979f) (w 0x296a47bc06711ed 0x10d45364a5b8a46 0xc1e066830694db 0x10da5eec36718fd)) (q (w 0x1d3c58f44378a46 0x2eb63768bac963f 0x301e2068029184d 0x305e2f985fb1269) (w 0x1126222844902b1 0x31d2605c0111815 0x72c0ad4c2795da 0x1db2620c4d70397)))) (q (q (q (w 0x1d644fe476d8006 0x31d63ae8c9898b3 0x20d25c0cb810e49 0x111c26b4c7d8a66) (w 0xf0425b84d498ff 0x12742774c8d8dea 0x172a64cc5970b32 0x32b62d08c9f8782)) (q (w 0x1b5a5eac93917a9 0xcf426b4cc58e02 0x1d6c6524cd38c9a 0x1af435684c4994b) (w 0x33ee080886c8d5b 0x80c1134cfd9056 0x1f342a84cff80c6 0x18d42d845518f42))) (q (q (w 0x148c52184c28c6b 0x30160778c048f9b 0x241a680c549163d 0x2ce659c893b0bf2) (w 0x59a699c6770e7d 0x3ec43a4d358c66 0x283650681329ab3 0x356e3a2874f129d)) (q (w 0x2e2e41f8b8b124d 0x35763f6818f1059 0x35740bd81830fd5 0x2a8e3158aa28fd7) (w 0x443fa4d5d8bc2 0x357e401800f001a 0x166211ac2350b2d 0x1a1a6b0c4970a62))))) (q (q (q (q (w 0x2ba26b1c26d04e2 0xf545554d65840a 0x240308c349557 0x1264246800c80c3) (w 0x12663ac8ba0891b 0x30d647986530e49 0x10d62ba84350ae5 0x1dda4ffc00313fd)) (q (w 0xc3b847778006 0x1e00180068ee3 0x1e7204bc003012d 0xc11c479d8006) (w 0x2ed60018bb48473 0x1e7a17dc00305f5 0xc685479f8006 0x342e27e85688007))) (q (q (w 0xe7e3cf839f0b61 0x176a6b3c47911f5 0x35a62d282050c0e 0x35ae48e81d11129) (w 0x1e4e3ce879303f5 0x21d26b6c4790d0d 0x24bc008800d001e 0x192c249869e9adf)) (q (w 0x35ce3bb841a9ae3 0x35d629a852d1a1d 0x343a55fcab3157d 0x2c445af84fd08d6) (w 0x2e744bb844b0eb6 0x1eca6bbc3330dda 0x6d41c14d7988f2 0x35de1ab8d768707)))) (q (q (q (w 0x31fa6bdc17b14cd 0x7245884c7f888a 0x18cc2e188208393 0x35f636986c90c62) (w 0x35fe114801f0445 0x56a6c0cb230035 0x177a6c1c26704ca 0x7a42df4d859492)) (q (w 0x81c1ef85dc9b0f 0x151c2a187c29b13 0x36364e4873e9b17 0x363e3a8874311a9) (w 0x34c6c8c39d1ae5 0x1b6c57b84c301ba 0x364e1e183bd095e 0x846cac0290261))) (q (q (w 0x146c3a64d97876e 0x366610285e08e9b 0x1a7a6cdc2f1113d 0x3676314862b093a) (w 0x108c2dd88710b79 0x1312438c62d0c52 0xd744344d9f8a36 0xf601e83e09b43)) (q (w 0x16da6d1c5bf1271 0x180c2ed4da58c66 0x83402185e09b4f 0xf3a6d4c62d0c56) (w 0x4c26d5c7c30f76 0x4143d64dad818a 0x18bc39c4daf81f6 0xe6c2654db18c56)))))) (q (q (q (q (q (w 0xd5c3af8db09b67 0x29140f58dae9b6b 0xbe445c88270dde 0x24e444f837b05e2) (w 0x36de1ab8db086f7 0x18e43cf437b86f6 0x43c10782ea9b73 0x90c26685690582)) (q (w 0x10a43b0873f0b8e 0x31ec0e888b9085a 0x1d6c4a68633113e 0x18bc31583570dba) (w 0x36dc3af894906f6 0x2fe41608c089b77 0x31ec0e888b91b76 0x18cc2e386dd0486))) (q (q (w 0x1d7c4a4875b129a 0x36dc21684230852 0x74644f837b06ae 0xb041bdcc8105d5) (w 0x320631584f69813 0xeda6ddcaeb1229 0x146c48a4dbd8052 0x1d0c39f85410ae2)) (q (w 0x35bc23f862f0c56 0x10a46af8db10ec2 0x25241558423085a 0x7461ab81d1055a) (w 0x7460e88c811299 0xada523ca4705d5 0x13426d8c60d0c12 0x291a6dfc5e10776)))) (q (q (q (w 0xbe444f820505e6 0x108c214842d1a1e 0x227e1ab81d11282 0x18ac31787410e71) (w 0x34142dd4a4786ae 0x18b42ed4dc18b7a 0x12bc48a4dc38c56 0x370e1028dc29b8b)) (q (w 0x371e6cd81d11282 0x253252eca5d09a1 0x11f434486331622 0xaac6af860d120a) (w 0x252452382870bc6 0x366c3038bd5055a 0x10a4211842d1b8e 0x18ac1ab81d11282))) (q (q (w 0x187434e8738948f 0x36bc693862b0c5e 0x22e416082eb040a 0x25041ab889f148e) (w 0x2af448a4d5f83a2 0x6ec09884e91ade 0x8fc6af8db100ee 0x10b421484230486)) (q (w 0x40443481091246 0x7444a08daf01de 0x291e52388b9113e 0x291c2ec83bb14b9) (w 0x18ac31781091246 0x7444a083570c5a 0x3bc3d641d1913e 0x15c00d489f81ce))))) (q (q (q (q (w 0x182430682b4948f 0x29760e88243047e 0x18a41cd83a11b45 0x1cfc1b48868957b) (w 0x18ac31785410a92 0x366e5eb88d09abf 0x264c2de4da383a2 0x18a412282431272)) (q (w 0xbdc41349938c5a 0x23446e3c1091b63 0xbb445c4dc983a2 0x37246d483e09b97) (w 0x8146e185e114ba 0x368c31684290c56 0x18b43158d9894bb 0x368e28684c29b33))) (q (q (w 0x23426d4c5670e7d 0x37260e88dc385da 0x74446881011b61 0x4cc35c8d289b9b) (w 0x1d743ac8949129a 0x1ce439f8dcd0ad2 0x10b4214862b0c5e 0x2f940e64dcd9246)) (q (w 0x2bec6d7892f120a 0xda44348dc5030a 0xdbc17b8173104e 0x23441438dcd0692) (w 0x248c6e488b903a2 0xbaa6e6ca5d1282 0x1bbc4c94dcf8582 0x36bc6d849939272)))) (q (q (q (w 0x253418c884912ae 0x22e40e888d10dda 0xb045464dd18616 0x22e44c98dcd1ba2) (w 0x9542d94a8d9b92 0x371c5464255849e 0x33ba546c1d111a2 0x3162677c62b0c5e)) (q (w 0x12bc31584cf0a82 0x2ea46d74dc7922a 0xbdc45c88271b93 0xf046e34dcd85da) (w 0x36744828cef1246 0x1d444a6892f1292 0x2a343a087470ea6 0x25040e888d10de2))) (q (q (w 0x9cc3cf4a8d94ba 0x1bc0ef822684e7 0xb8c07683449b3b 0x371e122823f05be) (w 0x33726e8c6c905d5 0x4242b44cdd9962 0x374e21684290202 0x366a6eacbed1229)) (q (w 0x1cda546c1d1151a 0x18bc17b88271ba6 0x15ac0e888d10c56 0x23446e6876a9baf) (w 0x375c34e82b50ad6 0x90c0e8823f151a 0x7543c5879c9b9b 0x1bec28a87108f3b)))))))) (q (q (q (q (q (q (q (w 0x1ec43d083ab1baf 0x10cc22b84810f96 0x16cc2d886890032 0x168414388eb0c3e) (w 0x24e43198a5d1282 0x1bc42f183e90c26 0x1b6c0538a5d1282 0x1bbc6e343ab929a)) (q (w 0xbdc45c88270582 0xeac30b88d105da 0x252415c82b5043e 0x8fc3a0869d0eb2) (w 0x2a3452e81d10486 0x36ea10fcdcd125e 0x18ac31787370a82 0x24bc10f8cef1246))) (q (q (w 0x86c107421f9b9a 0x264c45c403b8076 0xacc030820e8437 0x16a443d83bb161a) (w 0x25040e88423047e 0x297410f803b03ea 0x2412030c49d0486 0x139427489230782)) (q (w 0x127c10e840e841f 0x8fc03082b9056a 0xeec121803b03a2 0x7d452e894110f6) (w 0x28244914061843e 0x264c0fa89050212 0x87c10e82ed1172 0x25040e888d117ae)))) (q (q (q (w 0x22e44c9806114ba 0x2f5c10f821d05da 0x21ea030c1d111a2 0x22e44c98061041e) (w 0x23445eb82ed043a 0x250410f81f503a2 0x183c15a406194ba 0x744121823f043a)) (q (w 0x1846d842b3843e 0x1860e888d1125e 0x234410f821d17ad 0x1bbc6e542b983a2) (w 0x74446882b910e2 0x2f5c176821a8573 0x23442d482b90566 0x19943cf421b83a2))) (q (q (w 0xb402087ac8567 0x212405780f901da 0x6444018869104e 0x102c0cc8185032e) (w 0x85448a8abd120a 0x2344030887b0776 0x250410d893903a2 0x87c01d821d03ea)) (q (w 0xee1cd824314ba 0x1bec31e827306dd 0x2e6438a871b0076 0x253428d89f11a1a) (w 0xb74171830b0dda 0x209c10182c1113e 0xbb417b82151172 0x196443d845b17ae))))) (q (q (q (q (w 0x1d4c10d89390bce 0x1bc448a86df00c2 0x234414388eb0c3e 0x7d452e894103a2) (w 0x18cc63d403b843e 0x1c3cb4061839e 0x146c4b440af8b9e 0x86e0fa887c83a3)) (q (w 0x8762da8c530b61 0xbdc4a48db511a1 0x1e3c0ea421f904e 0x9ce1e5887a8487) (w 0x1c4215cc49f0b29 0x248a1d5c6fb09ea 0x5fc4348aeb1b52 0x2454315862f17da))) (q (q (w 0x120602183e08847 0x24bc2cac7611b6d 0x2c122e7cdb111a2 0x234230fc5a10742) (w 0x209c4a682f71902 0x304c1b485688d3b 0x10a4315862f0e72 0x36844684429885a)) (q (w 0x108c6ea819702fe 0x209c2e7821f0e9e 0x36644a0421f8d3a 0x18ac3178b948847) (w 0x150417b88d1085b 0x1f3210fc827043e 0x18be36d85cf895e 0xffe1ff83f90b7d)))) (q (q (q (w 0x87c1dd820f0845 0xb740d98344841f 0xd1603781df0262 0x3714379820f09a9) (w 0x2ea40778344841f 0x8fc523820f1b5e 0x1654497821f048a 0x370c45c420f925e)) (q (w 0x83e4978595041e 0x8fe4918109043d 0x664401420f841e 0x83c23884a112f6) (w 0x18a431586150d46 0x372410f403b8076 0x254401d8904848b 0x9143b58b091282))) (q (q (w 0x10a46af862d1b8a 0x2344107856b099a 0xee4688dcb1b36 0x87c01d8dd30859) (w 0x261201dc20f0ad6 0x14342bb420f8742 0xee01d823e843f 0x8fe22e84550d0d)) (q (w 0x2d7a122c55f0931 0xf2c26a43458eb2 0x18dc34444238eee 0x1dd43604429886e) (w 0x2d02216c627046e 0x1d7464c44998796 0x10b6312842c8b2b 0x18a636f851517dd)))))) (q (q (q (q (q (w 0x2e0a315c3331a0d 0x26dc39688d30e82 0x18b6376870112ea 0x1a76295853116f1) (w 0x2eec5e2802701e5 0x1a8e0208ae881e7 0xcbc42087611905 0xec16082dd0662)) (q (w 0x2fdc3a189468eeb 0x33cc16e47ad972e 0x16d406780d7039e 0xe2c1c888bf098e) (w 0x1ec617c801a8723 0x21823e5cba110a9 0x1b023e6c1a10372 0x353439f46ff8dfe))) (q (q (w 0xa2c12582fa9007 0x22c2413c7430d12 0x91642988bd048a 0xafa424c011111d) (w 0x3c4244869800e 0xce44b84849801a 0x15da44fc6eb10e3 0x218245cc1970ea6)) (q (w 0x40442d48d18202 0x241619d8b5091d7 0x24564088d771055 0x248e076833116a1) (w 0x2592497c0ed138d 0x22f445988bb0eb2 0xef46b949399162 0x1d9c1c343bd8746)))) (q (q (q (w 0x1d844d849418666 0x25260df894110da 0x20d24a6c6ef1709 0x1e7a4bdc8d5125e) (w 0x21aa0fcc3c703f2 0x18b441a49858202 0x248a316c8d50c56 0x227c41949238362)) (q (w 0x25ee4bd8812913f 0x4a4c9c20d0bb9 0x297607389f1820a 0x37428b85251ae5) (w 0x189c31286c08a2f 0x127430784068a4b 0x25ec4524a8d89d2 0x180c3348b2092f7))) (q (q (w 0x2e0e3758970957b 0x34524cfc1b3133d 0xec4e44b958076 0x148c28a87c29733) (w 0x24a4299884297df 0x23f4299883a9827 0x191430785be98a7 0x31f663e88c89903)) (q (w 0x20844218ae71195 0x2e0a677c03b1252 0x2e0e01d882b158a 0x33ce43685331059) (w 0x2354465896511a5 0x3ec0f587e092cb 0x341e49e8ceb020a 0x1c9432989c916bd))))) (q (q (q (q (w 0x272601d86eb0e02 0x34563ac87571261 0x24ec43187571741 0x35de4c288289abf) (w 0x357e6af89c90eae 0x19c43458a1909ad 0x304c0d98c590b32 0x24a4410893b1086)) (q (w 0x211a609c03b1a2a 0xef26ccc92d0a66 0x26921dec39d0786 0x97455a89fd05fa) (w 0xec3808af91902 0x32065d0885a934b 0x12bc6cdc3bd09a9 0x13a46444da181aa))) (q (q (w 0x36a62a68da09913 0x21824cfc533133d 0x6a44164daf9742 0x36bc644899f1b63) (w 0x2b9c425499f9902 0xec414893111a6 0x27264e48c129903 0x10cc609c43b0d11)) (q (w 0x38411f8da90f66 0x304c20d423f8a9a 0xd5c5bf4b6396c6 0x24cc573884c9827) (w 0x36be01d88d51056 0x36d63ad87591191 0x1c043ad8a7510a9 0x36ee60987ca9b6f)))) (q (q (q (w 0x32226e1c6690e71 0x20d446488c313a6 0x19a46d34dc59026 0xd5c39d4da78b4a) (w 0x372622c84d49b8f 0x1ed425780030836 0x37363af8dc69b97 0x326640f8c991051)) (q (w 0x24cc4648bc51161 0x25ec3ad8dba9ba7 0x1ec42a4851d19fa 0x2f5c1788aeb0a82) (w 0x36ee082887492f7 0x24cc46489771161 0xbc4286897b1bab 0x1b7c2628bd700ae))) (q (q (w 0x2ffc4a3497b895e 0x22c43b188ba9bb3 0x37761e184d49bb7 0x27226efc0010f66) (w 0x4143f049c99a2a 0x20aa6f1c0fb1bc3 0x2122683c8bd1a0e 0x22ec294852f17c2)) (q (w 0xec45887591272 0x24e601d8dd89093 0x371a468c8d1103d 0x37964528dd98e02) (w 0x145a6f3c6cb0b75 0x2eec464451781a6 0x15c5eb89331162 0x37a64bd80cf05e2))))))) (q (q (q (q (q (q (w 0x204c6f5c10110a9 0x37926f7cbbb1bdb 0x37bc6f2c8a50eb6 0x37a42a48cfd17ae) (w 0x15043d8897b019e 0x16ea4bdc2f115d6 0x2ab41c04de98c06 0x7b26f7c03b037e)) (q (w 0x16946f446538ca6 0x25ac45d86eb1bd3 0x257a6f8c8b3116a 0xec123495f8076) (w 0x277601d89dc848f 0x26ca1a7c03b069d 0xec50c49b38076 0x295601d8a549433))) (q (q (w 0x294a501c03b1405 0xec5594a538076 0x230601d88c09567 0x25fa565c03b1595) (w 0xec53b497f8076 0x26fe01d89be94ef 0x281a562c03b1589 0xec03e4a078076)) (q (w 0x2d2601d8b4880fb 0x2a6a006c03b0019 0xec4dc4a9b8076 0x2d8601d8b609373) (w 0x42007c03b001d 0xec47740118076 0x2ffe01d8bfe91df 0x300a52fc03b14bd)))) (q (q (q (w 0xec5564c038076 0x2eb601d8bac955b 0x2a22608c03b1821 0xec56c4a898076) (w 0x2dc601d8b7095b3 0x2b3254bc03b152d 0xec5f54acd8076 0x320e01d8c8297d7)) (q (w 0x28e2643c03b190d 0xec4494a398076 0x2b9e01d8ae69127 0x266a68bc03b1a2d) (w 0xec5d9499b8076 0xa7601d829c9767 0x32d2246c03b0919 0xec6054cb58076))) (q (q (w 0x2afe01d8abe9817 0x36126c6c03b1b19 0xec5244d858076 0xee01d81c89493) (w 0x25ea0e4cc891175 0x2e5a6f9c2110e1a 0x9326fac94b0e8a 0x35da6fbc8cd1732)) (q (w 0x1d7c45d4df99512 0xd5c1c08df91bf7 0x1e9c19082491bee 0x150426a83cf0f72) (w 0xc2c2a385490ad6 0x84c01a80aa8f4f 0x66c125824f0096 0x1e043d487870642))))) (q (q (q (q (w 0x1e9c00280e30f06 0x1bf40b9814b104e 0x173c2bb871b0df2 0x10cc1ce843b087a) (w 0x152417887b1095e 0x5c260821115d6 0xd637986df0e8a 0x92c129809b0155)) (q (w 0x75a025c321045a 0x92c31f409b84a2 0x358c31f40ab851e 0x2ac10981fd045a) (w 0x66c025871b0136 0xfac1f686fd0aee 0x34c06084d50d82 0x152417884af0eee))) (q (q (w 0x1e443bf80170f66 0x106c3c487ab0f32 0x1e8c3ea8d8b085e 0x25ec3a28df5006a) (w 0x1b7c6f984c10de6 0x1ed457585470a86 0x1ecc6ee82110f62 0x5c4bd8df5006a)) (q (w 0x1bcc36f84af0982 0x151c6f987b10f6a 0xd61088aeb0a86 0x25ec025c6df19c1) (w 0xd610884af006a 0x349c04dc0fb1b75 0x207c49488b10582 0x294c16e40ab80ae)))) (q (q (q (w 0xb0461b88d683af 0x2aa0fec813106a 0x2ae10887b105e2 0x19dc5584035806a) (w 0x1d841ae873d0702 0xe1413d8a52845b 0x9463b081bf1bde 0x1c6415d86ef142d)) (q (w 0x189c45b8525126e 0x2bec3d942538c42 0x15dc0a5871a851f 0x1ed414784330876) (w 0x2bac2a185470f62 0x12c00b851b0422 0xfb636f8745095e 0x10be00b87b5051d))) (q (q (w 0x214a21ecdf91bd9 0x149640884c18202 0x15dc4138173087a 0xfb421784330876) (w 0x146c3a2804b04a6 0x1bcc36f84af12f6 0xd406782f10f62 0x2bac2a185470a92)) (q (w 0x7f446540358422 0xd601a80aa83fb 0x202a055cbf71051 0x94e4b9881f035a) (w 0xdea1f6cbf71261 0x10f6160835715b6 0x2ac1f681bf0ec2 0x18fe1988b848157)))))) (q (q (q (q (q (w 0x1c660d881bf1081 0x1cf23bbc63f1081 0x1dfe556825184a2 0x20223c1c7610e32) (w 0x1bbc3bb87830c7e 0x29da31fccef03fa 0x2bec4c647778ed2 0x2a840fe47838262)) (q (w 0x229401a87b1095e 0x37cc46a821105e2 0x1e1e28d8d3683fb 0xb0457b86b31081) (w 0x207c49488b10dde 0x7f410882f10f62 0x2972359c0350f0e 0x1e9e076879981de))) (q (q (w 0x1d84160887f1905 0x33bc31f87a71012 0x204457388328c7f 0x1ec43598af70c7e) (w 0x844575854105e2 0xd601a878703fa 0x223a0fec7611471 0xd44bd463f801a)) (q (w 0x40441640358422 0x1e9e4a689288d67 0x210c1608d2713e1 0x8445eb80348f53) (w 0xa2c1448482806b 0x73c16e85248513 0xa2426a80330426 0x52c3cf857703ee)))) (q (q (q (w 0x33c3da830b063e 0xd5c529837c8517 0x373445d45259bda 0x15dc0b98525114a) (w 0xcc10982870512 0x1e7c13581f709aa 0x1be42d7863d0c66 0x1ed414587150e36)) (q (w 0x150c6c587710626 0x15043da85490a8e 0x1afc38d40338de6 0xfb40fbc63316a6) (w 0x84e02b88b11192 0x15043d882f10066 0x34c067821115d6 0xd46308a5b01ba))) (q (q (w 0xce36f84af0986 0xa2645883ed1191 0x20444fc89cb0391 0x1d0c52382888393) (w 0x150417880330e8a 0xc82019c21115d6 0x1d7c6bb428b84aa 0x37b41ab83218e7a)) (q (w 0x7e432c86610a82 0xa2c38d863d0c66 0x36ac2d086c10dfa 0x38c00280c109aa) (w 0x362c20d87810f56 0x12c1d483a1074e 0x15242a385430e8a 0xbc437986df095e))))) (q (q (q (q (w 0x84457587b10f6a 0x84a0fcc033006a 0x33c575854105e2 0x84e01a86df03f2) (w 0x19a4145c3570e79 0x130c6e281c90156 0x1d0c640828918c2 0xcc0fc82130e82)) (q (w 0xbc43d886df095e 0x16a41088aeb0a82 0x1b7c25784c5006a 0x232449188408067) (w 0x1e92055c81f1162 0x1da40e441f98472 0x291c05541c9914a 0xcc286851b0a4e))) (q (q (w 0x8443d882f10b52 0x73c5d14033806a 0x2ae076833105ba 0x2ac42385270f59) (w 0xcc41288b7119e 0x150417887b10dbe 0xce01a821115d6 0x2954055cb171b19)) (q (w 0xb8c16e86c30676 0x22c442082c101da 0x1d7464c4213903e 0x2f5c01942399052) (w 0x2eec45840338422 0x37646f643ed9266 0x14962a0854919fa 0x149467e875b1bd9)))) (q (q (q (w 0x84457587b10a92 0xb6c5f345258066 0x374c45883ed0666 0x15c29288c91266) (w 0xd42d4821105e2 0x8b44a240338066 0x22f201ac93310da 0x360c32d422d9bca)) (q (w 0xca16dc72d089e 0x281a019c21117ae 0xb641708d8d162e 0x14965cc873a87db) (w 0x16be3ac870112fa 0x1afe408881f1056 0x56a3d2c0110fc1 0x3c3f342db85b6))) (q (q (w 0x5423d5c00d0022 0x77c0eb41518066 0x33c08581ff102e 0x1e1c08782c105d6) (w 0x204c415880b06aa 0x108c20d41d782a2 0x130c5cd80d1074e 0x1b7c2578c57098a)) (q (w 0x2fdc4a147ad8de6 0x101c46147b9919a 0x1d042bb84710ebe 0x1f5436587368fab) (w 0x1f5630586690bb2 0x234c413c2c11ac9 0x10223eac7b90faa 0x248e480880100f2)))))))))) (q (q (q (q (w 0x230a4a6c60d080d 0x253452782c115d2 0x15dc238847f1246 0x47608e87d50e9e) (w 0x2a7c38d824f03a9 0xeec08e47d58c66 0x130c3d6839b09aa 0x1b7c25784c518c2)) (q (w 0x151c2a080330de6 0x13b40a881d70a86 0xe0208ec4cd0ad6 0xd741608adb14a6) (w 0x202c46882530ec2 0xda417541d79026 0xd24a6c2c11247 0x37242a8403592de))) (q (q (w 0xe4426183a712df 0xe4637986df095e 0x21a43cb823103f5 0xd642e683cb000e) (w 0x9cc43440078b42 0x1c333823104e2 0x131406084230fba 0x1b7c25786c118ae)) (q (w 0x8c62d080330de6 0x1e2d080070d81 0x24ca118c2cd0461 0x1cf43a087611506) (w 0x363c541427386ae 0x1c330827311aa 0x1b0462b84c50182 0xcc37986df095e)))) (q (q (q (w 0xa4c55840078b42 0x1c11842738702 0x29e44a64007859a 0x8c63dc882710aa) (w 0x2352333c7431505 0x1c1188667006a 0xe4420a841909f6 0x75c2a080330dbe)) (q (w 0x266a003c11d02a2 0x1d841c283810646 0x202c40f825306ba 0x1d7c49840359026) (w 0x1b0c522411d8ec2 0x320c6e381d9065e 0xf2c3b841d78582 0x1f0c26a80dd01a6))) (q (q (w 0x1b7c2578a5b098a 0x1d840eb40dd8de6 0x204c40f81510463 0xcc40dc899c8723) (w 0x209c3d6892a882b 0x10660a883910462 0x33c06b8a5705b9 0x1eb63058bda8f2f)) (w 0x8ec0ec87970989 0x12bc469875d1906 0x3cbc2c10dbe 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(3,2810140284705991388134493701406866274574139422),(6,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(13,1376296),(25,57180443811881),(26,54710129021658808197562392),(29,1139543209829449917),(30,963883583378350217),(31,113260906135695),(37,563003285440184388),(43,1843241),(46,9003029036947452944562),(48,6087988558056831901797),(50,7785431306752970793092),(62,140754468446389),(68,4462669916623847844076646281920645),(73,515044718053547161499015979150),(75,17614177678839714107991178874240344081),(76,92369245470760),(77,123155571048544),(81,131401304367238),(85,1126021964580118700),(87,19608222563471558257265569583452962820),(88,8744279165676485886020),(93,72846082459332233862955144),(99,837758051981418645),(110,1393940871913791707739269882980977184793444381),(121,9334921795541388165266),(142,141300197097568),(147,53332153090079),(153,4722929499900859949116),(154,117658348617861),(158,75564874335441879278264467),(166,544759509646406076895413289100),(168,756688307261988949),(178,98966315237428),(179,4722875449006065319953),(210,73753367372096930460377261),(227,1153027620231053373),(228,2687550171330612506508769853593609832833122328),(229,594282856124500891624589729940),(230,8301940149613870915732),(232,54708616267050325069439049),(234,10773132750418941878276),(235,1153043563351023785),(242,1080989266169634856),(247,972865490711117959),(251,3671482607202819255462069764137052),(252,262462633392378466706752110620),(253,1324083581899038726),(254,1013431974902358173),(263,35062686146501874832449572),(265,67708036991431079761248280),(269,91816603738213),(270,5922750837791199965689772211765252),(271,995365892903272480),(278,999898081644773428),(280,1013431974902538409),(282,9445746396616225054880),(284,4564091872697884560157849827409944),(287,784726025329293474029285770665889068234004635306328055829),(289,14905203422929881440260),(290,810716109090488350),(291,12483674284),(293,4722929496600915353645),(294,76171551048213166906933438),(296,633893310382691691560304844948),(297,869283245211238424),(298,4280113054993776877613),(313,633883637795489103466336616572),(318,1153027620096827559),(324,8265141205718249504820),(325,140753462083777),(327,144296839413387455169735074880007726186500),(334,8892145892378008592529),(345,18777597050402363529304283675741339692),(348,68010268698602296885641361),(351,1819486138784964626),(364,1098977826827509908),(365,42041906573286160531337529889851154580),(366,103366241058964),(371,9445872482560035258516),(381,21270183520993843931090893664309051420),(386,140752388055195),(387,9445732883068228214939),(393,4722929496600915435549),(400,71939277490738352139517976),(418,139103322226878),(423,106115691282591),(424,4722803379867624931359),(428,4353927054535982620742),(433,9224218816401206665373),(445,1035932379846656168),(449,77378373754336014173970577),(452,80273342496835),(456,4503143112247910642292442182189080),(457,108311694327940),(458,109411205955716),(459,116008275722372),(460,124804368744580),(463,10597091255186772397815503801025967503148503646252),(466,3837377671030823256069),(469,4722929496601989472347),(470,9224227824150619873437),(475,112163609419908),(476,125358017388676),(478,2150158273491421285300415744196626),(486,12027664488512367419431),(487,12027736546106405347334),(489,1044962122311262409),(496,963883583378350214),(497,1035941177416278150),(498,1035945575462789254),(499,1035945575865442438),(502,76473782561662517093220500),(504,3837377677628094857224),(511,8707894637619850805385),(522,77380144799395826363605149),(524,166137753487504403071644354510747108369473803760812096),(525,15053020595190753755202),(527,112709740839044),(529,1012670619247540833864292384772),(530,113809252466820),(532,38690238422650499180896304),(533,120406322233476),(534,120896935915540699075215378),(535,144296839413387455169735074880007725842453),(538,576514084926234656),(539,576529477485076557),(542,9445768899768605802656),(548,7564052382712339865754),(555,4353900032388126875727),(576,117661570236615),(577,2271892346101135253292025345753104),(582,1013429776952729733),(588,56630687997959),(607,119861130453138),(608,98966314582046),(612,414377900465750036),(613,50583239688212),(616,6308945990),(619,1153060608667254972),(623,14966915271),(635,16980492481),(636,522469789684899860),(647,4722803382066983731231),(651,262471398990104467994314973190),(652,4722875442959556911136),(658,140754267390124),(669,138553499295900),(671,9445872513900143747292),(680,262472306053458110236139733022),(704,76473782561672966145056988),(712,7010564481112278597672),(714,72846082666534654992187544),(721,1153060604975915181),(723,15436906723),(727,1139534415682830517),(735,1062977070777794724),(738,1071984270166614182),(743,38690238463189493031280717),(744,4058752127208035762214),(747,49872912988595657131204700),(759,4353940564784773193801),(783,4612194981816908292169),(788,576529477887762492),(789,1139514621720789020),(790,4462605536486921704839345655513116),(791,4722929499899114987597),(794,35063018201414797586178116),(799,65894058146388948185825332),(800,307042983687519092713074475045),(801,307042076661112988414421516332),(809,76473302878739515617616004),(812,4353927054535982620710),(813,1080994217999302828),(814,1135039063399170220),(815,1135037413527748780),(819,4612235521361185644636),(830,1080995317645164718),(846,8302030241949530955840),(849,12953469063),(854,54432000286740),(855,576529477954854972),(857,85772174868508),(858,6308945971),(861,4722929496600915443763),(863,67103500240619670923018264),(895,8194400524672609390241772781125682),(908,869283249036984348),(917,972895731106570438),(919,56631157776457),(934,4612122919273994133535),(938,4169401060404647960601),(950,247610980104290664207699984388),(951,4280081520999218257940),(952,1787965337157812228),(953,9003029041897000100018),(954,67102504247066073523552284),(955,1085491218207908000),(956,1099002568590901426),(957,3252489),(958,3350797),(959,633893310382691686611093233812),(960,3252501),(961,31904717463228952511589617998544650304),(962,3350805),(963,563003285574426644),(964,3350817),(965,3252517),(966,3285285),(968,3350821),(969,32038674249289998237229062),(970,3285287),(971,306291020200398477809100620161493649326105),(972,815237304729903132),(973,14352044320389790793794),(974,262460819671553603842240454660),(975,262470492037476332793191841836),(976,14499618272979467206722),(977,14942340130748496445506),(978,76170370343991457789018236),(979,8264988121267560022112),(980,6678424000347165720604),(981,1035947774888738918),(982,1085494517078237350),(983,81919790997589),(984,1376281),(985,2150183033198643116711202311913476),(986,548888),(987,157909629654286698483545790378371950616637),(988,8486502172536989335616),(989,3252551),(990,3285319),(991,995403827329540178),(992,9003029036946714640556),(993,14610298737421724516418),(994,80273342496875),(995,756685010740740136),(996,594245072100710509292062048272),(997,9445872498503691272222),(998,869283249305419806),(999,1026900988382969956),(1000,900800198816596040),(1001,8892199941621991858333),(1002,26673832299142143775676226764652168522918502137860),(1003,1765472634030112814),(1004,80273342496852),(1007,864771401797632064),(1008,1134987379439861884),(1009,1080944183911415920),(1010,963850593599782998),(1011,1035908187637710950),(1013,711654512695975969),(1018,657604719426961424),(1025,619037122036018020260346921040),(1030,138554573168781),(1034,5704802357),(1035,684627416702812184),(1043,127006546501801),(1047,1080994217999302833),(1052,4612194980715517452305),(1060,76471199476999763895517236),(1063,7969754636150751002757),(1068,711649014467035166),(1076,19949416080169151068422148),(1079,1153060608666992733),(1080,1139544860908855453),(1081,139103590424749),(1082,1008886589873487968),(1083,139104396042430),(1084,1085491220020134095),(1085,56631627399206),(1086,60480052568102),(1087,125906229502109),(1088,8560149533948669903012),(1089,9445872508951535780027),(1090,8892362091551219982469),(1091,1139543212245295261),(1094,77379443782600725261574342),(1095,810728206269186100),(1097,9002880407714322096305),(1103,76473007690309087248416796),(1108,309519165997544756919897989124),(1116,436899746759057433),(1120,1139536612759609504),(1128,123151745007640),(1131,105563385004096),(1133,40546099102847311529354785999358230588),(1135,73752887527039391577047177),(1137,1085494515534733448),(1138,8560262138231931338884),(1139,42540427911503349861769561325069213852),(1141,109961431023646),(1142,77380144857964065217847501),(1143,123710025072775),(1145,633901773896676373164203933900),(1147,8523422693281852891271),(1154,564567155512712779746717704340),(1162,869278299288141848),(1169,11946737823),(1175,139100368904345),(1180,1139532763663040619),(1184,9335065917328211706016),(1188,68009198611783642810122270),(1192,463922444504809545),(1193,463924093772251215),(1194,99517413433477),(1195,846776247090651269),(1196,64877494984789),(1197,6383316631413488566420),(1198,38690238436163497556090948),(1199,12953575596),(1200,137453853196399),(1201,140753462083795),(1202,77379369887488005076975680),(1203,4612208489316315996180),(1204,54708616267050324733894729),(1205,8744567407048492089396),(1206,1067421288924741716),(1207,19608263110958699054210744291680600094),(1208,1139544860908855484),(1210,1139543211641372853),(1211,139102986444981),(1212,8302034753247350628512),(1215,9445818460257979302047),(1216,977365238222061640),(1217,977365238222078024),(1218,131951663906846),(1219,8597047484457519939624),(1220,1044962122311188649),(1221,68311392817365298662866984),(1222,8006751703237483102272),(1223,8006598580850152505374),(1224,1153060609204256956),(1225,1044962122311188615),(1226,1026943867390058592),(1227,7121168378863580069916),(1228,9261116804849248575636),(1229,106115355779241),(1230,9445818439364976648352),(1231,5192923329040677706203254480945180),(1232,9445872508951536042172),(1233,139104663273524),(1234,77380587593330983391797444),(1235,9445818439365111021737),(1236,846776247359185044),(1237,9445818463007429492911),(1238,77380587593332633128796335),(1239,9445872513898734166197),(1240,1153027619291390105),(1241,9334921795542730481829),(1242,9445732883618252595407),(1243,9445872513898734067869),(1244,77380587606836832189685934),(1245,689132662241525788),(1246,8560262140434176327816),(1247,105015844151461),(1248,9445872508949925167261),(1249,47834460618772),(1250,1080989265095893016),(1251,139100368904340),(1252,626464763378462881590645325848),(1253,6641553030194527731764),(1254,725163659089313856),(1255,7895931627206777421888),(1256,8892375584755768656008),(1257,725165861937872960),(1258,725165861937872926),(1259,1031427681311695017),(1260,1139534415481462938),(1261,1130509071734243476),(1262,77379554463061318557016224),(1263,1080947482110205976),(1264,8892375573760652378248),(1265,8560158544446727987336),(1266,9445818439365110866080),(1267,77380144848956864553394345),(1268,140753931845822),(1269,4722803382616873762847),(1270,59380540940324),(1271,8892235973167320187016),(1273,38690238436166246939197500),(1274,130856783601854),(1275,7969714102104837128325),(1276,8412616116498780954676),(1277,711652310518341665),(1278,140754468847838),(1279,262468981064678267941168398340),(1280,4280059003001081602073),(1281,623995533130310267332200071364),(1282,76171182140357687318487176),(1283,139100905971886),(1284,463926292795432998),(1285,1031423831812808851),(1286,2596457949340253378764818509955108),(1287,8560081976655388745861),(1288,76473561146694288360972484),(1289,9335097462319832735908),(1290,9335151503865355395219),(1292,139100905914525),(1293,4280131071041755308100),(1294,3984965149814021595204),(1295,1126034062429536443),(1296,139100368904339),(1297,139100368904325),(1298,9335151503865624019122),(1299,4280059003001081602077),(1300,436895898602479645),(1301,9298244508218461790415),(1302,8412616123095850721344),(1303,4612194978517769330720),(1304,633898146676441616215547707565),(1305,9445818464106941382829),(1306,4722929483406306213948),(1307,16845750444),(1308,1153043563350843549),(1309,4722875442960160522257),(1310,4280099539246220197961),(1311,810733700538114069),(1312,941322697374924832),(1313,38690238463189493366759493),(1314,134153036538020),(1315,1843368),(1316,1040433780048076967),(1317,1099004215777730733),(1318,38690238436163497556090900),(1320,4538421519069932724292),(1321,106115557138606),(1322,103915996954781),(1323,7084401004151520624668),(1324,4722929496600915632188),(1325,563007134804648013),(1327,132507124637873),(1328,66497856775238581375606917),(1329,9335097462319832473764),(1330,887272903971323924),(1331,4722803383716251172893),(1332,140753931976897),(1333,73753035317174659844440212),(1334,468429892288651341),(1335,1126004373065261210),(1336,140754468847806),(1337,1130533811484336284),(1338,137454927200415),(1339,1153054008711487648),(1340,1040437078246555688),(1341,7674552683927042113669),(1342,436896998315434013),(1343,671100122327326802),(1344,4722803383716720926749),(1345,38690238463189494776242268),(1346,53199193175658590463164552),(1347,4169432575156343218193),(1348,132504104640672),(1349,623995531359238162279860240532),(1350,72846230253987597116801177),(1351,9445818464106941358256),(1352,77380587570812985120686244),(1353,4353927054535982473286),(1354,495453140528324678),(1355,16980123808),(1356,1035925232349929606),(1357,1153027620096704657),(1358,633883637463353124092700229648),(1359,37783101295547713162223652),(1360,562996688168656916),(1361,131407143190700),(1362,633897844481704544924962390160),(1363,623995531359238162279457529989),(1364,8302007728900404797638),(1365,8523409192380991725769),(1366,8301904132912889200788),(1367,137454054727873),(1369,106115557081245),(1370,1153054010657718444),(1371,1153058958661370015),(1372,454910297112084500),(1373,68916151280401209981665300),(1374,132506655170758),(1375,9445746381770133455005),(1376,77380144848956865694474416),(1377,4353900032387120152614),(1378,139101174472878),(1379,1071984270167023791),(1380,73752444805181622010978437),(1381,1153027619291398301),(1382,1153054008711315613),(1383,77380144799408473029337248),(1384,8486358055704008655001),(1385,7969898751339095335045),(1386,9445858993754741416114),(1387,98966314860596),(1388,1139543209829458101),(1390,1130537659506532500),(1391,725149915261157468),(1392,127006345150639),(1393,562996688168853533),(1394,1013416031782568096),(1395,123708011421849),(1396,12953469094),(1397,6308946005),(1398,126457259827241),(1399,103366240837765),(1400,103366240018453),(1401,4612140928723895689241),(1402,2064501),(1403,562997787881611284),(1404,9445872513900143747260),(1405,56630687973449),(1406,9445804949457486725286),(1407,124807187701924),(1408,124806717800596),(1409,1153058956312453295),(1410,563012082607079492),(1411,9261364533069014925476),(1412,132506655146153),(1413,131956697014313),(1414,72846082639502610793832584),(1415,140750441808032),(1416,139104194404542),(1417,1135011022027219100),(1418,1031423832416747653),(1419,16040476847),(1420,140754468356271),(1421,1867893),(1422,140753461821619),(1423,508960090515644448),(1424,1071984270167023814),(1425,12080840745),(1426,138554572283969),(1427,9298185943824139460677),(1428,125355601207437),(1429,8486403092793753395252),(1430,9445818463007362384041),(1431,122407650373614628820762655),(1432,1098977826223325317),(1433,1139510222869659781),(1434,1080989266974941236),(1435,1026930676807311390),(1436,131956697792617),(1437,131956697014356),(1438,131956831232101),(1439,810733703222796349),(1440,5839167558),(1441,15302295669),(1442,1026930678283706420),(1443,1135032463845720169),(1444,132506654679176),(1445,132506655170729),(1446,1098981675319574661),(1447,14315051745353585434628),(1448,564567155771003225575670390932),(1449,38690238400132502117908516),(1450,3726656680789190877209),(1451,139102650900639),(1452,6087948019062310453316),(1453,56826191711672146827321412),(1454,1080994217999442085),(1455,140754468716734),(1456,106115355779217),(1457,555362092755078890962811462463438459519024),(1458,6678428501746964791380),(1459,1080994217999442092),(1460,125359158239381),(1461,815235655193903188),(1462,140754266480735),(1463,522470889196527684),(1464,132506654875825),(1465,9445872510600199241915),(1466,77380587633871627382005948),(1467,972895731106570441),(1468,981897982156210240),(1469,3837377677628564643848),(1470,62871559003799854209179781),(1471,139103120662718),(1472,5192923331761572830885178405175316),(1473,69219120609620348250325016),(1474,134153036538004),(1475,38690238400132502117711932),(1476,38689795678274732685918287),(1477,76170222544800060187263008),(1478,4722929486155085381664),(1479,106115489988768),(1480,711647912471830561),(1481,562997787881611289),(1482,140754468847788),(1483,576529479565664348),(1484,1564844),(1485,63777849122883),(1486,1139544861982597308),(1487,139104396099806),(1488,140754468716703),(1489,522476387627212836),(1490,139104395968702),(1491,1139542110049312935),(1492,1139510222869700741),(1493,138552894587004),(1494,139104395731125),(1495,1004420927289032734),(1496,4353900032388327940143),(1497,633901773564598946092073427101),(1498,2353021987840693798823959604543492),(1499,316948317206122673910615498784),(1500,869298644079050780),(1501,139101174407316),(1502,140750441906352),(1503,138547122937940),(1504,9445818460808339390640),(1505,4280131071041889673284),(1506,139101174407332),(1507,141295566585920),(1508,1153054011261960382),(1509,1085494519158989001),(1510,72846340826363998915141768),(1511,4503165387915837660738304701071398),(1512,108312969494662),(1513,3837359656632179695633),(1514,1026940575633997924),(1515,1376321),(1516,134702322122836),(1517,1085495069048881318),(1518,140752992084143),(1519,138551351058529),(1520,1153060609002840271),(1521,1008928926910218396),(1522,8560104494653659848837),(1524,7895967663704539095192),(1525,8043748802220925706372),(1526,4722929486155689402400),(1527,119688268305299409180672066),(1528,1085494518957547686),(1529,1085495069049110703),(1530,139104395632813),(1531,132506050896053),(1532,981902380337037398),(1533,130857119236286),(1534,1085494518689226953),(1535,139104395968693),(1536,522468140417458244),(1537,132506050896044),(1538,7969808679346279424133),(1539,70126110225834137407889544),(1540,1035932380047982760),(1541,981897982156251301),(1542,1126021966526472382),(1543,4722929486155688968221),(1544,132504104681649),(1545,16980361409),(1546,648571678293106761),(1547,126459138875433),(1548,1130537659036631188),(1549,15089670863666976956420),(1550,77380144830940816776732848),(1551,37783101295547713162223684),(1552,8275540065096004141077500741042208),(1553,70125667467949770584162437),(1554,4722929496601989447771),(1555,126457260343401),(1556,8560262142083443769477),(1557,70126110225837986101665990),(1558,9445858997602965242062),(1559,9445872508401847353550),(1560,7969916788280344584325),(1561,8818075149170713075750),(1562,633901773896676373163666931885),(1563,1031423832416821381),(1564,562996688168656921),(1565,4612154448320548970573),(1566,4612154448320548937801),(1567,7933050321730756821124),(1568,5192923328738667914020240177209492),(1569,7084310912915574169664),(1570,896273505820680260),(1571,15503605935),(1572,7674638256168252850309),(1573,4722803376019267125279),(1574,104465551450281),(1575,85770296369245),(1576,120411020517574),(1577,9335047906772287815708),(1578,1085494518957547718),(1579,454914145603756037),(1580,139104194666718),(1581,1076486768202145926),(1582,119859250970779),(1583,14631485651),(1584,454914145604223049),(1585,38689795687281930933903377),(1586,7969898762884168753285),(1587,65289410665551508943347752),(1588,4722875442960026304529),(1589,56631157776469),(1590,7010564445374929100873),(1591,8855513613009849483408),(1592,8227824370958781906973),(1593,77380587606821988917018797),(1594,8892344075504718184593),(1595,1080995317645303982),(1596,454914145604149268),(1597,4280153591239049781284),(1598,9335047902374241239068),(1599,1153060606586691772),(1601,140752387981484),(1602,4722929486155488092192),(1603,7121298999747663880337),(1604,77380144799411770624311449),(1605,77380144799411771564171424),(1606,56630687899667),(1607,7969754636151019479173),(1608,436895897662758937),(1609,4722803382616873754653),(1610,77380144799411771899830473),(1611,139104396026076),(1613,1031427680908943508),(1614,1153058959735447774),(1615,35667370430758769427931209),(1616,1153052361591742654),(1617,1153054010859184318),(1618,1139540462862344349),(1619,77380587593311188625367193),(1620,9445818439363701498009),(1621,1040455772629680294),(1622,35667370430758769629257801),(1623,4722803383716721205279),(1624,999917878962176135),(1625,8560081976655523029127),(1626,7121289985950399848601),(1627,8560329707622726180999),(1628,1130525566757953671),(1629,76472860125378542650794137),(1630,8449478080004202143892),(1631,77380144848956864553558185),(1632,9445746396616225120464),(1633,77380144857966262831538351),(1634,1139544861311647922),(1635,9003056070092773687460),(1636,1013430877135978650),(1637,140751515803838),(1638,8781695141207319584934),(1639,1135039063399170237),(1640,999919528296767623),(1641,9445872508950931742893),(1642,9445818460806728720560),(1643,77380144848956864486310063),(1644,1049465172316979241),(1645,9445818463007429755087),(1646,69521425955105635693084872),(1647,8560329674634894049415),(1648,4612208489316181753924),(1649,139103322169537),(1650,72846340934460285912645768),(1651,1044962118485704840),(1652,1648379043718479911),(1653,125906229428372),(1654,9335065933273747882192),(1656,125906229469332),(1657,8302030215556687446044),(1658,8523301078498788278405),(1659,71637415128356456089854150),(1660,119860593524820),(1661,138548733771806),(1662,138546786844696),(1663,1044928033289609351),(1664,4169401057655868620831),(1665,591805464962424588981524570308),(1666,887308094182588581),(1667,9297825614070897082392),(1668,127008962560169),(1669,8265145769249180598430),(1670,38690238436157449772236860),(1671,981897982155882520),(1672,1139534414944387231),(1673,131956831232073),(1674,141304223629408),(1675,77380587633871626241040558),(1676,436900847075991584),(1677,792726454291046533),(1678,4722803383715445858321),(1679,8560068465856640852101),(1680,131957436235919),(1681,1153059506269577376),(1682,122603466055762),(1683,1031423832416788613),(1684,1126030761477726290),(1685,6973648475517619568776),(1686,106114818891945),(1687,42540427933790804778689814218281549996),(1688,9335097462319832539309),(1689,1126026915335356591),(1690,38690238422648849107910673),(1691,50583374045204),(1692,8560104498502420471974),(1693,130305551278212),(1694,563003286044246048),(1695,38690238350575859155574801),(1696,1031430430090764457),(1697,1004371442890670112),(1698,1004391235979059292),(1699,1153054008711389344),(1700,127008962322503),(1701,574474002033391393989526339718),(1702,8818120190115124674640),(1703,574474002033391393987513073798),(1704,4722803382616873754649),(1705,8560329705973458739335),(1706,8560081978854747472005),(1707,12752216230),(1708,1008890438164185184),(1709,138554572284001),(1710,8523413684433733386406),(1711,76472749435847519724879896),(1712,77380144799411770892746909),(1714,127006546477225),(1715,7896107245602079424593),(1716,130857387729065),(1717,8412679160296561352741),(1718,38689795687281932074819632),(1719,1008926177124515936),(1720,77380587593335931865243849),(1721,262470492037476332790507159556),(1722,9335047910074916995096),(1724,153825244147689483557369369362417890902020),(1725,4722803383716251164701),(1726,485326600881513494463178973208),(1727,1044931881915957381),(1728,12080971928),(1730,71939646596761015184359593),(1731,8707908163811694452869),(1732,8560329705974398263431),(1733,119687567288493311217205314),(1734,137454927200428),(1735,138551351058545),(1736,17614096571487847391846150224063021060),(1737,20771337597365468860754538394114605085),(1738,7969880736940317278341),(1739,7969912284130894413977),(1740,1139532208941039644),(1741,19608263096101000546656988051037241362),(1742,8560104494653659881605),(1743,4612208489316181753876),(1744,19608263096101000546616453455166218261),(1745,995359295028215876),(1746,37783212016546201601605668),(1747,132506655170726),(1748,160630891384671444496140338824457916506133),(1749,2150187984958800258232302042628102),(1750,972865490711109768),(1751,9297717512284261285912),(1752,8301759998481479745564),(1753,108308070047764),(1754,141304223498304),(1755,9482765995449216663582),(1756,20771479616327491572077834781940203566),(1758,112163609419925),(1759,8781690634855623934039),(1760,604186074354943536044875022504),(1761,1153058959735447742),(1763,140754267390145),(1764,531476988671180879),(1765,160630891384678872741281714289239547617286),(1767,12752167078),(1768,16443228326),(1770,8265132205116064530484),(1771,4722929496601989439573),(1773,9482765963555997745204),(1774,531472590289051655),(1775,160630891486090920759429394964380205465607),(1776,1134991228535865468),(1777,138548733837436),(1778,1139532763595538484),(1779,9261364533069216522436),(1780,9003096605238333579460),(1781,105563384447006),(1783,77379554359467530802897044),(1784,626456903884949910397247062068),(1789,1157531219186810932)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2080702,get4 s2080702 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2080702 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c6c597824f0485 0x34dc06c8a5b16a6 0x23243cb8d8f0c66 0xe4420c88bf11aa) (w 0x5442a080330dbe 0x15342a78549059a 0xb4c38d4007800e 0xe4654f86330487)) (q (w 0x202451c875f1052 0x20443a2878701be 0x106636f882b1016 0x22ec0d0875f13c9) (w 0x1e5e06d8a3f10a6 0x25363c382f31179 0xe9c6c5878b0fa9 0x229c45e874f0096))) (q (q (w 0x253406d80d90f2e 0x1b7c25783570832 0x1c0a885410066 0x204c06d894c8833) (w 0x10660038419114a 0x371c1c287091335 0x1e5e40f82530ec2 0x28fc42981fd1161)) (q (w 0xd5c3cb84c501b6 0x1e5e0a886df095e 0x3584337852b1a1d 0x8e640f88290472) (w 0x106400385410f2d 0x229450088128833 0x7d432c494d8dbe 0x19846b28ae91046)))) (q (q (q (w 0xd5c6e3873d0d9e 0x25340a8881f0ec2 0x2aca4b9c4af0de6 0x1d841c283810526) (w 0x25f60dc897b86ae 0x279606d8a3f1162 0x10642a48973098a 0x12bc0a88007129a)) (q (w 0x2a22003c5410dbe 0x1ee406e86b30362 0x1f544c283210cd2 0xea41d38d8b0f16) (w 0xd5c67e87450096 0x1ed42a086df095e 0x1c01982cd0232 0x942190c5430a8e))) (q (q (w 0x106644b8aad0ec2 0x9423dcca891261 0x1ee4544886b06ba 0x94608c8253023a) (w 0x9ca0fbc74303ed 0x24cc4a4835d0ec2 0x106412881f710da 0xc8453f811904a6)) (q (w 0x150401986df095e 0xe444504251800e 0x37c4188a390ebe 0x228c42888890e8a) (w 0x2612139c0330dbe 0x28e442543218ebe 0xe4645d886b01be 0x20b43dcc1b1161d))))) (q (q (q (q (w 0x26c4429894981be 0x15041908391055a 0x2a7c12187d48643 0x362c3c58cfb0c66) (w 0x1d3c26183a9074e 0x1b7c25782730642 0x4643da85410066 0x9ce69b8251000e)) (q (w 0x1d8406f8a391061 0xc8642888971112 0x21840e68c6110b5 0x4741c882ad1362) (w 0x1f56067811904a6 0xeac2a884551711 0x24224b9c7430c66 0x25cc4c2c933039a))) (q (q (w 0x1b7c63084c3074e 0xc843ea81190f6a 0x9442a08033095e 0x1c08c827304a6) (w 0x32a445d4251819e 0x944262425390a6 0x1a128c6df095e 0x230a139c8550202)) (q (w 0xc8625781cd18c2 0x9ca3eac4af18c1 0x29fc20c425184a2 0x1b7c2578897037e) (w 0x7dc08e81d70066 0x1dfa139c6df019e 0x24cc20cc761037e 0x257a139c0cf04e6)))) (q (q (q (w 0x1dfe1c28387065e 0x294c4b9c95f0701 0x1dfe3bf8293053e 0x20c2139c2731a6d) (w 0x225c4448ae315ce 0x27c601984af1146 0x12bc4e58ae30e31 0xab45654a018a92)) (q (w 0x2d4a50bc11d1262 0x285c3a186330486 0x131436f80df1082 0x90e36f84af1162) (w 0x130a51ccc61120d 0x72636f84af0392 0x72406f8c611075 0x1d842d484af157e))) (q (q (w 0xab41c2835b055a 0x90c3b084af1472 0x1c6c16989f88393 0x1d0c3198b53143a) (w 0x1b7c06781cd0392 0x131412181190b52 0x150436f84af1402 0x318448441c98a92)) (q (w 0x131449980cf039a 0x12bc0e48933037e 0x150413989f10dbe 0x72600382510a92) (w 0x90e03d861519c9 0x130c461898d0736 0x1352139c8c918c2 0x1ec58689f18776)))))) (q (q (q (q (q (w 0x9cc4694a0189d2 0x222c36f84af03ee 0x12bc53f803311aa 0x274c19042738dbe) (w 0x222c06780df106a 0x229426288c90066 0x9442a481c904e6 0x1e36f84af000e)) (q (w 0x326c06b83311095 0x726067893b1052 0xe2c2bb85191af1 0x9bc0a582fa84a3) (w 0x10a438d86830496 0x5c1c587b31152 0x46c1de83f28297 0x1c6a08dc38b01a2))) (q (q (w 0x1bbc18582e31afa 0x9ce4108c9b03c2 0x9442b7814b0236 0x150c2a38151059a) (w 0x12c00b839b019e 0xbee36f8745095e 0x78430886ef14d5 0x1dfc0d088428643)) (q (w 0xc84410886301ae 0xe6c17d81c90ebe 0x15240a884af0096 0x35c5dc42fb819e) (w 0x28e649e882b1936 0x13140a880cf05f6 0xbee00386df095e 0x1f3442081ad1059)))) (q (q (q (w 0x24a465e88408f9b 0x29763b0877e949f 0xd406b87cd149e 0x35c5274035819e) (w 0x7e23e6c0cf103e 0x1a0c125826f0dfa 0x10cc21485cf0e36 0x13541de87b31152)) (q (w 0x5c13980d701a2 0x1d0c2618b9b0736 0x54437986df095e 0x300a0fcc0cf059a) (w 0x2084137cc9b065e 0x35c137884284e7 0x7e40e4841504e6 0xd42a7854d0ec2))) (q (q (w 0x5443e680cf0a82 0x54400380cf1472 0x7fc529403585f6 0x12bc01a84c48393) (w 0x19c455940358dbe 0x1d7c156873d0fa6 0x28dc1d641f986ba 0x2e3c149829f1336)) (q (w 0x36e2139c1a106ba 0x1c6c13586fd0876 0xbee1858ab30e2a 0x37c404827302a1) (w 0x20240fc882905f6 0x202c3a2804b01be 0x12bc3da882b1022 0x52a139c1510dbe))))) (q (q (q (q (w 0x22ec128856f0236 0x214c3a2804b03f2 0x28fc06c80db117a 0x15242a3854304e6) (w 0x5442a086df095e 0x1a84324895e8237 0x8e415686110e7a 0x207c0dc87611052)) (q (w 0x8e6143838683f3 0x153c2a6823f05f6 0x7e43a184c30f2e 0x1d8406f88090372) (w 0x20ac410881f1022 0x150436f84cd0f6a 0x12bc379811b02a2 0x18fa0fcc007006a))) (q (q (w 0x9ce008823f801e 0xe041c3829f12bd 0x46c4f281f885f7 0xd601a8151000e) (w 0x18440ee86490b79 0x12bc01a84c48237 0x1341f940358dbe 0x1e2400183bd0336)) (q (w 0x1ed42148b630f66 0x13606a80df002e 0x1f8a0fcc0330035 0x88443580ff00de) (w 0x1cfc08e82810a92 0x294c367895f0e76 0x326c4cd82e3065e 0x282c6a081e10dde)))) (q (q (q (w 0xc821d6c5411276 0x21b4431804b0736 0x24a21dec4af0a92 0x9be54481bf04de) (w 0x1f3c2758c8f1085 0x3e407f83e91b26 0x133449e88630296 0x5cc26181190f6a)) (q (w 0x12bc37986df09aa 0x1b3c3188802882b 0x2c0417185c306ea 0x10540f086ef1936) (w 0x9440b9856f0efe 0x1d3c261839b002e 0x15ac2a485470a86 0xb342a086df095e))) (q (q (w 0xe6c46d4375819e 0x1d0c580830b0986 0x24cc0f086ef1936 0x1b7c25783751252) (w 0xdd62a080cf0832 0xab413789b10779 0x15041ba83ad0ebe 0x28c694426f819e)) (q (w 0x28dc09c817101fe 0xa4c155829f1336 0x28e1ae81b106fa 0x1c6c21d8d9b0f65) (w 0x12c43580a30616 0x15242a385431ab6 0x150437986df095e 0x12e4a781190f6a))))))) (q (q (q (q (q (q (w 0x7344838da90985 0x12c08e89310722 0x38406a884b0362 0x1b7c25788bb01be) (w 0x4643da85410de6 0x2524129404b819e 0x1c62129c9b10a92 0x2c3c1bac9cb01be)) (q (w 0x12c3af82ad04a6 0x1c01a81f904de 0x3e4037888e8097 0xfa4275813103de) (w 0x33c45e88530296 0xa1c026414b82e6 0xd74051837d109a 0x5cc3a78119095e))) (q (q (w 0xa1c5c7425381be 0x464129886d009a 0x130c00b825102e6 0x94e36f84af0e9e) (w 0x1e7c3c4828d0335 0x92c37e843b0836 0x1ed402687150e36 0x1d3c261801704a2)) (q (w 0x33ec06f86df095e 0x52c08c82530616 0x130c00b82510ade 0x15242a385430e9e) (w 0x1b7c25784cd0ad6 0xd40fc826f0a82 0x371a026c04b000e 0xbec18587150df2)))) (q (q (q (w 0x22f445887430ec2 0x21020a5c5410dbe 0xbec3b088610146 0x13ec21d896e8147) (w 0x1d0c26187150e36 0xc2c08c87b50de6 0x12bc36f85410146 0x21b40fe884c8147)) (q (w 0x28e2a080a31266 0x368445482d10e35 0x1b7c25787430986 0x15342a780e10de6) (w 0x24246d084c28337 0x15340cd8933039a 0x1bcc36f84af0146 0x52c06f81190f6a))) (q (q (w 0x9bc025804d06ea 0xd40fc80cf000e 0x77432485be806b 0xc2c46d404b8c22) (w 0xd469b404d9602 0x1bbc02682dc806b 0x28e0678cf0809b 0x12bc4a680331116)) (q (w 0x52e00380351196 0x13120cdcac11185 0x52e36f84af0296 0x37aa026c1e10099) (w 0x2bec46641fd8a92 0x230c6d4885512fe 0x12bc1908a01114a 0x33c45f85410de6))))) (q (q (q (q (w 0xe6c02588c90eba 0x222c36f84af0986 0x7f446988cb0066 0x92e01a80070296) (w 0x8aa128cb991569 0x37aa129c3b700de 0x22fc0e688c31b52 0x37c41a89d31192)) (q (w 0x130c1cd804d114a 0x92c6c786f3095e 0x222c46a88cb019e 0xd40fe86df0066) (w 0x12bc262814b000e 0x150460980078dbe 0xd3c4cd837c806b 0x26cc161899a809b))) (q (q (w 0x1bb419982dd05c2 0xbec193899a8297 0x269a125c1a71362 0x266c1c2426f95b2) (w 0xcdc193828d92be 0xe463ad837585f6 0x9be199875b04dd 0x278c33e85d30441)) (q (w 0x1cdc11d829f03b2 0x14e4213826f0cb6 0xbec22581bf025e 0x25dc0a58b9d01da) (w 0x1d6c38086ed0666 0x52e0df8390825f 0x265a1d6c43b0d05 0x10661c88415834e)))) (q (q (q (w 0x21cc4cd895f06fd 0x1d6c199812f1a82 0x35043828d2e825f 0xa4c2d1899b1372) (w 0x1bb41998941133a 0x35c4e388348853 0x12bc4a68813019e 0x15be00380351a6e)) (q (w 0x7f62b7803503f9 0x33c376807d1709 0x31643458c408b47 0x1c0439484d70dd6) (w 0xd0429245d38b32 0x20d463e89d30ba6 0x33c2d188a501be 0x149646487010a82))) (q (q (w 0x13122d1c1290b2d 0x15bc36f84af0a4a 0xd40fe80071b6a 0xbac0b48be8800f) (w 0xd612382c70612 0x36c00184991045 0x1a3c68189f903fb 0x1dac1cd824d0e7e)) (q (w 0x126626684ed06da 0x149640580db10a5 0x204445a80d10845 0x1042068c6f3095e) (w 0x206403c84a10c2a 0x20840cc8c610fd2 0x130c1cd88b90aee 0x1eca2b7c6df0ea6)))))) (q (q (q (q (q (w 0x198431fc9010cb2 0x135439f841107d6 0x7d410282170432 0x2e145cc82eb0d86) (w 0x15bc23884330582 0x150416e832103b2 0x2e6c06785430a8e 0x1bcc26180170736)) (q (w 0x1dac69b86df095e 0x1334276815106da 0x313451b42178ad6 0x1ecc2d484990d9e) (w 0x1bcc25784d507d6 0x10cc20d8471002e 0x2c240fe80d08433 0x86402584990d96))) (q (q (w 0xe6c23884330836 0x7f61b6876b002e 0x208c38d843b051d 0x20442d48b4b062a) (w 0x7f445c856f1056 0x15242a0852506d2 0x5c5cd85430a8e 0x34dc36f84af0986)) (q (w 0x5441b6876b0ea6 0x7f62b584cd09da 0x19843478d030c7d 0x266426a873f07d6) (w 0xbac0fa81ff040a 0x10cc238839b099a 0xbdc40542198582 0x85c2b7821906d2)))) (q (q (q (w 0x15242a081fd0642 0x2e6c06785430a8e 0x1bcc26180170736 0x1dac69b86df095e) (w 0x1334276815106da 0x27c420541fd8ad6 0x3184475807b0c2a 0x11c40808851077a)) (q (w 0x34dc06785490066 0x12bc37984c30736 0xdb42b5876b0dbe 0x128405e421783fa) (w 0x1a4602808309d6 0xa7407c80ff0f8e 0x86642888310fde 0x23fc03a86151799))) (q (q (w 0xe6c1d3839d0ffe 0x77c041802c851f 0x4145c8885900ea 0x38c05f86b30202) (w 0xeec1478d8b0f02 0x66410c832109aa 0x85c2bb81730322 0x152401984cd059a)) (q (w 0x5c1cd8b9b019e 0x1b7c25786f30986 0x15ac3b587531a6e 0x1c0fe811906da) (w 0x86617684c0842f 0x1c0fe82170a92 0xda44f482d883fb 0xbdc160880b1906))))) (q (q (q (q (w 0x34dc06785490a82 0x278210bc1fd000e 0x1ec30a8c8303b2 0x31840fb88eb10d6) (w 0x4046788cfd10c6 0x7e410b81190582 0x33c2a48541095e 0x85e0fe86df1a6e)) (q (w 0x34441583150e29 0x3463a986df05ee 0x10cc2e788b91055 0xbac10280d10836) (w 0xda439d86cf0df2 0x130c00b8b9b0a4a 0x1d4c69b86df095e 0xcc10b801b0432))) (q (q (w 0x150c2a385490a82 0x20aa068c1fd000e 0x181c66341fd85ee 0x3400787a4842f) (w 0xb741328ac0851f 0x1d7464181d90546 0x7dc40c88290c2a 0x1b7c40f882118c2)) (q (w 0x1a14eccf10582 0x54414e832185ee 0x34dc06780d10a82 0x41421543bd895e) (w 0x1dc410980bf03be 0x24ac6b783cb01ba 0x102c5a48493090e 0x23f4498807b0c2a)))) (q (q (q (w 0x1b7c261839b1736 0x12bc6308119059a 0x3744a144998776 0x10340d9860d1096) (w 0x13a403d81cd1402 0x130c1cd8b9b0de6 0x320a2b7c6df095e 0x2fc08287d112aa)) (q (w 0xb0416680e31076 0x327448040e38232 0x38c0a380dd13b6 0x12642b789070eba) (w 0x116420d87c30f0a 0x3441b685410776 0x7e426180171736 0x7dc2578c61077a))) (q (q (w 0x1b7c0038d37019e 0x37637984af09aa 0x1f3c17589551731 0x10bc49a8105040a) (w 0x1dc405f80d30f52 0x218c2a787c31bbe 0x7e467880dd0202 0x130c00b8b9b019e)) (q (w 0x34dc36f84af0de6 0x3761de81190582 0x210c071c1b30399 0xb84377889911fe) (w 0x1c6c18583190f4e 0x3741d3839d0876 0x33c0688033077a 0x1c3a384c31a6e)))))))) (q (q (q (q (q (q (q (w 0x37616086df095e 0x12bc0a882f70539 0x218a14ecd37019e 0x73408088eb12d2) (w 0x7e435988d10366 0xb84377829d0232 0x13ec38a830b0632 0x150416080dd0a9a)) (q (w 0x1d1c69b80cf01a2 0x204206ec6df000e 0x1c14ec2f705da 0xbdc40843bd81ba) (w 0x22ec59f89f28933 0x27e40e68a010366 0x1bcc36f84af1162 0x6c17685a90e8e))) (q (q (w 0x13546a488b489f7 0x22cc37984af085e 0x7340d98b3e885f 0xe7421d88ab0e36) (w 0x13042a7854d085e 0x37427d81191162 0x33c36f84af0986 0x1c06887471a6e)) (q (w 0xbb41de81f90066 0x29544ab40dd800e 0x43c08581ff0fc2 0x7e6160836905d6) (w 0x2c5c20e82050cf9 0x363404882eb0eba 0xb741318b991906 0x276c3f081df005a)))) (q (q (q (w 0x4140de81b301f6 0x1ebc03d82c1039a 0x228c1b6839b164e 0x1ec58640918066) (w 0x24426143bd89d2 0x12bc2d483211056 0x24cc00385410dbe 0x33c2048c0d101ba)) (q (w 0x12bc048893d14fe 0xcc06e88a30dbe 0x21b46d489088123 0x21340d98101039a) (w 0x33c06d80df1056 0x24445e84c50986 0x37445188f51266 0x1bcc36f84af01a2))) (q (q (w 0x19142df40918066 0x194468740d18c22 0x34dc06783ec81bb 0x13a412143218e02) (w 0xfb62d085b48487 0x10ee50387010155 0xb0437685410641 0x1d5c4d243218122)) (q (w 0x20a406d88ba89f7 0x202406f88108adf 0x21c32d45b5947e 0x173e0ad872d010a) (w 0x210231fc36b1a65 0x1fa2347c9d51b62 0x5cc0cf857708fe 0x91c0468d0e833f))))) (q (q (q (q (w 0x56c0ab81390276 0x18fc33a8a191aea 0x11c41d647198e02 0x206403984091b96) (w 0x2bec40b83bb0796 0x208c087810b09aa 0x15bc330819f0e32 0x2e841b487570e7e)) (q (w 0x16d427685251022 0x1c042a084cd02a2 0x33c2a185490ad6 0x1bcc261839b1a6e) (w 0x1fc20cfc6df095e 0x1b4c2ee43ad98d2 0xbdc10c819e89db 0x135a0cfc5490ea6))) (q (q (w 0x27e426142199432 0x1c662d486df095e 0x1c643c0c6151581 0x22ec5cc864d0546) (w 0xcc44488b11092 0x20ea38ccd150e1a 0x6cc418884b1402 0x24a410d82288f0b)) (q (w 0x13ec30a82a31256 0x23f45cc866900f6 0x36a43c288971262 0x1ed437984af0d1e) (w 0x27f43308b5f0232 0xe6c06f85411a2a 0x135c2968d6e8437 0x19bc50c864d1382)))) (q (q (q (w 0x345449888411732 0x31846af44fb86ce 0x1c344358cf3133e 0x241a3c2cd150232) (w 0x372a3c4c8a1039a 0x27241d383590796 0x19a4644890118a6 0x1e142a68da90f12)) (q (w 0x33c06f821b09f6 0x198438c84c50986 0x34545d089fd16be 0xcc37986df095e) (w 0x67c14e81190f6a 0x150400380910642 0x2cbc15f86fe8437 0x10cc32185ab061a))) (q (q (w 0xa44343868506de 0x6f441987f101a6 0x4643da81730366 0x1d442618d37053a) (w 0x1b7c25786f30436 0x1c34122854d0a9e 0x9241a48c590cc2 0x22c43ac8b5f1732)) (q (w 0x15040488007033e 0xe7421740d38642 0x7344fc88ab0b52 0x9142a7854d01a6) (w 0x1c3401988891162 0xc840cf829d0232 0x130c69b80cf0122 0xbb436f84af000e)))))) (q (q (q (q (q (w 0x7e44264007800e 0x19846db409190da 0x34e4bb862d0f96 0x2e6420f820305d5) (w 0x1cb40ec81e10cb6 0x28845118975148a 0x1bb438082c1067e 0x67c17b8808833f)) (q (w 0x15040a8809101a6 0x147428d85490a1a 0x33f2048c0070ada 0x24408c86b3125e) (w 0x1c2a4851b0a3a 0x34e4c288a28123 0x67e37781e1042d 0x7d410285d11255))) (q (q (w 0xda422c845d05d6 0x7e647088610aa2 0x3143ba8061149d 0x2ba44958203022e) (w 0xb044648289104e 0x148c0fc815d05ee 0x150436f84cd0a4e 0x225c160800709ea)) (q (w 0x186048881f0066 0x207c03082f71ba9 0x18604880070a1a 0x10ea04dc1df0135) (w 0x24cc3768a45067a 0x46404d82130a4e 0x1504019889700c2 0x1861608091000e)))) (q (q (q (w 0x241204dc4e918cd 0x82c44d41f990fe 0x22645a88a550c3e 0xbac3ae8c371142) (w 0x7e45cc8c830132 0x3b40d9809b1122 0xb0401981511062 0x154422c8b408133)) (q (w 0x148c27a88570137 0xe2404d41f9800e 0x42c0ff8a5512ae 0x7e41b4810f05d6) (w 0x149c04c852309ea 0xb042a080070a1a 0x7e441b809a83f3 0x1c293852309ea))) (q (q (w 0x2e6405580348137 0x2e1416e86c303b2 0x2e6462640ab8582 0xb0419d8a5703f3) (w 0x1440ea8c7a8427 0x230c3068123119a 0x234c3a1863302ce 0x89c46582870546)) (q (w 0x9240ec887f0442 0x80c17580391732 0x2ac06780e90fbe 0x204c3f9821312ae) (w 0x1460b982c1099a 0x2ac19d81f914a9 0x1e2c5f740ab8582 0xcc36f88bf00a2))))) (q (q (q (q (w 0x1c28685270132 0x24404d854f0a82 0x14603081b9036e 0x1a143cf86651b55) (w 0xc3c41487e902ce 0xa8c1b782f70e1e 0x9240ec8221050e 0xe417583491732)) (q (w 0xb0408b802f0406 0xe2c26a81678e8e 0x33c0748051098e 0x1b7c25781b70156) (w 0x26429184f50de6 0x1504003850d0a4e 0x18404d815d0a9e 0x1460b984cd0122))) (q (q (w 0x2ae40482f71069 0x32417582030fbd 0x55c16e825f1732 0x7e64ab82c102b6) (w 0x7546d585c90b65 0x18cc1d483a10d0a 0x21fc11088cb050e 0xe45cc824903b2)) (q (w 0x1f7c017820305d6 0x7e406780e9098e 0x255c3a1878f09aa 0x22fc10988d3165e) (w 0xcc37986df095e 0x2ac02885950582 0x26c2a780990462 0x13d429385230122)))) (q (q (q (w 0x1504003850d00c2 0x29544d4402f899a 0x55a0fcc3671732 0x7fc08b8a550192) (w 0xb040fc82eb0406 0x59c0c087e88427 0x13540ec82210542 0x80c17580391732)) (q (w 0x3c417b87b5102e 0x144017821301d2 0x5742a782310156 0x1bcc25784cd0136) (w 0x148c160809109ea 0x143403085270132 0x1f9a017c541000e 0x29544ab87d10782))) (q (q (w 0x3ec0ff820509aa 0x3b416081f905d6 0x3b40d981cd020a 0xb72028c6f3095e) (w 0x2e640ec809b9a56 0x2ae16082eb0256 0x1984095c2e90e7d 0x7d410288450cb2)) (q (w 0x33c44ed88430156 0x59e0df81250de6 0x26e0ec806f0135 0xbac07d8b990026) (w 0x282442242138582 0x20ec10981f5040a 0x33c40e681051086 0xbc02881670f32))))))) (q (q (q (q (q (q (w 0x14342a085270132 0x228a017c061000e 0x2352028c0330b5e 0x1afc2d7823105ee) (w 0x198443e409980a2 0x25140fa82e91a52 0x276c25780ab040a 0x46468381bf0366)) (q (w 0x2642d78051024a 0x14340488061005e 0x1f82055c541000e 0xbac07d8b990136) (w 0x28244a2409b8582 0x34c04d81f5040a 0x4640198d07020a 0x39c0778de08137))) (q (q (w 0x2642d780ab0136 0x244030802f00a2 0xbe003850d0a82 0xbec19283350519) (w 0x1d6450c85d280a3 0xbdc080881080c3 0x152428d8853045a 0x24601780070a82)) (q (w 0x6e404cc2f71149 0x26c4bd80988137 0x22c401988891022 0x1c29388330122) (w 0xc5c0ea409b805e 0x22cc3198b870b6e 0x541dd8b2b1a12 0x2ae444816509aa)))) (q (q (q (w 0xfd459580471691 0x1d742cc847107de 0x73445580ab1176 0x342459540ab9112) (w 0x2ac4fc84d50776 0x14342a084af039a 0x1d1c0d980331112 0x20cc04d8ae7114a)) (q (w 0x1bcc36f88b10a4e 0x1c5f7878b0122 0x592055c02f114e 0x153c42940d381d6) (w 0x26c06981010156 0xbc00385271066 0x52404a81628137 0x1d4463140958a2e))) (q (q (w 0x28042c988bb08e2 0x25426389f909d2 0x143437986df095e 0x5cc0198889114e) (w 0x6f43f881b31066 0x1bac2a787590a82 0x168c0304095917a 0x1d64380873b06ce)) (q (w 0xfbc1e1851680c3 0x20cc36f84af098e 0x11c445589f900c2 0x2542cb859909d2) (w 0xd9c68b86eb0932 0x153c39d86610692 0x914380875918b2 0x22c404d88bd045a))))) (q (q (q (q (w 0x150401788a70122 0x207a017c0070a1a 0x146c017809185e6 0xbb44e94095800e) (w 0x81430684ec8137 0xf2c47e892b1aca 0x2ae26a83bb0786 0x2043cf8bb10151)) (q (w 0x74c0af8161026e 0x1ecc15e8c7b0186 0x543b8805b1152 0x3ec26a88751b56) (w 0x1df43bd8119020a 0x16e1f488e10836 0x16c2758c8f1ab1 0x16e4208897099a))) (q (q (w 0x20607280eb10e9 0x7fc5be84051afd 0x3ec55984eb10ea 0xaac03a837d0262) (w 0x414040805b0ffa 0xd5c0558003098e 0x13345f785510836 0x26c50b88e1095e)) (q (w 0x13d40178523012a 0x149c4208033112e 0x1bcc36f80070a36 0x16e37984af1b92) (w 0x16c040c2ed1191 0x16e01780070a36 0x25614b82a3048d 0x204a04dc615044a)))) (q (q (q (w 0x202c5d0875b05da 0x15242a082f31056 0x16c0178091005e 0x10540ce88548153) (w 0x33ec54b8dea8157 0x106441a40ab8156 0xbb40558831109a 0x1524003851d0066)) (q (w 0x2a6017805b0152 0xbc2a08c130101 0x16e02d80a91266 0x2a6404897d1025) (w 0x2a2055c2f3005d 0x16c01780ab05da 0x304c40940a982a2 0x149c17982ed1056))) (q (q (w 0xbc00385410152 0x20c4573888a8153 0x1acc4bd8dea8157 0x30e2b5868f0156) (w 0x34e0df81b31069 0xc0e68ddd1185 0x1ed437984af019e 0x342451640038232)) (q (w 0x3ac3c181cd119a 0x3962b584af00de 0x235a09bcd091199 0x270c26a83bb01ca) (w 0x1bcc257897b0006 0xe06980330156 0xe14589829f146d 0x1d841ab82fb1b8e)))))) (q (q (q (q (q (w 0x106c001883501cb 0x1c27a870d0a46 0x4643da802f059a 0x2ac2a080c30a9e) (w 0x16c05480d30066 0x304c03088348007 0x150406980031b5e 0x16c2b580070a1a)) (q (w 0xbc17680a90232 0x142c07d81408007 0x164c242849116f2 0x6fc2b5898d1186) (w 0x2aea055c6c70352 0x345c37580ab07d2 0x1d6439d836706c2 0x150425788d50e02))) (q (q (w 0xbc06f81470a1a 0x6fc00380030a4e 0xbc17680a900b6 0x228c609888a8157) (w 0x34e07288d48187 0x13a468b86eb1575 0x304c5af859706ce 0x30c06987010eb2)) (q (w 0x14342a08033095e 0x51c054805b059a 0xc293802f01be 0xbc17680ab000e) (w 0x1bbc0f08a448007 0xd941af8246800f 0x16e3a28bec805f 0x2baa054c9151025)))) (q (q (q (w 0xa7c01a40038006 0xd61ab837f0526 0xd5c156803b06fd 0x30e23387368157) (w 0x15a2069c3e708ca 0x3965af8a7108d6 0xd620a3c52d16f1 0x9ec50341498cc2)) (q (w 0x124c6b887270d52 0x1a920a8c6ed0c96 0xcac50380950ce2 0x192c39287270882) (w 0x205a0afc6ed0e02 0x58640480e901e2 0x2d220b1c47107e9 0x1854353416780f6))) (q (q (w 0xeec267419d893a 0x8143068bda8353 0xd5c14f838483a7 0x6fc54b42138ec2) (w 0x19a415186a08437 0x18344c442318c16 0x81417542458fce 0x13609c804c8513)) (q (w 0xaac047415782ae 0x55c0a9837d089a 0x10a2026c04d069e 0x2b744d741578ece) (w 0x91a146c6ed0666 0x266c11542bd8612 0xafe0f08d410c26 0x21d2186c3a31b21))))) (q (q (q (q (w 0x1f4218bc10b021e 0x882122c399048a 0x331a190ca0704ee 0xef4469432583c2) (w 0x90c46943499186 0x21f4411434f9186 0x329a1afc1f5040a 0x2424483883b0eca)) (q (w 0xea443443659186 0x1f1449b80bf0b62 0x211c1858957000e 0x189c31085270e26) (w 0x22dc4748625046e 0x24dc684893e817f 0x13545d183bb0796 0x8142e6893e846f))) (q (q (w 0xdbe312862303ea 0x342449b83a10b61 0x1bcc36f8c9f127e 0x227431286230c42) (w 0xf3a1c4c0330006 0x1e543de81fb0b9a 0x41405f894a83f7 0xbdc28688250b5e)) (q (w 0x7ec21680c11a6e 0x15241dd892d0712 0x233c1b4886709aa 0x1b041b78ae905d6) (w 0x189c37986df095e 0x18943118233082e 0x22dc1608033113a 0x252a05fc5410006)))) (q (q (q (w 0x233c3a387511272 0x8da060c74103ae 0x4216878d03aa 0x150406080bf000a) (w 0x8bc37986df095e 0xc45b8033113a 0x189c35a86c08003 0x457540058c4a)) (q (w 0x2fe07680e28003 0x1c4c18a8ae9119d 0x182060c6270c42 0x24b46cc80618366) (w 0x40443340e3908e 0x37c41280e30a92 0xdbc060894b01b6 0x1b0415d8033113a))) (q (q (w 0x1bcc00086250c4e 0x150400184af0dbe 0x12bc4f8838881c7 0x11c467641d78de6) (w 0x90c27489470d06 0x7ee2a086230c42 0x8be2a4892310cd 0x24b40fd82f31049)) (q (w 0x131c286839b045e 0x3044a580e31a6e 0xaec019889d06de 0x431286270d82) (w 0x240c25786df0de6 0x306575800303ae 0x24b44a5853300c1 0x142030c7530e8e))))))))) (q (q (q (q (q (q (q (q (w 0x18446780e38362 0x37c41288470e82 0x90c481406181b6 0x131c64f88250736) (w 0x1c0464e893f05ee 0x1d1c4a3892d1296 0x189431187510ea6 0x3043a08033113a)) (q (w 0xc25786df0de6 0x233c1b78ae883af 0x233c6e386cf03f7 0x22742a0806103ae) (w 0x406087410066 0x12000c0030de6 0xc25786df0de6 0x352c2ee40018002))) (q (q (w 0x16fc406802c8007 0xce12c8b98800b 0x1022030c2eb0442 0x294a060c4910762) (w 0xb5c19041d79a5a 0x8ce2a08960845f 0x5c20ebc2c103ad 0xf9c20542379a42)) (q (w 0xc560ee8a628577 0xcc44ab89a90099 0xc8633685da809b 0xd8e1238a3706c5) (w 0xdbe30a82970455 0x14fa1c4c549195d 0x18442de43a98ec6 0x298c12343c38c8a)))) (q (q (q (w 0x10563068cde879f 0x301a0abc1bf02ad 0xf3a20bc60d07b2 0x9d450389d715fe) (w 0x1ec30982270456 0x6d41be43cf83c2 0x106e5288a828833 0xb72214cd3b0b79)) (q (w 0x20a2216c0ed14aa 0xa469d442f8c66 0x1052219c5c10b7a 0x9ac123441580ce) (w 0x11363728d9e8877 0x4222cc6371b71 0x229222ec52b0a62 0x223a276c8330672))) (q (q (w 0x14227acad31b5a 0x19d462c40518372 0x191c1d785be89f7 0x15462258be28a2f) (w 0x15b664d8aff0865 0x8fe295845d047d 0x1656294852f04e5 0x1034208845f07cd)) (q (w 0x78c1d985be8b47 0x10c1ca45ab8c26 0x16c63038ce68b5f 0x31a2234c4690811) (w 0x277412145c9832a 0x19f2121c49d077a 0x1cea2e8cd650aba 0x174e14f8371146e))))) (q (q (q (q (w 0x1742312c4930d51 0x28dc39c85d3058e 0x3ec08287d08ba3 0x6c455983868ba7) (w 0x29a40ff8c768c4f 0x1b243618ae91b8e 0xf2c1e38d728c5b 0x190e15082208797)) (q (w 0xbac1638aa30b89 0x1ad63098cb68d1f 0xcb450c809519ad 0xebc6f38724865b) (w 0xd235fc6eb0ca2 0x51a01ac3750e02 0x21cc4af41478a6a 0x297a37fc73b0d83))) (q (q (w 0x11ac5af46938d26 0x2d82387c7010e72 0x6ac54d8385064e 0xe2c186471386aa) (w 0xbac13e837a861b 0x1c6637a8c9e84fb 0x257a3b1c2810cf9 0x21dc4c887718c9a)) (q (w 0xedc19b8c7e8eeb 0x16ec2de802b1a0a 0x169437586450c06 0x6c407682e68ef7) (w 0x1df613a85de85cf 0x17023c1c4730ae1 0x194e37585bb0ca6 0x19a443b87710d41)))) (q (q (q (w 0x1ec4f1477196e2 0xecc0f585c08f0b 0x1e2e63f83b68f13 0x3744c8478d83d6) (w 0x19dc5c18ac509fa 0x257c5af8b110e1e 0x17d441086eb10e6 0x1c3441187711052)) (q (w 0x1aa206ec0010bc6 0x30441d78c0b090e 0x1e562de85bb0e06 0x1e5e44b85fb1251) (w 0x7923ccc2f10035 0x78c47241e59616 0x1e9e4cd82288f4b 0x2be444186cb0f29))) (q (q (w 0x1dc23cac6450dd6 0xe4c32947a98bc6 0x13f40078011001a 0x112c3608b5f0e1e) (w 0x1bac2d289711322 0x194e2f187a903ca 0x2b143d7c6771621 0x194c3d481e50d82)) (q (w 0x12bc514884a8ca7 0x17d451488428f7b 0x24a23dec4af0f7a 0x1ef43e5c9310bea) (w 0x1ef60718391037e 0x25c45af84fd01c9 0x24c2072c6eb0d82 0x6fc07247cd8296)))))) (q (q (q (q (q (w 0x1ef4072c24b0722 0x92e2f18771099a 0x16943dec6770bb5 0x29246bf822303e6) (w 0xcdc1938ac51336 0xb342f186530496 0x2b1460889aa83e7 0x250c3228af9064e)) (q (w 0x1c042f18c170bfe 0x6fc514892a8497 0x226c0718391108a 0x12bc06e81f30496) (w 0x17ec41040dd8002 0x22cc2fd888883e7 0x22ec2ff88888fa7 0x6fc0d38d0a8fdf))) (q (q (w 0x25dc4608b5f0e1e 0x194c3d481e50d82 0x92e125889a8fff 0x39459a47ff8ffe) (w 0x4bc2a889909007 0x1bb40ab82e712ee 0x178c26687711006 0x9bc59e8934825f)) (q (w 0x55e48088b5079e 0x2924455807b0451 0xcdc19383331336 0x2a43ff8157025e) (w 0x178c38684cd01ba 0xccc3c640dd8002 0x19143bd85bd0b76 0x228444c86eb0b4a)))) (q (q (q (w 0x16ea097c5e3184e 0xf0c32281e30f16 0x20a20abc6eb0b4a 0x13343d48b3901ca) (w 0x110423184a681cb 0x1aa435081bf0376 0xab432289a1070e 0x3946898823126a)) (q (w 0x17f42fc812f0bc6 0xf82072c3e90c02 0x191422f88211966 0x19b435386a11b0a) (w 0xcdc52482ad158a 0x28a43e642e7864e 0xb9c414884b1176 0xccc19c84af099a))) (q (q (w 0xab44d68ac485cf 0x3941738d13126a 0x18042fe85f9025e 0x42f180dd07d2) (w 0x226c2ff894281bb 0xecc0f1821681cb 0x3763ad80dc842f 0x2082173c27b0cf9)) (q (w 0x154640c88290f2a 0x224445087951131 0x1e2e1568bbc8ef7 0x112c29c84fd1b8d) (w 0x1bac2b5899112e2 0x24ec3e6870101c6 0x178c2a8877b0f16 0x17b42f38bc70002))))) (q (q (q (q (w 0x37438680010be6 0x1e9c14086a08aa3 0x1ec56286450f17 0x212c1b288431336) (w 0xce4193870d1062 0x1a84322892886cb 0x1ec3d38281033a 0x2b144cd89ac833b)) (q (w 0xc9c40788291042 0x1f364d688988f1b 0x29f40ce814b11f9 0x17cc2f18c110f9a) (w 0x1e9a0cec0010bce 0x241c450807b03fe 0x178c1938ac5033a 0xd9400085ed0be6))) (q (q (w 0x17cc2f185510f1a 0x37400085e70bda 0x2b144cd878a833b 0x222445d896b00f6) (w 0x1c340ce88ab1022 0x178c2a88333064e 0x42f385ed0be6 0x42f68bc701ba)) (q (w 0x20cec0dd0e1a 0x37606e819d0be2 0x2b1419b895f0f5d 0xd963078794833b) (w 0xb041ab8b191811 0x24ec3608b5e8aa3 0x2bac2a0824b0f52 0x17cc2ff85fb0422)))) (q (q (q (w 0x194c125478b8002 0x34c44af85908ca7 0x16945dd82c10f12 0x178c448889901ca) (w 0x179c12545918dda 0x92e2f1877b0f52 0x92c08c84cd0069 0xd4450424b8002)) (q (w 0x92e08c84cd0496 0x46426680350ca5 0x1dee000824b0bda 0x13343bd80350b21) (w 0x17d42f6867f0232 0x3743c580010496 0x2e5433888a08497 0x2c622c8c6530bda))) (q (q (w 0xe4179888f0592 0x266c0ff82291afe 0x42f18ac50b22 0xccc19383370f16) (w 0x24d2125c0dd0496 0x92a193c93b0bda 0x19b4562424b8eb6 0x25ac15681570d42)) (q (w 0x1c345a288bb116a 0x220c60841578bc6 0x15b60f0856c8b23 0x17c406e82f302ad) (w 0x1c345e385f9025e 0x92c1f485fd0c02 0x9bc49d40dd8002 0x37437683330ada))))))) (q (q (q (q (q (q (w 0x17e42f18bc7025e 0xfa400086010bfa 0x2de206ec70d0496 0x2be435087030cd6) (w 0x16ec12e825718fe 0x19142d285bd1b82 0x232c46988cd0dd6 0x8442fd85ff0be6)) (q (w 0x2ecc473412f8bc6 0x78c1db843f088a 0x1bac2d283c30b76 0x234c46588cd0c8a) (w 0xfa42fe85f90be2 0x55e097888b0bc6 0x4bc44581671025 0x37400081571186))) (q (q (w 0xcb619681468497 0x14341968a271069 0x232c4b2864515f2 0x12bc12588cd0bce) (w 0x22942f186df0e1a 0x4380812f1116 0x8c2125c67f01ba 0x8c63348b950c9a)) (q (w 0x4bc44585e7119a 0x2e02196c0dd0002 0xcb446586eb0c8a 0x1b7c257824b01b6) (w 0x92e06e8701114a 0xcb61238a490f79 0x12f45bc83af1421 0xcb41e1c2cb0dae)))) (q (q (q (w 0x85c3ef831507a6 0x233437586b50b4a 0x234c2fa85ed1196 0x55c46187010496) (w 0x42f1812f1116 0x19a45ca412f81ba 0x42f388cd17ea 0x1a7a0abc12f01ba)) (q (w 0x91c5bc866d090e 0x191457c88830e06 0x1a841fb877c8497 0x92c503866d0d3e) (w 0x169469885bb075e 0x18042f988c3119a 0x92e32286ed0bc6 0x1aa45d384030135))) (q (q (w 0x17c414b88c30d42 0x2be44668a070656 0x3442de86cb0b4a 0x1914125888b03c2) (w 0x42f181571196 0x26e09786ed01ba 0x91c52486790bb5 0x55e381870516f2)) (q (w 0xe6c36f8da30e51 0x298c0ab86ed064a 0x55e2d281e11426 0x298c0ab832b0659) (w 0x232c46681e10b4a 0x17fc2fa85ed1116 0x12bc097809b11a6 0x26e06e80010bc6))))) (q (q (q (q (w 0x438685f5178d 0x19fc5e3412f8136 0x1f7a04dc09b0e1a 0x1ad41e9832d0786) (w 0x169410b83150e02 0x17b444588c3119a 0x26c46985ff0bfa 0x178c09788cb0dd6)) (q (w 0x105a04dc0dd0002 0x193412340dd80ce 0x1b0c09f850a825f 0x9d435041578d8e) (w 0xd043388b948497 0xa0412543259432 0xd060c488408497 0x2d21e1c26702a5))) (q (q (w 0x19f453844038912 0x2d413c82b4882f 0x14d439244bd817a 0x110c479456d8ca2) (w 0x105e38784168ca7 0x1c9235ac2fd0685 0x19dc56346538ca6 0xace33182b28ef7)) (q (w 0x5123bec0eb14c1 0x142425f45078a0e 0x138c55540cd819a 0x1e361608d268f17) (w 0x2f8228bc60f0a2d 0x1bbc3c447958eb2 0x15b6375856c8f13 0x224a1c7c38f13fd)))) (q (q (q (w 0x1bd4656437186e2 0x1db61c5876c8f53 0x199a3d7c70d1be1 0x1b8c6d246678dba) (w 0xd8e52a83628f7b 0x2a0a3e6c75f1a8d 0x1d5c0af47ff8dc6 0x90e274824282bf)) (q (w 0xc923b8c75f0ee1 0x1b9468643258eae 0x1ece1c587b29007 0x1162406c7611bdd) (w 0xe341e544598c42 0xace31182b2871b 0xd20e8c74503a1 0x1b9c5da40358eb6))) (q (q (w 0x108e37a84228797 0x7da04bc177012d 0x17a43d441f78dba 0x1360d0804c8c43) (w 0x15da0fbc5f503ed 0xe8455c46dd8a3a 0x135c382812e8f53 0x1a9a382ca190e52)) (q (w 0xe1a243c4870ce6 0x1202339c727105e 0x12066b48d0908ce 0xef45a4804307cd) (w 0x32417c79500f6 0x2642418c491090a 0x2da4204483796ea 0x65c40448478262)))))) (q (q (q (q (q (w 0x13f439e48498322 0x544350853904ee 0x221c29f86450c1e 0x1c0457c8a070ce2) (w 0x27c20141518eae 0x9de0d18598813f 0x100e42885fb10c5 0x214644b85f31255)) (q (w 0x22820f9c1f3101d 0x1a7a407c5ed0be6 0x2be424e8a070ce2 0x1914380875702a2) (w 0x15040d485d882a3 0x215e5eb809a8d3f 0xcb2118c7570461 0x3272433c0951462))) (q (q (w 0x1c043ab86690d3e 0x1bcc00085e3095e 0x1d5c6928c9c8d3f 0x1bcc257869f0d96) (w 0x21a61dd8b408d3f 0x22d2439c20517b5 0xbb443fc8b30bce 0x220e04d80010d3e)) (q (w 0x325a443c9951255 0x1b7c25784c30a1a 0x225e03d89e09127 0x26a44cc2fd16bd) (w 0x59424c489b85da 0x22d42f888ab0b56 0x1914000809b1136 0x1a7e34f88571106)))) (q (q (q (w 0x2e5423585050f55 0x2fd43ab8bff02be 0x11ac2828bd48f57 0x179c5ff815f172a) (w 0x33143ab8bf50f56 0x1bb416082310b4e 0x20842f3882282bf 0x215c0af800088d7)) (q (w 0xe6c449415f8d3e 0x57c34f81e101a2 0x2dcc12340d190ae 0x24020afc6ed140e) (w 0x24d2282c5f90bce 0x141628288ff0be2 0x19b4471803d1b09 0x341cc403d8482))) (q (q (w 0xc9a34fc00f0022 0x1b143944327967a 0xbdc4e247ab8d96 0x220e00080d10136) (w 0x34404d82ed1669 0xe5412248938002 0x224c5d480fb020a 0x171c59c83e910ae)) (q (w 0x220c00080d1064e 0x210c2fa884a9107 0x1b4c163832c9127 0x226e1028b9905d6) (w 0x22e63a887531261 0x236e45d85ed1169 0xc5400085e31135 0x220c00085e30b4a))))) (q (q (q (q (w 0xbb446d48e190ae 0x26c068800111c2 0x7fc44082ea8137 0x16fc38f872302be) (w 0x1c19e82c103c2 0x178c36f84af14ca 0x404d888310ae 0x215c441809b0146)) (q (w 0x241c2f689008137 0x34638187248147 0x202238fc3570e1d 0xe043f48339031e) (w 0x1c4e0b983550e26 0x20243f483391535 0x1c4c405817b0306 0x6744b8471382e6))) (q (q (w 0x1b8637088ac8e47 0x2d242bc20b048d 0x4ee09d816d091a 0x5b6294852f19f1) (w 0x2312440c2051a9d 0xe544c4488385da 0x76c67348e18732 0x43c08588e1005e)) (q (w 0x20c0d1813a91c7 0x239e387816c8277 0x15a2192c3251381 0x2d22b4c41d0842) (w 0x134a012c0250042 0x118c00748e9896a 0x6743ba443f887e 0x23ae23086a48eeb)))) (q (q (q (w 0xbaa47ac07b13dd 0x1e411449038daa 0xea482c1ff038a 0x345a01dc33712be) (w 0x14fa1b5c70106d6 0x155464e453f8e06 0x24b61ad8ca09247 0x1c6204cc2f30131)) (q (w 0x150433089510d7a 0x24b633d892c8e33 0xb7a051cd130145 0xccc4d781e10d9e) (w 0x25064ef88129273 0x1cf24a4c4850b25 0x1544456494b8cfa 0x26c3a087750f32))) (q (q (w 0x15443cc89a28aa3 0x231448b80ab0136 0x26c3a087530e9e 0x2ad22a8c09b121a) (w 0x99467c8b990aaa 0x1c0439485810c96 0x13ea2c0c79502da 0x291c2a844fb8aba)) (q (w 0x1a9424b8cf8929b 0x316432682a30aaa 0x24443108661172a 0x26c3a082310f2a) (w 0x254617988ac8463 0x27340b6881b12ee 0x1d4446283750e3e 0x1d044a68231122e)))))))) (q (q (q (q (q (q (w 0x15ac04d890f11f2 0x334c0af42318aa2 0x1c0401d8af882bf 0x1d4c3a788c5122e) (w 0x243404d82310e82 0x259652389618136 0x1b0437588e71271 0x1d040a5881b12a2)) (q (w 0x25944b082310136 0x5b42458cda91cf 0x245c4b68c970c22 0x1c3447388c50ea2) (w 0x8c42d487410136 0x206a0b6c96512c2 0x26c26682f3105e 0x5b64a6816d0aa2))) (q (q (w 0x1d040b689a30b01 0xd20b6c09b0aa2 0x25340a584cd0666 0x52c40d89510aa2) (w 0x5b448b8751118a 0xd604d894d0aa2 0x15da0a5c1bf0485 0x18c44f6416d8a3e)) (q (w 0x98c049423189ae 0x18ac27640938172 0x90e10682ea8173 0x15c20b6c47702d9) (w 0xd62131c4770a3e 0x346223bc663078e 0x1f42276c5430a26 0x1d9465f451380d2)))) (q (q (q (w 0x188c310893e8a3f 0x1e8413887d68aa3 0x9c62a886211412 0x154603380730fc5) (w 0x188e41185ed1051 0x18ae46685e71195 0x1e8642285ed1095 0x1f5e45a85f11155)) (q (w 0x20be41185f11031 0x239e46985ed1199 0x1e9e3d3834d1aad 0x24e646985f51195) (w 0x34420f6c02303d9 0xe921b5c75906d6 0x323405743a580a6 0x6dc15c40af8782))) (q (q (w 0x25361a68a6e8573 0x307a4b0c2051b9d 0x8824b2c5f70742 0x77c2168295150a) (w 0x6be03a81af0106 0xa562ad84e309c1 0x233c44e8827116d 0x209e17b82f905e6)) (q (w 0x2fcc2ec8a31048d 0x1ce436587070e12 0xd5c3af866916e2 0x2abc366829492d7) (w 0x209c084882492db 0x77c03082dc904f 0x17724b7c2c1040a 0x24824bac3d50c1a))))) (q (q (q (q (w 0x22da413c93f104e 0x75c467493f85e6 0x2d3417c82f7113a 0xbcc45b82c10dde) (w 0x1f1608681150f8a 0xbe417b81fb1139 0x24dc2f386f10582 0x209c49087c5127e)) (q (w 0x1f162f985ca83f7 0x248408481fb1049 0x209e3358b2083f7 0xdfa44ec6c709c1) (w 0x1af42674937842a 0x50222ac45708aa 0x5a40648301029e 0x984063802c927f))) (q (q (w 0xff41ca823d04ce 0x1384658865b07ee 0x24fc39484d70dd6 0x2312016c0c902d2) (w 0x20721fbc81b05ee 0x25ee46383fd85ee 0x25fe29481690b2d 0x1c0c4bf836b0a15)) (q (w 0x5a4285436b8a52 0x165c381836b0d8e 0x17d434441698a52 0x247449282910ea2) (w 0x53c26b8631005a 0x108447986c70a16 0xa46381809b08e2 0x1ca40a789d907f9)))) (q (q (q (w 0x26c38182910dd6 0x164c24f81c3093a 0x5a4294859706da 0x12e401689d88523) (w 0x164c24e87030842 0x2c02016c5290b2e 0x30d436b83430b72 0x108439487250ca6)) (q (w 0xbb4457436b8e06 0xdaa1fec09b0dda 0xd0c0638141058a 0x10843948c350602) (w 0x14a41fe85090e06 0x31e24e81b306da 0x22641a183cf148d 0x1ca43298c350603))) (q (q (w 0xb4063850b0d8e 0x10841b682910366 0x12740b485970e06 0x273a063c5290b26) (w 0x14a42cb856b005a 0xa461b98b5e805b 0x26bc1a1c2f3115d 0x14a4463881d0e06)) (q (w 0x1e2c617436b8136 0x31c016836b06e7 0x164c24e809b084e 0xdcc3fd402d8a52) (w 0x109c24e849f005a 0xb604d85290b26 0x3372063ccb107c5 0x6f425484b9193a)))))) (q (q (w 0x1c0c21385930b2e 0xdae01684210a52 0x247464e8bc3123d 0x1bb439286310752) (w 0x17e41d082ed115e 0xdac46388fb123a 0x32ec0de84a90752 0x164c3818421084e)) (q (w 0x1b7c04d85290b2e 0x2fcc123436b805a 0x1a542708cb107c6 0x53c3d584d70c9a) (w 0x109c25c89d9027e 0x53e29485930b2e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,70126220951341722898841734),(2,5111761501465224958596606862622853),(3,125906699329705),(6,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(13,1376296),(18,7674732831760427630725),(22,633901772974240078741246648405),(23,12819202207),(25,12819341489),(26,16979599447),(29,139104395731133),(30,4888635188481643205678709427503273),(31,113260906135695),(37,1085493417432424617),(38,7121258456903845126292),(40,1153045212618367133),(43,1843241),(45,563003286044188704),(46,9003029036947452944562),(48,6973670993515756421256),(50,7785431306752970793092),(62,140754468446389),(64,123158187999285),(68,4462669916623847844076646281920645),(72,123155503644725),(73,515044718533180521813973803150),(74,132503634845865),(75,2150168173686488538573141885296657),(76,12886376473),(77,16979255381),(79,62569327476838052316414088),(81,131956832010345),(84,684615317376630808),(85,1153060609002578089),(87,19608222563471558884486407582096867332),(88,8744279165676485886020),(92,1139514613868953628),(93,72846082459332233862955144),(95,8301940156211544694937),(96,68010047270111171421732997),(97,1153058958460182727),(99,569519521424225367597751271623),(102,14363025563),(104,9445872510601273245915),(105,9445858992104333172870),(110,69823878770930478168055943),(113,1153027618821611673),(114,1080990365681262694),(121,9334921795541388165266),(141,9003096601389706879145),(142,141300197097568),(147,53332153090079),(149,137454927200423),(151,1139543212782207150),(153,4722929499900859949116),(154,117658348617861),(155,8449500604049652498496),(157,68007944125088694094856325),(158,75564874335441879278264467),(163,9335047910077265846336),(164,8818075149170713075782),(165,77380144799400225215422617),(166,544759509646406076895413289100),(167,42540427911502141009786475783122387101),(168,9335137996365947805877),(171,9039904516195933970589),(175,9445872508950931742894),(176,6678405983748827086872),(177,941309501624582152),(178,98966315237428),(179,1085494517279563929),(180,77380587521269540861968543),(182,4722875442959019671581),(205,5192893616968946841751801333088320),(206,139103724642493),(207,1040457421158785193),(210,73753367372096930460377261),(212,896281203341713490),(215,6678482549341814923397),(227,1153027620231053373),(228,869298644079419559),(229,594282856124500891624589729940),(230,8301940149613870915732),(232,6678284360168126455881),(233,1085494517279801513),(234,10773132750418941878276),(235,106115557138601),(242,131956697530473),(246,810742502202318989),(247,972865490711117959),(249,1026913084218613784),(251,6678387956154769383516),(252,860287045972762772),(253,876630),(254,138548666662977),(263,35062686146501874832449572),(265,1013416030641660064),(267,9003051565391755419781),(268,9445872506202152616093),(269,139103321989273),(270,5922750837791199965689772211765252),(271,995365892903272480),(278,999898081644773428),(279,626455393059973521956687487112),(280,77380587498732843241873444),(281,137451705065567),(282,9445746396616225054880),(283,594283460661206683532781674650),(284,1153027620096704561),(287,68010231742057156204273716),(289,127006345150599),(290,59848063728020279710761032),(291,12483674284),(293,9445818463007429484711),(294,76171551048213166906933438),(296,140753663410348),(297,574465840824801729019882274969),(298,4280113054993776877613),(305,4722875442960160890909),(311,1139543209829376169),(312,38217576763738117123611330412439740482),(313,981897982156111924),(315,77379554490089513994674333),(318,77379738826909367880007848),(324,127006345150633),(325,140753462083777),(326,9445872497404247711892),(327,1135026966690889852),(328,9445872498503759405217),(330,1013428127752855750),(334,12080840769),(345,279808000370424893023302664236),(348,68010268698602296885616785),(349,4706088545150464936051577227116678),(350,75564874335436931207626906),(351,8449514115399096279176),(364,1098977826827509908),(365,42041906573286160531337529889851154580),(366,103366241058964),(371,1080995317645164721),(381,1153027620096778400),(384,348491185207636623907686573640631448731801),(386,140752388055195),(387,9445732883068228214939),(390,262470492295739760873408970758),(393,4722929496600915435549),(394,9335097462319832473769),(395,123155973701728),(400,8892375605650314879142),(402,1153060609002676381),(403,131956832239721),(406,8560329705972452130985),(416,8264843959344669401113),(417,117659824472089),(418,139103322226878),(420,557132866590802964610403598400),(423,557132262127893157295816245312),(424,4722803379867624931359),(428,4353927054535982620742),(431,6235751681621865832472),(433,815247201609703581),(434,77380587593330981982445756),(437,633901772974240078741246255189),(439,8892235963271715520648),(440,1098984424769757361),(442,1153060605781156000),(445,1035932379846656168),(449,77378373754336014173970577),(452,4722803382616874033183),(454,262474421489161483201370275844),(455,32039670540121858879045636),(456,139101174309024),(457,108311694327940),(458,109411205955716),(459,116008275722372),(460,124804368744580),(463,10597091255186772397815503801025967503148503646252),(466,3837377671030823395333),(468,9335178533710396661980),(469,4722929496601989472347),(470,445701940195118468574000611360),(475,112163609419908),(476,125358017388676),(478,8892344063958369771673),(481,71635791567149200395419796),(485,262473817100029646078455365636),(486,12027664488512367419431),(489,1044962122311262409),(496,963883583378350214),(497,1035941177416278150),(498,1035945575462789254),(499,1035945575865442438),(502,4280113056093489889316),(504,3837377677628094857224),(507,12886147156),(511,8707894637619850805385),(513,1026913084621266974),(522,1040442026183917703),(523,9445872508401847091374),(524,7121298999746992775313),(525,2596457949340253378764818510217284),(527,112709740839044),(529,123616465476733269268643844),(530,113809252466820),(532,604184865318429931882050519172),(533,120406322233476),(534,815247201072816281),(535,8855121771250737520664),(537,73753035317191153793925269),(538,576514084926234656),(539,576529477485076557),(541,12483657775),(542,9445768899768605802656),(543,1076480171736342663),(548,7564052382712339865754),(550,563003285440184340),(554,35667149065317488052002886),(555,4353900032388126875727),(556,309519165997544756919495245870),(558,1013431426018943123),(564,65289669037080275546398856),(565,1035953268822188056),(571,35667481111223211886567503),(576,1040457422366900393),(577,2271892346101135253292025345753104),(579,77380144830928721678827695),(582,1013429776952729733),(588,98966247579700),(606,4868293345967529398097962876371080),(607,119861130453138),(608,98966314582046),(612,414377900465750036),(613,50583239688212),(616,6308945990),(619,1153060608667254972),(623,14966915271),(630,3579078225698861875229),(634,4381498180692119082354278908608564),(635,16980492481),(636,522469789684899860),(637,139103724904655),(642,126459139653737),(643,1004404982089474194),(647,4722803382066983731231),(649,60451936342023283242221640),(651,1085493418036633764),(652,4722875442959556911136),(655,76473450484245892672528553),(658,6641539518845151330325),(669,138553499295900),(671,9445872508951536042203),(680,8855342471824217809008),(692,1008928926440464542),(694,9445872513899338244253),(695,8855247886883912065045),(704,9445872510601608831060),(712,77380587593330981445533873),(714,9335065932723052249140),(721,574473699433001609407595872390),(723,15436906723),(725,1062975419631083653),(727,13355860100),(728,1040457419346706568),(730,810733705034899477),(735,1062977070777794724),(738,1071984270166614182),(740,4722875442960026247185),(743,344407298648360227072717044857660658319505),(744,348489025130934597170422857621378444918953),(745,109961431515208),(747,49872912988595657131204700),(759,4353940564784773193801),(783,4612194981816908292169),(784,495452590638293065),(785,1080990364607520792),(786,77380144848956864352297136),(787,9445602257236074406041),(788,576529477887762492),(789,1035953271506542656),(790,9445836479604828151977),(791,4722929499899114987597),(794,35063018201414797586178116),(799,1126026915335233695),(800,307042983687519092713074475045),(801,6383334649111002620040),(809,633901773896676373164203933905),(812,4353927054535982620710),(813,1080994217999302828),(814,1135039063399170220),(815,1135037413527748780),(819,563017031214735452),(825,42540427933790804778689802671530410144),(830,1080995317645164718),(839,1044962119895056550),(841,132506789093553),(846,8302030241949530955840),(847,124809201172684),(849,12953469063),(854,54432000286740),(855,576529477954854972),(857,85772174868508),(858,7084410015749225414812),(861,4722929496600915443763),(863,77380587552798586611278025),(864,139103590424767),(878,4722803378768113303581),(880,12080554068),(895,9445872513899338383553),(898,77380587606848379209236637),(903,140754468593854),(905,77380587377115861690359832),(908,8818548027131586863177),(911,140754468593857),(913,1139544861647274177),(917,972895731106570438),(919,56631157776457),(934,4612122919273994133535),(938,4169401060404647960601),(945,1080995317645164711),(950,30225949719762040749342724),(951,4280081520999218257940),(952,1139543212447031489),(953,9003029041897000100018),(954,9445872510601608880321),(955,1085491218207908000),(956,1099002568590901426),(957,127558852845743),(958,66497856775238581711151237),(959,1153027619627016352),(960,77380144848953015792959657),(961,4722875442960161013839),(962,70125113998060368868745369),(963,563003285574426644),(964,8560320698774204096645),(965,1040455223679312073),(966,125906229338245),(968,3350821),(969,32038674249289998237229062),(970,139104395993295),(971,1026943871617933408),(972,1376309),(973,14352044320389790793794),(974,262460819671553603842240454660),(975,262470492037476332793191841836),(976,1080990364875956252),(977,14942340130748496445506),(978,574473397201488141360880099464),(979,1044941227764793480),(980,454910297112125460),(982,1085494517078237350),(983,76471790025011701868167220),(984,1376281),(985,262473514794756239832910438404),(986,548888),(987,157909629654286698483545790378371950616637),(988,1153027619291373721),(989,3252551),(990,4612194982366663966756),(991,995403827329540178),(992,9003029036946714640556),(993,14610298737421724516418),(994,4353927053985891008553),(995,756685010740740136),(996,594245072100710509292062048272),(997,1080989269927731296),(998,132504104542368),(999,1026900988382969956),(1000,900800198816596040),(1001,1026919682362122292),(1002,454914145738465353),(1003,1035937877538447412),(1004,80273342496852),(1007,864771401797632064),(1008,1134987379439861884),(1009,1080944183911415920),(1010,963850593599782998),(1011,1035908187637710950),(1013,711654512695975969),(1015,1080962877890568244),(1018,657604719426961424),(1023,4722929499900859949148),(1025,4722929486155085283388),(1030,8301904131263621701780),(1031,131952670482535),(1034,5704802357),(1035,684627416702812184),(1043,8892375605650516467910),(1047,1035937875659399192),(1048,1013429776953188485),(1051,9445872513900344877244),(1052,4612194980715517452305),(1059,4624936624419614004798504805015688),(1060,702645111263600673),(1063,7969754636150751002757),(1064,1035951070872674400),(1067,127006076666023),(1068,711649014467035166),(1075,42540184515161372906286351990369239209),(1076,13355376725),(1079,1153060608666992733),(1080,1139544860908855453),(1081,1085495069048881321),(1082,1008886589873487968),(1083,139104396042430),(1084,1085491220020134095),(1085,56631627399206),(1086,60480052568102),(1087,1035953270701236276),(1088,70126220951341722898866310),(1089,12885590069),(1090,8892362091551219982469),(1091,1035953273654026336),(1094,77379443782600725261574342),(1095,810728206269186100),(1097,1080989265364328476),(1099,72846340826350253208010905),(1101,127558852378793),(1102,1103503968993730758),(1103,76473007690309087248416796),(1108,309519165997544756919897989124),(1116,131956428775489),(1120,1139536612759609504),(1128,123151745007640),(1131,105563385004096),(1133,1080990366486569012),(1135,73752887527039391577047177),(1136,8560329674633686073476),(1137,8560329686729857687688),(1138,8560262138231931338884),(1139,1080990367291875392),(1140,64877495017559),(1141,77380144857966263838302384),(1142,77380144857964065217847501),(1143,123710025072775),(1146,8892235973167320187033),(1147,8523422693281852891271),(1153,14161526950),(1154,38552155635218873274292905782212264088),(1162,869278299288141848),(1169,9445858998152788189403),(1174,1153045213558087855),(1175,139100368904345),(1179,77378373754336013704290469),(1180,1080989267780247616),(1183,12684894363),(1184,1080969473886789656),(1188,77379554490089514531938505),(1189,77380107928441621677850798),(1190,1126006022332702874),(1192,12080283673),(1193,463924093772251215),(1194,99517413433477),(1195,846776247090651269),(1196,64877494984789),(1197,6383316631413488566420),(1198,38690238436163497556090948),(1199,12953575596),(1200,127006345175209),(1201,140753462083795),(1202,4612194980717128228937),(1203,4612208489316315996180),(1204,54708616267050324733894729),(1205,132506722296001),(1206,1013428127148851393),(1207,8523211006505032679557),(1208,1139544860908855484),(1209,1153027620096802976),(1210,8523413693780588830886),(1211,139102986444981),(1212,8302034753247350628512),(1213,117660630319190),(1214,123708011520157),(1216,977365238222061640),(1217,977365238222078024),(1219,8597047484457519939624),(1221,68311392817365298662866984),(1222,8006751703237483102272),(1223,8006598580850152505374),(1224,1153060609204256956),(1225,1044962122311188615),(1229,106115355779241),(1233,139104663273524),(1235,9445818439365111021737),(1240,1153027619291390105),(1242,9445732883618252595407),(1243,9445872513898734067869),(1245,689132662241525788),(1246,8560262140434176327816),(1247,105015844151461),(1248,9445872508949925167261),(1250,1080989265095893016),(1251,139100368904340),(1253,6641553030194527731764),(1254,725163659089313856),(1255,7895931627206777421888),(1256,8892375584755768656008),(1260,1139534415481462938),(1261,1130509071734243476),(1265,8560158544446727987336),(1267,77380144848956864553394345),(1269,4722803382616873762847),(1274,130856783601854),(1275,7969714102104837128325),(1276,8412616116498780954676),(1277,711652310518341665),(1278,140754468847838),(1281,623995533130310267332200071364),(1282,76171182140357687318487176),(1283,139100905971886),(1284,463926292795432998),(1285,1031423831812808851),(1286,2596457949340253378764818509955108),(1287,8560081976655388745861),(1290,9335151503865355395219),(1292,139100905914525),(1293,4280131071041755308100),(1294,3984965149814021595204),(1295,1126034062429536443),(1298,9335151503865624019122),(1301,9298244508218461790415),(1302,8412616123095850721344),(1303,4612194978517769330720),(1304,633898146676441616215547707565),(1305,9445818464106941382829),(1306,4722929483406306213948),(1307,16845750444),(1309,4722875442960160522257),(1310,4280099539246220197961),(1312,941322697374924832),(1313,38690238463189493366759493),(1314,134153036538020),(1315,1843368),(1316,1040433780048076967),(1317,1099004215777730733),(1318,38690238436163497556090900),(1321,106115557138606),(1322,103915996954781),(1323,7084401004151520624668),(1324,4722929496600915632188),(1325,563007134804648013),(1326,1013416031178530976),(1327,132507124637873),(1331,4722803383716251172893),(1332,140753931976897),(1334,468429892288651341),(1336,140754468847806),(1337,1130533811484336284),(1338,137454927200415),(1339,1153054008711487648),(1340,1040437078246555688),(1341,7674552683927042113669),(1344,4722803383716720926749),(1346,53199193175658590463164552),(1347,4169432575156343218193),(1348,132504104640672),(1349,623995531359238162279860240532),(1350,72846230253987597116801177),(1351,9445818464106941358256),(1352,77380587570812985120686244),(1353,4353927054535982473286),(1354,495453140528324678),(1355,16980123808),(1356,1035925232349929606),(1357,1153027620096704657),(1358,633883637463353124092700229648),(1359,37783101295547713162223652),(1360,562996688168656916),(1362,633897844481704544924962390160),(1363,623995531359238162279457529989),(1364,8302007728900404797638),(1367,137454054727873),(1369,106115557081245),(1371,1153058958661370015),(1374,132506655170758),(1376,77380144848956865694474416),(1377,4353900032387120152614),(1378,139101174472878),(1379,1071984270167023791),(1380,73752444805181622010978437),(1381,1153027619291398301),(1382,1153054008711315613),(1383,77380144799408473029337248),(1384,8486358055704008655001),(1385,7969898751339095335045),(1386,9445858993754741416114),(1387,98966314860596),(1391,725149915261157468),(1392,127006345150639),(1393,562996688168853533),(1394,1013416031782568096),(1395,123708011421849),(1396,12953469094),(1398,126457259827241),(1399,103366240837765),(1400,103366240018453),(1401,4612140928723895689241),(1402,2064501),(1403,562997787881611284),(1404,9445872513900143747260),(1405,56630687973449),(1406,9445804949457486725286),(1407,124807187701924),(1408,124806717800596),(1409,1153058956312453295),(1410,563012082607079492),(1411,9261364533069014925476),(1412,132506655146153),(1413,131956697014313),(1414,72846082639502610793832584),(1416,139104194404542),(1417,1135011022027219100),(1418,1031423832416747653),(1419,16040476847),(1421,1867893),(1422,140753461821619),(1423,508960090515644448),(1425,12080840745),(1426,138554572283969),(1427,9298185943824139460677),(1428,125355601207437),(1430,9445818463007362384041),(1432,1098977826223325317),(1433,1139510222869659781),(1434,1080989266974941236),(1435,1026930676807311390),(1436,131956697792617),(1437,131956697014356),(1439,810733703222796349),(1441,15302295669),(1442,1026930678283706420),(1443,1135032463845720169),(1444,132506654679176),(1445,132506655170729),(1446,1098981675319574661),(1447,14315051745353585434628),(1448,564567155771003225575670390932),(1449,38690238400132502117908516),(1450,3726656680789190877209),(1451,139102650900639),(1452,6087948019062310453316),(1453,56826191711672146827321412),(1454,1080994217999442085),(1455,140754468716734),(1456,106115355779217),(1458,6678428501746964791380),(1459,1080994217999442092),(1461,815235655193903188),(1462,140754266480735),(1463,522470889196527684),(1464,132506654875825),(1467,972895731106570441),(1468,981897982156210240),(1469,3837377677628564643848),(1470,62871559003799854209179781),(1471,139103120662718),(1474,134153036538004),(1475,38690238400132502117711932),(1477,76170222544800060187263008),(1478,4722929486155085381664),(1479,106115489988768),(1480,711647912471830561),(1481,562997787881611289),(1482,140754468847788),(1483,576529479565664348),(1484,1564844),(1486,1139544861982597308),(1487,139104396099806),(1488,140754468716703),(1490,139104395968702),(1492,1139510222869700741),(1493,138552894587004),(1494,139104395731125),(1495,1004420927289032734),(1499,316948317206122673910615498784),(1501,139101174407316),(1502,140750441906352),(1503,138547122937940),(1504,9445818460808339390640),(1505,4280131071041889673284),(1506,139101174407332),(1507,141295566585920),(1508,1153054011261960382),(1509,1085494519158989001),(1510,72846340826363998915141768),(1511,4503165387915837660738304701071398),(1512,108312969494662),(1513,3837359656632179695633),(1515,1376321),(1516,134702322122836),(1517,1085495069048881318),(1518,140752992084143),(1519,138551351058529),(1522,8560104494653659848837),(1525,8043748802220925706372),(1526,4722929486155689402400),(1528,1085494518957547686),(1530,139104395632813),(1531,132506050896053),(1532,981902380337037398),(1533,130857119236286),(1534,1085494518689226953),(1535,139104395968693),(1536,522468140417458244),(1537,132506050896044),(1538,7969808679346279424133),(1539,70126110225834137407889544),(1540,1035932380047982760),(1542,1126021966526472382),(1543,4722929486155688968221),(1544,132504104681649),(1545,16980361409),(1546,648571678293106761),(1548,1130537659036631188),(1549,15089670863666976956420),(1550,77380144830940816776732848),(1552,8275540065096004141077500741042208),(1553,70125667467949770584162437),(1554,4722929496601989447771),(1555,126457260343401),(1556,8560262142083443769477),(1557,70126110225837986101665990),(1558,9445858997602965242062),(1559,9445872508401847353550),(1560,7969916788280344584325),(1561,8818075149170713075750),(1562,633901773896676373163666931885),(1563,1031423832416821381),(1564,562996688168656921),(1565,4612154448320548970573),(1566,4612154448320548937801),(1567,7933050321730756821124),(1569,7084310912915574169664),(1570,896273505820680260),(1571,15503605935),(1572,7674638256168252850309),(1573,4722803376019267125279),(1575,85770296369245),(1576,120411020517574),(1578,1085494518957547718),(1579,454914145603756037),(1580,139104194666718),(1581,1076486768202145926),(1582,119859250970779),(1583,14631485651),(1584,454914145604223049),(1586,7969898762884168753285),(1589,56631157776469),(1590,7010564445374929100873),(1591,8855513613009849483408),(1592,8227824370958781906973),(1593,77380587606821988917018797),(1594,8892344075504718184593),(1596,454914145604149268),(1597,4280153591239049781284),(1599,1153060606586691772),(1601,140752387981484),(1602,4722929486155488092192),(1603,7121298999747663880337),(1605,77380144799411771564171424),(1606,56630687899667),(1608,436895897662758937),(1609,4722803382616873754653),(1610,77380144799411771899830473),(1611,139104396026076),(1613,1031427680908943508),(1614,1153058959735447774),(1617,1153054010859184318),(1618,1139540462862344349),(1621,1040455772629680294),(1624,999917878962176135),(1626,7121289985950399848601),(1628,1130525566757953671),(1629,76472860125378542650794137),(1632,9445746396616225120464),(1633,77380144857966262831538351),(1634,1139544861311647922),(1636,1013430877135978650),(1637,140751515803838),(1638,8781695141207319584934),(1639,1135039063399170237),(1640,999919528296767623),(1642,9445818460806728720560),(1644,1049465172316979241),(1648,4612208489316181753924),(1649,139103322169537),(1650,72846340934460285912645768),(1652,1648379043718479911),(1653,125906229428372),(1656,125906229469332),(1658,8523301078498788278405),(1659,71637415128356456089854150),(1660,119860593524820),(1663,1044928033289609351),(1664,4169401057655868620831),(1668,127008962560169),(1669,8265145769249180598430),(1671,981897982155882520),(1675,77380587633871626241040558),(1677,792726454291046533),(1678,4722803383715445858321),(1679,8560068465856640852101),(1681,1153059506269577376),(1686,106114818891945),(1688,9335097462319832539309),(1690,38690238422648849107910673),(1692,8560104498502420471974),(1694,563003286044246048),(1695,38690238350575859155574801),(1696,1031430430090764457),(1697,1004371442890670112),(1698,1004391235979059292),(1702,8818120190115124674640),(1704,4722803382616873754649),(1705,8560329705973458739335),(1706,8560081978854747472005),(1707,12752216230),(1709,138554572284001),(1710,8523413684433733386406),(1712,77380144799411770892746909),(1714,127006546477225),(1715,7896107245602079424593),(1717,8412679160296561352741),(1718,38689795687281932074819632),(1719,1008926177124515936),(1720,77380587593335931865243849),(1725,4722803383716251164701),(1728,12080971928),(1731,8707908163811694452869),(1732,8560329705974398263431),(1734,137454927200428),(1735,138551351058545),(1738,7969880736940317278341),(1739,7969912284130894413977),(1742,8560104494653659881605),(1747,132506655170726),(1750,972865490711109768),(1753,108308070047764),(1758,112163609419925),(1759,8781690634855623934039),(1761,1153058959735447742),(1763,140754267390145),(1767,12752167078),(1768,16443228326),(1771,4722929496601989439573),(1773,9482765963555997745204),(1777,138548733837436),(1778,1139532763595538484),(1780,9003096605238333579460),(1789,1157531219186810932)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2080702 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x53c1b9c09b12f5 0xb40b485970386 0x14a42c984a306d6 0xe8462284e0829f) (w 0x207441084b90bf2 0x26c2c984711032 0x14a438183a9005a 0x1a6c1bf43cf86d6)) (q (w 0x24fc0a084d7069a 0x5a42c989d90192 0xff629485970372 0x23ec02a85f916f5) (w 0xf3c1fe87fb123a 0x1c0c1d484a3029e 0x26c294859308e2 0x1bac32d414f805a))) (q (q (w 0x50439484d7047a 0xdcc4ec80c9127e 0x53c25481c1036e 0x1084213802d06d6) (w 0x14a42cb85930e06 0xbb44d1402d82d2 0x6f425488c50b02 0x165c21084271976)) (q (w 0x50601685290b26 0x33c462828d1159 0x15409182f705e6 0x14a440d87f911f2) (w 0x6f617b881a829f 0x5040a781c107ed 0xb4294859702e6 0x53e179881a8283)))) (q (q (q (w 0x262146c2910385 0x206c14681b9136e 0x32ec0d98300851b 0x1ca43298c35051a) (w 0x5a42cb87030842 0x164c0a0849d093e 0x27320a0c02d0a52 0x268c2cb856b05da)) (q (w 0x53c01685290282 0xb601681411346 0x5060c9817d0fd9 0x5a6326833709ad) (w 0xa36456809b115d 0x371a148c2f31039 0xdd452343018aaa 0x314079436b8ece))) (q (q (w 0xdac0dc80f39776 0x13821b5c81b12a2 0xcdc0f6437387a2 0x194422884d71522) (w 0x7b63b38491075e 0x2f0a1bac5591291 0x3cc1a143a98742 0x1d9c671881d00a2)) (q (w 0x291c079c36b0136 0x156427183728687 0x434614839686d7 0x12141e8836b022a) (w 0x215c2f0436b89c6 0x14bc0f643738b4a 0x86e10d834283db 0xd0e44a85fb1239))))) (q (q (q (q (w 0xf3e5fc809b19f1 0xfde27086d10bc1 0xff622f800f07c5 0x1b82254c5530059) (w 0x1aac38d45098dbe 0xf6c2ec450b8e2e 0x36742e945818cea 0x33fc3e845b9840a)) (q (w 0x141450581e10f1a 0xd122dcc5e30b72 0x1dc45543458ab6 0x3e43fa45d38fe2) (w 0x193603b80710fda 0x216c3fb80f90a25 0x144e09881ef0c9a 0x11655e80451b4d))) (q (q (w 0x231a326c6310a15 0x2b52329c8c50002 0x9641238a3705fe 0xd5c5ee83850702) (w 0x196e1638c1085ff 0x1c5422cc6fb08b1 0x1162344c5210626 0x2db426844598dfa)) (q (w 0x31408b4695952a 0x33fc03788e08d37 0x1b8607d8205044e 0x9ca38bc09b1219) (w 0x166a38dc5650ac2 0x43ec47ab89ca 0x215e2ad8c588fef 0xfba44cc75314cd)))) (q (q (q (w 0x1dba1f7c457077e 0x19442e144578dbe 0x1c043ab8af88ca3 0x23ce22f83e28edf) (w 0x1eaa49fc6af0989 0x1fda3d5c7610ab6 0x18dc4ae49498bfa 0xf342e54951873a)) (q (w 0x144461243cd8b9a 0x146c36d8a4c8a23 0x149c3578aa092bb 0x24fe36f893e92f7) (w 0x25fe31983a1170d 0x156c1f184670515 0x424687428b8ec2 0x10ac20f842505ee))) (q (q (w 0x26162878c2088cf 0x262616086ed1989 0x29124cac52312a1 0xb040eb82eb126e) (w 0x1f0c3dd83cc926f 0x1eee04e8ab2879b 0x1f0e1c089bf070d 0x1a4cbc51b0ae1)) (q (w 0x1f1c447899983ae 0x119c5bc82f905e6 0x205c20f842b084a 0x1ae43ff499d8212) (w 0x7dc06784c5133f 0x223c4c487e10a36 0x1b9c1cb839905e6 0x205c3ec899d0f9e)))))) (q (q (q (q (q (w 0x1b0c49b49a18212 0xbcc4478aaf06ae 0x26824d1ca470ec2 0x205c4d18d6f0e9e) (w 0x10942338b790212 0x1fda4d0c41f0856 0x10944d08bf90bfe 0x18b23fbc42b083e)) (q (w 0x17b4122462d8ec2 0x1fdc3e383950002 0x10ac4d08bf90fb2 0x1c42122c425083e) (w 0x81430e47c78dca 0x133a30ec5e10bb2 0x9121d5c4b50756 0x107c4d08bf91292))) (q (q (w 0x32c2122c42b084a 0x6fc4bc45538aa6 0x1c2443385d88fef 0x19a430586cb0e0e) (w 0x1352433c75d193a 0x170a358c6b10d72 0x80c110494994e6 0xb63ac802c92f3)) (q (w 0x1aae35c86ab1479 0x25ba351c2c10d45 0x4143f280ef00de 0x149c0fb496f81f6) (w 0x1d7406949a39216 0xd845e749a5877a 0x269448d8d3d0a82 0x249430a822b012a)))) (q (q (q (w 0x5e44b488fb1346 0x7fc216883f0a4e 0x184361874703ea 0xb7417189270616) (w 0x77c0378ba91216 0x40442f82c10012 0x247c678891d0bce 0x207417688af12de)) (q (w 0x1f9204acbd705ee 0x2524b7c0fb020a 0x22bc17b881d01de 0x3ec3f2409585da) (w 0xbdc40e8105012a 0x1b9435d82d4812b 0x1b9c10784c285ab 0x13c37a80ae841f))) (q (q (w 0xf6c413404f80a6 0x1aee14c8ab2815f 0x15da413c3db1551 0x1da44d349a38e8a) (w 0x3140648152934b 0x26ae28181449353 0x18e618f86390a15 0x34fa013c027109d)) (q (w 0x88a427c745031e 0x124450249ad855a 0x26be1d985ab0822 0x18924d9c75d1781) (w 0x184435446258c9e 0xf4400649b78c8e 0x285452449b997d6 0x362418a8975111e))))) (q (q (q (q (w 0x236c37585a5042e 0x85e2f18b350fde 0x9ca18ac67f051a 0x118627e84610882) (w 0x22621085310111 0x1ce2142c2850149 0x3f444744fd954a 0x35342f04975820e)) (q (w 0x12242348a7a9387 0xa0c123446980e2 0x14645db83cc9393 0x122c24b8272879b) (w 0x454086888e939b 0x358411f859693a7 0x9944e4423f959e 0x272617e86a90d4e))) (q (q (w 0x283a4eac37504e5 0xb9c1bf49d78556 0x189451b42e78e72 0x335435382730ce2) (w 0x276638487071822 0x1f1a4eec65b06fd 0x5ec41946ab8d56 0x2b2c35d8a9a8f8f)) (q (w 0x22d42f1896a8d77 0x1eaa4efc0010be6 0x272e1b688b11396 0x2b5a4f0c7eb1a79) (w 0x277e1088d8113be 0x16424f2c4931839 0x37a214dc29b158a 0x33441f145918c8e)))) (q (q (q (w 0x11b414243e398a2 0x1f5c24e88da850b 0x22ac2fe88ba88db 0x22b224fc49f0946) (w 0x27b645789e98002 0x27f445e49ef89ca 0x214a4f8c7410e8a 0x60c40889f38206)) (q (w 0x1c0453a49ff832a 0x3162500c46108c6 0x15da502c46308c2 0x27f43ad88a5030a) (w 0x22c44f8850d08e2 0x27c62308463140a 0x27c64f88a0110a5 0x6444298b571149))) (q (q (w 0x1434238857702f6 0x9cc2968833051a 0x27c42ca88b10882 0x1d4c6e388a49403) (w 0x9cc28084610e82 0x27c42ca88b10882 0x1d4c6f249f19402 0x1d142868a409403)) (q (w 0x28164f888b1117a 0xd541be87bb02e1 0x5fc4298d810556 0x6543f88197114a) (w 0x140c50281731022 0x118429d84410a6e 0x15da3ddc8b113e2 0x2d2c4444a0582fe))))))) (q (q (q (q (q (q (w 0x12943eb8b450c02 0x2af43f74a0f9156 0x1a2c2d54a119a12 0x222402581651b1a) (w 0x284445a88db0be6 0x1f4a200c3fb0802 0x100459a887f10e6 0x1f4a1fdc5e307f6)) (q (w 0x59e59a887f02ce 0x226c4708d1f0955 0x10065a5820501f6 0x22944298b9113d5) (w 0x1284334896b14ea 0x28441ec84010fde 0x1d142f184610a1a 0x59c4f888bd1162))) (q (q (w 0x168a200c441141e 0x1ec0b280090766 0x100445a85f31112 0x42445783fb02ce) (w 0x11042f18461141e 0x14dc21385010f76 0xf821fdc9f10882 0x2392022cabd008a)) (q (w 0x2cd424c807b135e 0x16142f1849d0fde 0x22ea200c9f107f6 0x18042fe888910ce) (w 0x118420084999156 0xd1a200c3fb08da 0x365c1c282fd0096 0x229444482ad070e)))) (q (q (q (w 0x61c02a81228f77 0x20cc3dd88110b6a 0x17f445d89cd0a56 0x11044558b450c02) (w 0x16342c2858b13e2 0x22b41fd849f0fe2 0x2e4c40841878802 0x3dc0e644019066)) (q (w 0x100403d89af1b5a 0x9cc3f78b350a56 0x22bc0c38485093a 0x178c4f888bd0882) (w 0xfec2c68585115a 0x12143c58272830f 0x11b40c38499093f 0x61e220846107f6))) (q (q (w 0x5c455980ad06f9 0x14040da835d0c7e 0x12ac29d84610a06 0x127c4f88537084e) (w 0x61c4568001115e 0x1d0c2bb40ad8882 0x214c05688a487f7 0x20441fd817f032e)) (q (w 0x14dc27f84e109ce 0x22bc24f83d51162 0x143423888ad0002 0x27c445e844108c2) (w 0x14da056c8bb030e 0x11b625283fb884e 0x2b605689f10882 0x118c4f68963104d))))) (q (q (q (q (w 0x16142c5818708c2 0x2abc04c4463815a 0x14044568001115e 0x2044056846304e6) (w 0x2b5a056c1870882 0x61c231c8ad0002 0x140464e40ad815a 0x2b4230858b139a)) (q (w 0x22940cb85768933 0x12963af8c9c893f 0x15dc0c28a7510a5 0x143445e88b10e8a) (w 0x1294452866908e2 0x110424c85370a02 0x2b623080ad13e2 0x1fc445881831345))) (q (q (w 0x126623884a1093a 0x15dc29d817315a5 0x25d427384711162 0x214c24c88bb0e86) (w 0x27c445e850d0206 0x12ac2c58c2c8957 0x140408188530932 0x1184286845f1372)) (q (w 0x2b44f888bd0882 0x121462882728957 0x18fe27384ab0882 0x1fc4628848904e5) (w 0x18fc45885770306 0x214c24c88bb0e86 0x11c427384ab0206 0x27c445e84410a1a)))) (q (q (q (w 0xd7411b873e8933 0x122413985010a06 0x5cc0bf87f110a6 0x11c42bb849f0b92) (w 0x204422084610a1a 0x22f445d87430932 0x1a1a11bc0ad13e2 0x229431b82b30472)) (q (w 0x1ae41858b3f0e22 0xc4c31c84c5127e 0x14ac45688330b6a 0x1634242827309e6) (w 0x1d0c11b88b10b16 0x143423888a71176 0x27c445e86db0882 0x126405688b5030e))) (q (q (w 0x22c40ca89a2846f 0x8dc250849d0fe2 0x143423884991022 0x23ca11bc9f1117a) (w 0x9cc2788c510086 0x4640ca87f1091e 0x15dc2b582370882 0x8e62868471015a)) (q (w 0xac4408875f0f71 0x15ac4f8853a891f 0x22940c289f28933 0x11c42bb8499091e) (w 0x8e611c88110a1a 0x15ac11c83fb094d 0x8e611b89f10882 0x8dc08388f318a1)))))) (q (q (q (q (q (w 0x8e44588585139a 0xefc186448f815a 0x132c1f984b3078a 0x20442da8055098a) (w 0x1fc427988ad091e 0x163425189cd047e 0x8e4458858b0b0a 0x11842868471116e)) (q (w 0x61c4f888bd0db6 0x8dc45580ad116a 0x13fc2a988f28473 0x22c42c289cd18a2) (w 0x27c445e82390e8a 0x1ab211cc237015a 0x23cc2e581070b6a 0xacc62886f10776))) (q (q (w 0x20cc4a883130c72 0x229c279852b115a 0x1d0c0c386db0a1a 0x8dc45582391176) (w 0x27c445e80ad116a 0x123e4b1872a847f 0x8fc13983fd1119 0x8dc22084610b16)) (q (w 0x8e4220846d015a 0x11b2056c9f1046e 0x8dc11c80ad0b0a 0x61c4f689f10882) (w 0x61e15985ca815b 0xd9211bc71b1939 0x8da11cc765158a 0x1c043ab86691ae2)))) (q (q (q (w 0x21fc14682170bc6 0x2b429f8272846f 0x8e44f286a9090e 0x19142f187650536) (w 0x8fe1468217046e 0xecc44485f30f5d 0x19142d483150b56 0x85e1468217046e)) (q (w 0x229410b89750539 0x25d210bc28d047e 0x8de322828d0b56 0x2f5a11fc7650535) (w 0xa7411f88a5046e 0x59211bc23f114a 0x191414e8bd70b56 0xa6e00b87b2847f))) (q (q (w 0x121c13980ad01a1 0x1d9411c89e50d52 0x183c11b823f114a 0x1c92068c6eb0c8a) (w 0x2b445287030eb6 0x14746528832846f 0x22c43a789ff0aee 0x9cc24484850fe2)) (q (w 0x22b423880d11176 0x1b7211cc28d015a 0x1d6c35f423f831e 0x1bac11b8239062b) (w 0x20ca11bc0ad114a 0x27fc2bb851d10e2 0x12143f888b10e9e 0x22ec37582730912))))) (q (q (q (q (w 0x2b4456847101a2 0x227c4524239851a 0xff65ab885286cb 0x1d3c146857702f6) (w 0x3441b2851d1176 0x12a2230c8a5115a 0x118445884e30ece 0x2b411b84430472)) (q (w 0x8de452828d08e2 0x1d9c25486bf13a9 0x1c3a11cc28d09c6 0x1d6c45284618d82) (w 0x24a236c8a504e6 0x24e14c81ab013a 0x299c2a08723185d 0x1d6c049885302f6))) (q (q (w 0x1d3c19c8ac50172 0x229445680d11176 0x1bac45289710dd6 0x8fc1b24093884e) (w 0x11b404987f108fe 0x8e4458874f062a 0x229406888bb115a 0x1d6c37f4093846e)) (q (w 0x130c14d84c4813b 0x8e66bd8832846f 0x214c2a0871b0a6a 0x22b43808b57013a) (w 0x34445d828d0e9e 0x22c2049c093114a 0x2294049823f8436 0x12a423082728127)))) (q (q (q (w 0xa34271876703da 0x24e0498613114a 0x22b20f6c75b08c1 0x150438d856d0472) (w 0x1c045ab809d10a6 0x1d3c452828d0eb6 0x34445d80931162 0x276084829c8127)) (q (w 0x24e04980d1851a 0x8e641985b508ad 0x2df2032c07100c9 0x173c09c80f516c2) (w 0x21c29a849502b2 0x1b4041809e81eb 0x44407a824504e6 0x5fc41980b910a6))) (q (q (w 0x19fc04988110316 0x1b1c36680d1114a 0x1fc40b984b90976 0x1df204fc28d13fe) (w 0x20cc05c84690f7e 0x214c618817b04e6 0x1fc404f810312ea 0x5cc26c84dd13fe)) (q (w 0x12b406880931686 0x27e14688ad0972 0x12242048ad30771 0x87c16d40f58362) (w 0x44636386cd0126 0x11fc08880eb12e9 0x9cc4dc80f50fe2 0x1d3c25c867f0126)))))))) (q (q (q (q (q (q (q (w 0x12ec03284e7013e 0x22940d88339051a 0x30fc20440f581a2 0x72c223844301d6) (w 0x6c407a85350e5a 0x229433f80930672 0x139c36386cd01a2 0x3ae14684bb00ca)) (q (w 0x15dc2388d950811 0x27c3a7897509ba 0x147425d806509ce 0xa3445680eb1066) (w 0x3d40dd83ac81eb 0x229407588330a3a 0x27c456874f01a2 0x22b4256823881d7))) (q (q (w 0xc1c1e1895e81eb 0x15043ad8b7f173a 0x13142b981b5019e 0x2d0c2bb847f0fe2) (w 0x3d44528339095a 0x1b1c3a7809f01d6 0xa34456809301a2 0x27c2868870813f)) (q (w 0x34445280eb01ea 0x344452823f0d8e 0x3ae5bb8272813f 0x3d6068821b1149) (w 0x3ae04f80eb0519 0x299a088cc510519 0x2d5c14641398e9e 0x30b20acc0d1114a)))) (q (q (q (w 0x44433f83d50e36 0x3ac3818427051a 0x14d43e3857281d7 0xcdc32b84d70a1a) (w 0x30bc429895f0a82 0xd643308b5714e2 0xeec1ea88b50de2 0x19fc04988b3042e)) (q (w 0x10743a780d1114a 0x44607a88b1051a 0x4e20e5c541185d 0x5fc51d413982f6) (w 0x1ec03c88110fe2 0x110c20384090c32 0x2e429a8c7f09ae 0x19fc0e581391066))) (q (q (w 0x44420e874f01a2 0x22c407588ad0126 0x34445283fd01ea 0xe0c3f840b9851a) (w 0x1a0c342847f050e 0x195c4af8b110cc2 0x20cc29a84d70c62 0x5644298139033a)) (q (w 0x85c05c84e10a82 0x1d3c04f80d1114a 0x3d4458828d115a 0x22943ad80eb0222) (w 0x21bc2b9409f81a2 0x150438d83370cae 0x1d6c58889fd12be 0x5fc28783cd0cc2))))) (q (q (q (q (w 0x1bc42d0815910a6 0x133445b88a7116a 0x24c459821707d2 0x22c43a780d1114a) (w 0x139c40888ad01ea 0x2a6a05cc28d013e 0x20cc23f87f1036a 0x6743ad81390aea)) (q (w 0x5fc05c80d1114a 0x22c43a784e71022 0xa3404f88ad01ea 0x27c2a08de4813f) (w 0x34445283fd01a2 0x16542c9409f851a 0x22c46ed849d09c6 0x2e604f88bb051a))) (q (q (w 0x22cc10b8149173d 0xeec04f88bb0126 0x3461ea88b50de2 0xa342b380eb851a) (w 0x18540a48d7081eb 0xeec04988b3042e 0xa341ea88b50de2 0x2292088c09f1176)) (q (w 0x44444489df1132 0x44604f88bb0eae 0x60c08883251065 0x156c38d88b1115a) (w 0x22ec14685410eae 0x3d442987f1013e 0x147a068c28d01a2 0x89207ac8890c2a)))) (q (q (q (w 0x1e4157861516b2 0x4440fa887a8223 0x1e4208839b0b42 0x2d0c45982170c2a) (w 0xf5445a83bb0126 0x27c45d80d10942 0x44614680eb09b6 0x1f1433087571729)) (q (w 0xeec04f88bb0552 0xf5445a85a10de2 0x34404988b3051a 0x22ea09cc1111112) (w 0x1f120a4c09f0eae 0x1c6c32586a50cc2 0x1bc41dd81390292 0x22cc1ea88b50b42))) (q (q (w 0x22ec06884a10126 0x222414680eb013e 0x156c05c40d18222 0x22ec14688b10f2a) (w 0x18546c040b9813e 0x1024203806501d7 0x138413984bb088a 0x22ec14680d118a2)) (q (w 0xe3a032c0ad013e 0x2edc1ac887d006e 0x87c536823918ae 0x19427388111402) (w 0x85c45b850d115a 0xa345cf86610172 0x327445a85a10de2 0x27c45d87570e02)))))) (q (q (q (q (q (w 0x3792032c0931166 0x2274273881105ee 0x20cc0bd80651a2e 0x2e9414180b901a2) (w 0x1d5c380828d173e 0x4ba032c09f1176 0x14b438284d702ae 0x24e50c89c104e6)) (q (w 0x24c0328ba110a5 0x1d5c5d28b9f0506 0x3d2032c09f1176 0x24e04f88bb13be) (w 0x299c28682191065 0x1aa46b8827b0ae6 0x22ec32584930eae 0x2b605c88ad013e))) (q (q (w 0x614056861517ad 0x22b404988a50ea6 0x1c6c42984930c96 0xa3403285410ace) (w 0x19605c809f1176 0x22ec032866f173d 0x1941468565013e 0x19bc2b28b9e80cb)) (q (w 0x27e30180ae8127 0x156c01689cd0b25 0x1d5c14689ef0b2a 0x2b609684e0805b) (w 0x11ec2bb851d1159 0x148464940af9156 0xe3c26140b98e8a 0x1d7c35440d181b2)))) (q (q (q (w 0x12bc2a1823681b3 0x4460218d0881eb 0xdf2097c5410459 0x1c1c61641399566) (w 0x55e3af8bc88293 0x1cec68b828313f9 0x14f443c41598e02 0x103c1f3841d084e)) (q (w 0x3b440c41cb893a 0x1ea210bc8ab1076 0x8661d086331436 0xa4115868d0b7d) (w 0x77c6788611003a 0x8962298454843f 0x8b608280fb0fb1 0x9c211bc6c517e1))) (q (q (w 0x1b8c288423f8b8e 0xf842328c0c84e3 0xb6e1ec89928553 0x169416080cb0f81) (w 0x32e11e82410dde 0x79c2de826505c9 0x1dec12343078dde 0x169406580c5060e)) (q (w 0x10cc58a40cb8582 0xc5637781eb0f12 0xb9412384bf00b9 0xf842198649084e) (w 0x240f587890b7a 0xcac123405d8dde 0xed418382e50cba 0x1742e085bd0866))))) (q (q (q (q (w 0x8341ca81eb0f12 0x16942ed85d9158e 0x17606586ef0582 0x2e640668a070579) (w 0x34c466287010cee 0x17437782c10b4a 0x2f4416d83b6819b 0x197450185bd03d6)) (q (w 0x28dc36b84bf0842 0x32c37782c10b4a 0x33602e8669019a 0xa421982db0725) (w 0x16940f383070b82 0xaf606586ef0582 0x1e241f040cd819a 0x19e42ee8043072a))) (q (q (w 0x32c2d280cd0416 0x1bbc0d2405d80ba 0x69612287e2819b 0x197216dc3df1325) (w 0x16f4006832b0cd6 0xa45e883b505ca 0xc1e37785a50726 0x7ac4d086690fc5)) (q (w 0x91c3b983070b82 0x17742ec820b057a 0xb6c06586ef0582 0x1972183c5a500ba) (w 0x1b5c10583210e3a 0x343b984b9048e 0x16f421983b505ca 0xaf41ca81eb0b82)))) (q (q (q (w 0xb6c06586ef0582 0xc1c1ed83d50b4a 0x12ec662405d80ba 0xf7c08683948197) (w 0xb6e17c8828857b 0x181c30188a10f1a 0x12e451242e580ba 0x341da8650860f)) (q (w 0xaf617282bc864b 0xb9637781eb0649 0xc1c17280cb1341 0xf7c37782c10b4a) (w 0x16ba065c2bd07b6 0xaf6160810d186e 0xb9602e85d51b9d 0x1bbc0f583b50b85))) (q (q (w 0x19540458268864b 0x4342d78a5303ce 0x1bbc1a9895f06e2 0xc941328aa68117) (w 0x4342d78a8b169a 0x169415e82e50116 0x22e06586ef0582 0x32e00684b90ef1)) (q (w 0xb0425d87790021 0x994065839484cb 0x1bbc16085a50116 0x206a045c3db07be) (w 0xd5408b40cb85f2 0x99616082eb0086 0x9a63c680fb0b5d 0xaf616082d91731))))))) (q (q (q (q (q (q (w 0x3c45a680291291 0x314132839503d6 0x109c62f86d7057a 0x1694175804307c2) (w 0x9a430286ef0582 0x22e045805d0baa 0x245c132c0011249 0xaf658b837284d3)) (q (w 0x2e1416c832314a6 0xb9604586ef0582 0x1bbc4af8a531495 0xd565eb8812864b) (w 0x234a1b2c17d1059 0xc921b8cd8f164a 0x17841608243162e 0x90e04585a5041a))) (q (q (w 0xc964928751118d 0xc8c529832f0579 0x90c06281a5169a 0x180c37782c105ca) (w 0x234a045c08b00ba 0x2284045824385ea 0xaf602e86030c0e 0xb962938319127d)) (q (w 0xdce02e860717ad 0x4241c1c2f91025 0x231c303888b075b 0x1742f188c50002) (w 0x35c49f405d8116 0x3c40d2408b8a4e 0xdcc02e43b781d2 0x22f420088ac80bb)))) (q (q (q (w 0x8341ee8caa86e7 0xee61d08a1c841b 0xcb21e1c1a706f9 0x270a1edc6cb0e12) (w 0x167c26a83bb07d6 0xf762db85b30d7a 0x232446988671115 0x21ec674835887bf)) (q (w 0x6dc63a43598de2 0x1d842ad894a836f 0xf8669683571aca 0x20ca068c0d10995) (w 0x22f429383fd92fa 0x2644588a4701e6 0xfac06884791022 0x204436f88b708ea))) (q (q (w 0xe3a1f5c3bf078a 0x47c26384cb0a46 0xff2029c3f500a6 0x16d208fc8b11542) (w 0xe8c1c7811f12fa 0xefc1f58053073a 0x17f436f88b7078a 0x291c40880f3117a)) (q (w 0x203c07240539162 0x3ce3ad871e81cb 0x25ba08fc7611259 0x1da40a5438f8212) (w 0xe760df87aa8297 0xdd2180c7070601 0x183c4f2437589c6 0xefe2b289b48747))))) (q (q (q (q (w 0x1dd21fec6e51bad 0x1d6c05544018eb6 0x102637a84768157 0xea21f8c5f907e1) (w 0x1d3c2e443a98dce 0x2e00580888843 0x123a044c0331391 0x183c0a844538aca)) (q (w 0x89637a822482a3 0xf2107c3a1041d 0x1cc4d7403d8476 0x13e02c804e88ab) (w 0xf9222bc7490d11 0x9e4052428b8516 0x22aa052c0bd016a 0x17c44a240bd8b72))) (q (q (w 0x4143e742799212 0x81407d8b451b3a 0x2f42fc85e31a12 0x78467f87e688c3) (w 0x22d42828a0b0f1a 0x178c05e85f108c2 0x59a232c4df08c3 0x59e03d85e30f4a)) (q (w 0x308a234c07b11c9 0x1554234800d0922 0x11942f184e900f6 0x452382ed0aba) (w 0xf9c5a489c488cb 0x26f42088043075e 0x74c23544698bc6 0x74e1fc83af138a)))) (q (q (q (w 0x31416c82371389 0xf9c102889b033e 0x1cc20f81d3080e 0x343c248846900ce) (w 0xbdc52385e30aaa 0x4266829d0582 0x188a0e9c4650aba 0x8de02e81e10a2e)) (q (w 0x11ac4d982a31135 0x15546878237138a 0x42f181d30afa 0xa742ae82f7148e) (w 0xaf441041d388ca 0x17c42fe85f91046 0xa740e982379032 0x74e17b800108ca))) (q (q (w 0x8de17b82370539 0x3ec0ef80430f9d 0x178c5a285050dc2 0x33fa232c0bd0bf2) (w 0x12041f288b503c2 0x178c05e85f108ca 0x2f6176823708c2 0x36740158ce51669)) (q (w 0x178c370820511ca 0x218a015c4e900f6 0x24f211bc8650bce 0x72a1f2c9450bce) (w 0x21fc19380bf020a 0x1ec17685e30056 0x26c52380bd09d2 0xe52015c4cd0002)))))) (q (q (q (q (q (w 0x1e3450581e119fe 0x236c4428164817f 0x33fc1de81a48397 0x1e3450581e1017e) (w 0x72c0b386e0817f 0x178c274802b017e 0x452380bd05da 0x19244f3402b899a)) (q (w 0x1274523875d1906 0xbdc2f1805d0c46 0x11aa05fc29d0582 0xac05f89c510ce) (w 0x133417b81d3017a 0x34e2015ca470002 0x25841a6895f1336 0x12c6c640bd840a))) (q (q (w 0xc54014821f0d96 0x1f7c473862b162a 0xda4085810f12c2 0x2fe16085e30abe) (w 0x18ac101869b19e1 0x59e160896105d6 0xa8c12c80071271 0x17c4324819a8397)) (q (w 0x239c466862b0eba 0x7640e5822314f2 0x178c05f81671732 0xd5c05fca4700ae) (w 0x59e00084cd0056 0x26920cdc49d1365 0x2f44cc832703ae 0x178c26680bf02ce)))) (q (q (q (w 0x2fe0158a470002 0x25f42da8aa11011 0x2fc257809b1056 0x25f41b94167948e) (w 0x291c04d816705e6 0x2644094167817e 0x2fe01580bf02ce 0x230c1a483d917a1)) (q (w 0x3ec33f85f9069e 0x18ac49c88cb0dc2 0x77444d41678bc6 0xfe447241cb8dc2) (w 0x230c4c683490766 0x233433f85f1069e 0x15ac0b381cb11ce 0x2fc52380010bc6))) (q (q (w 0x9c370402b8056 0x36b406e8c07072a 0x1ec27481cd064e 0x291c2f181bf0296) (w 0x91c12e86e0804f 0x22417e848b007a 0x1da41568385070e 0x6fc01385051672)) (q (w 0x12a013ca470bc6 0x125c4af81dd04a6 0xab41c283870112 0x291c2f181bf0ed2) (w 0x444440403d804e 0x178c01e80a30b4a 0x3da01ec027148e 0x115415f8dad12fa))))) (q (q (q (q (w 0x52c03d84e9039a 0xac0df8027007a 0x26c2668a47017e 0x253a013c0010bc6) (w 0x2512015c8a30bfe 0x26b201ec94f0bda 0x3340f08d411492 0x4fc4a640898b4a)) (q (w 0xa6a05fc70b1566 0x37626184c5172e 0x300207bc3af0b21 0x145431483fd0f6e) (w 0x44636f84af0826 0x4fe3ae87071245 0x52e295855704ed 0x2b020b3cb991aad))) (q (q (w 0x30020e5c6490546 0x14541fe81110b5a 0x228a088c6df0002 0x26ca0e6c93d0bf6) (w 0x9d42ed41d396e2 0x2112129c6cb146e 0x69213ac83b0be2 0x7842144277801a)) (q (w 0x67e2d286ef033e 0xa6e48486011145 0x222217ec05d1155 0xbf617e860100ba) (w 0x114218ac09b121d 0xcfc0ad43498c9e 0x257c175433f8a66 0x231401388c6869b)))) (q (q (q (w 0x1d7c4af89a6869f 0xef607782dc86e7 0xfe648f809b1221 0xd4623f818306a1) (w 0x1b0c38380f7051d 0x31e063889c81ef 0x30aa1fec497051d 0x88a203c407088a)) (q (w 0x104e0f08d411336 0xf962f180bd07c9 0xf92214c0731aa9 0x6c46a88bd1332) (w 0x417c82f705e6 0x9e444b803c87cb 0x378a01ec5e30dc2 0x251201ec03d03b6))) (q (q (w 0x152401e889b18d6 0x9c499810110da 0xf9441580010bc6 0x9e60f1822a807b) (w 0x152443680f714e9 0xf4c1dd84cf0a82 0x251433485a5157a 0xac0e6829b0be6)) (q (w 0x42f1803d1146 0x9c49984af0de6 0x13f469182b68057 0xd5c1c2838104b2) (w 0x1c1c2b1873a807b 0x73630483e681ef 0x246214dc75f1781 0x306215bc9270056))))))))) (q (q (q (q (q (q (q (q (w 0x42449343818d86 0x31ca222c9190056 0x8143d34337866e 0x99c227865e88a3) (w 0x22244ef88ac84cf 0x1c5222ac615089f 0xd5c39d86f9038e 0xac43af87450db6)) (q (w 0x5ec2bb41c79176 0x11642a587828563 0x15da22cc7150a16 0x1a1a230c47f0306) (w 0x13d2119c5710466 0x22ac2e984e7020e 0x22bc01388ac88cb 0x11b63cd8b4e88d3))) (q (q (w 0x1ffa23ac55b13d9 0x1e7c23686fd0a36 0xdea23bc63304e2 0x1b1c0634481962e) (w 0x121e0398c22818f 0x33d21fdc41d07f5 0x774370448983b6 0x846c3448f8c0e)) (q (w 0xa8412d83ff00fe 0x77424782230b62 0x342430380431136 0xa7c04c4021840a) (w 0xfd44fc88ac80ff 0x22ac45d847d168a 0x1fc111860b0042 0x1bc03588110fe2)))) (q (q (q (w 0x22f212dc205008e 0x2044084828d1a6a 0x22943f8875100fe 0x22ec143829f0542) (w 0x22cc1028b490442 0x2ba404c407f8042 0x223c40883ff8592 0xe412d848f82ca)) (q (w 0x1fe455820500fe 0x204401c83ff111d 0x18cc45e416582ca 0x22bc14686f307ba) (w 0x43408a846684b7 0x96a1eec75104b6 0xb243a0888f022a 0xf744528d65177a))) (q (q (w 0x95c0b28b491176 0x1fc0e781db04ba 0x22ac5a188b3040a 0x1cfa03fc021168a) (w 0x91c6ae867709be 0xa2436786d3058e 0x1fe102807f1732 0x23dc44d8489091d)) (q (w 0x814010807f0c1a 0x22242fd89ec80ff 0x1d84180416580fe 0xa263f789ec84b7) (w 0x4fc3ae88ed04e5 0x28dc50f43dd8cd2 0x1be431743ff848e 0x15042a3873f01ea))))) (q (q (q (q (w 0x22b4257851b099e 0xeec45288b10e8e 0x19a455e896b07ba 0xfa430283d30512) (w 0x22bc379807f116e 0x169414688bd0db6 0x27b207ac1651166 0x59445980f505fa)) (q (w 0x1d1445840f580fe 0x5963a0873d0ab6 0x42403f8b231111 0xbd444440f581ea) (w 0x1fc07a8357114a 0x1f5c016829c80ff 0x22c4032828d0126 0x1d1c3a988bb117a))) (q (q (w 0xe22016c07f0ea2 0x9c01588b10a36 0xb404e88af051a 0x27646d8462805b) (w 0x22b414e802d0981 0x22d439788aa805b 0x120a144c07f01eb 0x254c0c18111086e)) (q (w 0x12bc5f685ed0ae2 0x22dc45689ed0a36 0xa3445e8549114e 0x22d414483e9099a) (w 0x37ea144c54900fe 0x1f34444428d88f2 0x11844ef88ba853b 0x19468e88aa85fb)))) (q (q (q (w 0xf7601688bd025e 0x118417e829d1175 0x229445683dd0a36 0x35b4454429d805a) (w 0x199413680170a16 0x28d45e78459127e 0x2e3c45d88db0616 0x22d445382ab0f9a)) (q (w 0xa743f8850900fe 0x152c2a088ad0a36 0xb445283570a8a 0x5c0848d80802f) (w 0x1aea00bc289115e 0x20444198465051a 0x15cc2b8817f02f6 0x22b428d829d0fe2))) (q (q (w 0xb44528289115e 0x2a5c4524017802e 0x5e00b88bd005a 0x5cc016812f0ae5) (w 0x147456f412f802e 0x5c0da883304db 0xa3601688a5115a 0x120c2f686810799)) (q (w 0x1ae435e84370e22 0x229c45b82390aee 0x142403f88b50de2 0x147409781bb02e6) (w 0x5c3f881b51066 0xb44528289115a 0x71a144c5450a96 0x1504144857708f2)))))) (q (q (q (q (q (w 0x20cc28e812f02e6 0x22b400b87f1036a 0x1fc4146802d114a 0x1d7c4ec8dc6825f) (w 0x22ec44488ab0c2a 0xbf4238847b0a82 0x146c2bb857308c2 0x5c0b9812f07ba)) (q (w 0x5e01688a5115a 0x1c44156863101b1 0x22b411c86b91b02 0x5cc2bb84710db6) (w 0x22f429084211176 0x20440d0883300ca 0x214c0d587f1034e 0x3ac01688a5002e))) (q (q (w 0x22f429084211176 0x1fc40d3881100ca 0x214c0d088330356 0x2bc01688a5002e) (w 0x6ac0d087f11066 0x214c01688a502e6 0x44c4294065802e 0x277c4444017802e)) (q (w 0x2be45d88ad0f9a 0x196032802d114a 0x1942f6801713d9 0x9e200bc07f116a) (w 0x274c234406580e6 0xab42f187d700ca 0x222443f802d114a 0x3ae03f88b50be6)))) (q (q (q (w 0x4be00b88b113d2 0x9cc32784550d51 0x9441ab873d0cde 0x2abc3848c110ab6) (w 0xc044e6812f115e 0x22c401688a50ed2 0x2bcc45941ab802e 0x2224028811b1066)) (q (w 0x1da410d88bd13be 0x22ac456802d114a 0x9444e588110356 0x156c36186cb139a) (w 0x4bc4578aaf0602 0x229400b88b10ed2 0x3d44574051805a 0x27207ac5410ab6))) (q (q (w 0xfca04ec07f00a2 0x1fc402a847d00a6 0x229400b88b10382 0x14446d88bb005a) (w 0x1fc45a88ab115a 0x61a029c09d1022 0x1ab431c83130962 0x20cc2da85271542)) (q (w 0x1b6c4ca86f1114e 0x1d8407a873c825f 0xb4452866106ae 0x3d603f80171162) (w 0x1d844be86bb0079 0x86c45e812f007b 0xb445280171162 0x22b402888db1176))))) (q (q (q (q (w 0x27403f88b51156 0x14c572412f80a6 0x4bc1f58687050e 0xb445280171162) (w 0x22d445588ad013a 0x14446d88bb01ea 0xb4452835700fe 0x1b3c1e883e080a7)) (q (w 0x291c04ecaaf12da 0x5c45889ed01eb 0x14446d802d114a 0x2ba00bc05300fe) (w 0x5c10d88bd0e86 0xa2a028c02d114a 0x138406c88890c2a 0x27b422589df1972))) (q (q (w 0x19bc3668273115a 0x94439e8dc7054e 0x1fc028857b0b12 0xc044e680eb06ae) (w 0x22f43a188bb0e82 0x5c01688a50436 0x7d443e88b280a3 0x1b3c51b8ae90236)) (q (w 0x2abc33086c30d96 0x1fc45a89ed02ca 0x2ef458980eb06ae 0x1d043a188bb055a) (w 0x86c0dc8017117a 0x22ec227802d114a 0x229410d88bd0e86 0x1662029c017005a)))) (q (q (q (w 0x2734028805308ea 0x1d0c45d830101d6 0xb4452821b117a 0x113a028c0170e82) (w 0x1d3c45e88bb0156 0x5c02888b10e8a 0xa6a00bc02d114a 0x522016c2ad0c16)) (q (w 0x1b6c2614051884e 0x212c06b882880a7 0x2be10d891a80ff 0x1d0c493821b0649) (w 0x3ae492874f1236 0x231a08dc291002d 0x52610d812f812a 0x291a0b2ca89002d))) (q (q (w 0x231c07581878f9a 0x3ae0a489270e8e 0x5261c2865b15a1 0x5a0d5ca53002d) (w 0x2a5c49341c185e6 0x246c3a98745118e 0x8c448f40eb81d6 0x2ac43b8d6b0076)) (q (w 0x24744bb801706ae 0x342a0e3c741192e 0x12941ae872111d6 0x21dc200866916e2) (w 0x30246c042318e02 0x1ce46858671034e 0xd5c05580f31826 0x86c38081c70462))))))) (q (q (q (q (q (q (w 0x2ba055c0eb0e82 0x2ae05589250e9e 0x2be24e860903a5 0x46a0e3cd41002d) (w 0x291c1568bbd03ae 0x273c3a189250e82 0x249c3a2891b06da 0x2252075c0eb0156)) (q (w 0x3ac097411b85f2 0x74e199801681d7 0x2efa118c4391485 0x147448c4239806a) (w 0x15245fe834284e7 0x208213cc54103ca 0x9e420182f90202 0x84430085fb11fe))) (q (q (w 0x91a13cc5ff057a 0x17446542898606 0x276c00b428d802e 0x3e607c81a4853b) (w 0xf2a15ec56100a1 0x259a17ec51b18ae 0x9f2181c6e901b6 0x245a192c35712d6)) (q (w 0x9c48b43438136 0x41c0d243cb924a 0xf3663280fd81fa 0xb740ef80ff01f1) (w 0xf3627383cc81f3 0x2304380844b0ce5 0x1bb41998971173a 0xc221eec7411ab6)))) (q (q (q (w 0xf86123895f146e 0x2e744bb8b5d05b9 0x356c60743338666 0x24941a18549129e) (w 0x6c442581730212 0x100603d82be87d7 0x2282201c001122d 0x724209442185b6)) (q (w 0x108400386130393 0x294c1bc89048873 0x434134444f8662 0x15444f1834c84d3) (w 0x71222ac2c104d2 0x11660ef895713ae 0x80c22c82690349 0x2f4193844f08aa))) (q (q (w 0x178c134444f82ba 0x151461d87c884d3 0x299c05385770a96 0x7144a78d5b0a42) (w 0x255c48b8bc51096 0x16842f1815d03be 0x24ec227860d1286 0x5cc00b83eb0872)) (q (w 0x5a053c9071262 0x7fc11044558d46 0x77c0538a5306f2 0x5c22a8551034a) (w 0x10e42278269120e 0x241c498801707d6 0x29e49883eb0842 0x15240158d5b17d9))))) (q (q (q (q (w 0x24c408489250686 0x20a2134c91702e6 0x29c13483eb85e6 0x1bcc4ac8916814f) (w 0x20a408489250a92 0xc9a134c93105e6 0x2f62f181e5017a 0x152c241804905f9)) (q (w 0x299c0918a5b171a 0x2f14425807f129e 0x6940eb81df12ae 0xbe408a810d1142) (w 0x245c000850f124a 0x5fc21c893b017a 0x23c44a389071052 0x1fe05e84028093))) (q (q (w 0x3ec49281a50f1a 0xf7402483cd020a 0x241c0538269002e 0x39400040499262) (w 0xd0c4b383e4814f 0xafc03f41238dbe 0x9e4072407f8aa2 0x228448b800112b2)) (q (w 0x48a03fc6f300fe 0x1fc48b88290ade 0x404089810b124a 0x241c024886b1262) (w 0x45408681a48093 0x27604e83ca80ff 0x291a072c60d08a1 0x2764838049013a)))) (q (q (q (w 0x19424384290cbd 0x291c15686151582 0x942032c49d0ed2 0x277413e41238ab6) (w 0x9e629e837484d3 0x9f61e8855908dd 0x9e620e842704f1 0x19610d84e300c9)) (q (w 0xafe37986f1123d 0xaea17ec2a70c49 0x2430a807301ca 0x12743cc83b1083a) (w 0x9c40e40e580ca 0x73406042bb9036 0x24274807119ca 0x4d2004c3b1083a))) (q (q (w 0x39400b8777035a 0x32004c0650012 0x1da41ab83011946 0x20f2004c09d0012) (w 0x33e2032c83f004e 0x328c038cbf9004e 0x2743b483570602 0x1da40e581228183)) (q (w 0x26e2072ca470c2a 0x18540728c2b0602 0x138c24e8769148e 0x107a060c09d0182) (w 0x4d608a80e5821a 0x6b648f80271221 0x2c3452340af815e 0x7365fb80168397)))))) (q (q (q (q (q (w 0x72e0e5857f05e6 0xaec0e58a770381 0x1da408280430072 0x33dc2bf8c028383) (w 0x26dc3e6878105fa 0xf9c52382ad0c2a 0x1da405785c70382 0x30409a841d093a)) (q (w 0x1382004c09d0012 0x55c3668cb90516 0x23ec1ab855b155e 0x2fda057c8f9004e) (w 0xbcc00b87770afe 0x2404e80af1032 0x23e401388fb0212 0x269c13440098012))) (q (q (w 0x15240bd8d3c815f 0x23ec42d809b0056 0x30628e81090202 0x20ea09ac31d127d) (w 0x1d7c56640c18182 0x2447e80c10362 0xbfc4b540c1813a 0x72e25b838c8383)) (q (w 0x5a060c0c111f1 0xbcc448826984de 0x2062137c81905f2 0xbfe060828b85e6) (w 0xc06198875f134d 0x1d7c192869306fd 0xb041ab83310602 0x14846a18bf68603)))) (q (q (q (w 0x5c180883b0316 0x2064137890905fe 0x2404e88fd0182 0x7260e480068183) (w 0x2137c4451055 0x1e1217fc90d110e 0x2dc454c43018c2a 0x21d2192c37f134e)) (q (w 0x2dc2b4806d021a 0x1a9430782670cbe 0x24321a1c4a10d4e 0xe3648d83758002) (w 0x21441a181c50212 0xde43388bdd04fe 0xcc41978a5303ae 0x1a8c574816b064a))) (q (q (w 0xd5c08e8a8917ee 0x313c2b943438582 0xec60b984450e8a 0x2dc2b4806d01c9) (w 0x1a9430782670cbe 0xec40e284a10d4e 0x2a245fb854102d6 0x304419783310ebe)) (q (w 0xa0413f82090646 0xb04574834314a6 0x2de1928ae880db 0x1b41ab875f0d46) (w 0xb040608009013a 0x27400b8bad002e 0x2ae01a80aa80db 0x88a060c7171235))))) (q (q (q (q (w 0x1aaa072c25904ba 0x6e401e416b8c66 0x20f404d883e807b 0x9661a98ae08413) (w 0x2832133c357066d 0x54a19bc6330dc6 0x14ac00643439356 0x3c45b243538a62)) (q (w 0x1e1c01543b1907a 0x150c47443cb8136 0x18cc371841a879b 0x177c21f840e87a3) (w 0x9541cf43dd881a 0xe7e185880284ab 0xe521f2c51b16b6 0x30a2201c35308ba))) (q (q (w 0x1041ee441b9062 0x3c13b43dd8072 0x14c422e852b04ef 0x9de00882768843) (w 0x10e6462809b118d 0x8643de830b15e1 0x17dc1d086e712fe 0x19d42b289fc8433)) (q (w 0x113e2488276887f 0x1b0c44e80c3018d 0x11462578ce08187 0x3122198c331002d) (w 0x151c2b8445984f6 0x16b406e445d88e6 0x376257862f0e22 0x3332231cb4d002d)))) (q (q (q (w 0x18240cd44658c12 0x19c466187388337 0x3b6076801688cf 0xf8e213856107c5) (w 0x2c1a162c2c5002d 0x1d940b444698d86 0x11be6b08cf882d3 0x11d61ce8761077d)) (q (w 0x5a19dc33b002d 0xb7c00b41d983b2 0xb8e171801685bf 0x5a23dc955002d) (w 0xc8c00b42e185c2 0xcbe19780168647 0x5a16ec2dd002d 0x3c400b447d92ae))) (q (q (w 0x3a6074801681e3 0x5a073c0e7002d 0x1bb400b40ef81de 0x121e37780168907) (w 0x5a0efc1df002d 0xb341a342c18582 0xb0e1618016868f 0x5a194c329002d)) (q (w 0x78400b432b8656 0x79e0f3801683c3 0x7c20f5c1eb002d 0xb5c00b41f1859a) (w 0xcf619e801685af 0x5a244c9c7002d 0x291400b448f93c6 0x125652b80168923)))))))) (q (q (q (q (q (q (w 0x5a24cca55002d 0xb6400b449f95de 0x1286503801685b3 0x5a03ec07d002d) (w 0x2bfc00b44a79592 0x12ae58080168953 0x5a256c2cd1625 0x237c00b44b79666)) (q (w 0x13065ec8016897f 0x5a261cbc5002d 0x2fd400b44c797fe 0x13664bb801689ab) (w 0x5a26ecbad002d 0x2d4400b44df953a 0x13d6632801689e7 0x5a27ecc9b002d))) (q (q (w 0x2dac00b44ff986e 0x140e5f280168a03 0x5a284ccf1002d 0x2e1400b451199d6) (w 0x147e60280168a2b 0x5a291c969002d 0x74400b452d8f1a 0x14ce497801683a3)) (q (w 0x5a29ac80d002d 0xb3429241f783ee 0x10f621e80168a4b 0x5a0ebc1d7002d) (w 0x8bc00b416182c2 0xd8e1b18016845f 0x5a003c007002d 0x1dfc00b453b94ba)))) (q (q (q (w 0x7e60fc80168a7f 0x5a026c04d002d 0x1e2400b442d885a 0x26616680988a87) (w 0x1ad20a8c151002d 0x258400b42cd859a 0x57e0af80168a8b 0x5a0d7c1af002d)) (q (w 0x262400b4551926e 0x87e10f80168aa7 0x5a044c089002d 0x33400b419f833e) (w 0xede1db8016819b 0x5a02ec05d002d 0x104c00b433f867e 0xe061c080168827))) (q (q (w 0x5a1dec3bd002d 0x3e400b45579662 0x7260e4801681f3 0x5a05ec0bd002d) (w 0xc0400b43b18762 0x100620080168603 0x5a199c333002d 0x86400b43e587ca)) (q (w 0x86627283e2802f 0x18b22acc30b127d 0x2ba42a881d7064a 0x1d846b2835708aa) (w 0x6fc52382910582 0x1546523853b064b 0xd1a09ac5270269 0xbec1c284ad0ba2))))) (q (q (q (q (w 0x2b9c10983570f9a 0x86c2a882910ec2 0x142109ca47064a 0x246a0a2c1450a0e) (w 0x2a3c34f42fb8426 0x121422743258bb6 0xb7428685d6868f 0xc2c19b444f89e6)) (q (w 0x151219bc633089e 0x1040d2444f83f2 0xb04175847d0192 0x2c5c33e448583f2) (w 0xd1c3c58050895b 0x1462ad859b1916 0xfda255c4ab0b81 0x138436686750256))) (q (q (w 0x42440b412b87aa 0x154604e88d287ef 0x127a0d1c1a31ac1 0xbc47188e101ca) (w 0x8142a2810b021e 0x52c2af846e805f 0xd4448b40e58eba 0x11be0dd83908297)) (q (w 0x206c6a8850d09b1 0xd40a587f908de 0x86c486414b9216 0x118c06281a488df) (w 0x120c1608515021e 0x11bc0a5885d03a6 0x643ce414b84d2 0x18cc5a983d10626)))) (q (q (q (w 0x1cdc1bb873e84d3 0x1c1c2b0873686ef 0xae04d802a88df 0xa5436883ad1315) (w 0x171c26688c307aa 0x158e62186428a2b 0x2e642b18a870fe5 0x17f4179854503be)) (q (w 0x29e409b8a2d0ac7 0x23142e383ad1116 0x434469851507d2 0x84516413780fe) (w 0x23144458a790ac6 0x43428a83e911a6 0xfc414643ad80fe 0xeec1d6805905de))) (q (q (w 0x16628a88c5026e 0x56a09bc47707a1 0x8f419a828d8686 0x99e3ad826685df) (w 0x1074213853d0469 0xe7422087f6846b 0x183c2dd43358ab6 0x2ef21a1c3af0c8e)) (q (w 0x23a1d6c2ad0ebe 0x7842df408f8046 0x146c17d43af8c26 0xa640dd837c87a3) (w 0x273c427883e883b 0xe3a213c8c70362 0xf4448544778a5a 0x14f66b385768a2b)))))) (q (q (q (q (q (w 0x1dc2b1c0ed0261 0x5e44c187fb107e 0x23ec0b981850302 0x5cc0d88b8a8adf) (w 0x55c0e088770a82 0x7061ab82fb0ebe 0x15ce30a82f11129 0xec4938d4305f5)) (q (w 0x1c1c17e8bf88aeb 0x33542ba8dc704a2 0x148447d806d0ae6 0xde401d8927084e) (w 0x5cc49282fb0ebe 0x6ec3fd81b1107e 0xd5c0e080af118e 0xbee46389250ebe))) (q (q (w 0x70417d87cd0291 0x2494463875f06ae 0x52408d881c8293 0xeb417981d68237) (w 0x207449288c70236 0xd0c6b7411b8292 0x16fa0a4c6cb0e0e 0x16fa0e0c64903ce)) (q (w 0x1ec41aa42fb8c9a 0xd0e36d871085fb 0x1ce21aacb990e71 0x2a4c267437992be) (w 0xeb62a38663078e 0x1e4a1e3c75d1945 0x3c40ad4427806e 0x11e44cb415b8106)))) (q (q (q (w 0x26e433784528ae7 0x15d62ad84c688a7 0x1d9c2ad895f16bd 0x120c0e982e08af7) (w 0x15fe0ef82dc8afb 0xc6018803707e1 0xde3938b670e51 0xebc067839b0991)) (q (w 0x43404a43af8a12 0x81440b846b0002 0xa8c21482230406 0xfc630a82ed03b2) (w 0x1e7c2a0834b012d 0x21ec330845b1b1a 0xbac41181f506be 0x18541f88b991136))) (q (q (w 0xbb416088250f6a 0x18ec31e842f1042 0x1bec31883af1042 0xc4c28586f90d72) (w 0xc6436f82ed0e2a 0x206a04bc5270e8e 0xd2e23583138002 0x146c01783891015)) (q (w 0x1d1c40f85e308d6 0xbe01580270002 0xbb417e80071036 0x1d1c172435f9026) (w 0x202424180cf1056 0x11f4231881b05ba 0x454086881703be 0xb0417e835f012a))))) (q (q (q (q (w 0x2022172c81305da 0xabc24c87e9012e 0x1854039822b06de 0xc2c3578c611032) (w 0x25e3a382ed03be 0xb8c0ff83671ba1 0x149c40481610932 0xb0404a8115012e)) (q (w 0x205c17282ed03be 0x202c08682fd022a 0x25e40980950226 0x12dc0ff82971a35) (w 0x205c04b882b0942 0xbc04a8115021a 0xb9440982ed05fa 0x43440b402f9042))) (q (q (w 0x7e41754097822a 0xbc40d42e58582 0x80c01c8226805f 0x1b2c34c83548073) (w 0x12c2e085bf0456 0x205c10f8029003a 0x78430880c50072 0xbf401784870a12)) (q (w 0xbaa014c81305da 0x7fc03f8d1b0066 0x2544bd882b0942 0x8418586230002) (w 0x250416082fd000e 0x584067881b0052 0xbaa010c81305da 0x7425081ff045e)))) (q (q (q (w 0xb04241807f08c6 0xc64293850a805f 0xbc41580398c66 0x20844e28001012a) (w 0xbb417e81610042 0xa44a088291026 0x1744e240219036 0xc2c4bf402f8c46)) (q (w 0x33d416e882b1032 0x81403f81df096e 0x12e28488211052 0x7fc24c80391011) (w 0x187c40c807300c2 0x77c25b82dd1056 0x25c28488210582 0x454010804b1046))) (q (q (w 0xbf440d8001012a 0xa401789411052 0xae2010c81305da 0x1c00d402f89c6) (w 0xe61ab8020800f 0x8ca025c5e90751 0xa641528097946e 0xf41be881f050e)) (w 0x87e0da882906ae 0x6d42bb851d1011 0x1b582e6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(1,70126220951341722898841734),(2,5111761501465224958596606862622853),(3,125906698272808),(4,123708011053128),(5,68009641239055924328562821),(6,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(11,38690238422648849913421876),(13,1376296),(16,12886147096),(18,7674732831760427630725),(19,15100207189),(20,132504037294104),(21,8322211925),(22,1085494517749522601),(23,68010268698601747129802897),(24,454910296507867143),(25,12819341489),(26,16979599447),(27,633901773896676373164203671724),(28,12819038232),(29,139104395731133),(30,131956496408733),(31,113260906135695),(34,8892371100950370828488),(36,1080987068824158280),(37,486445391383535689),(38,7121204408210624249908),(39,257522661627167865631523676169),(40,9445746394417134641312),(41,563000536661114948),(43,1843241),(44,72544072586067930838990873),(45,563003286044188704),(46,15504023604),(48,6973670993515756421256),(50,123709420699676),(54,106110388863028),(56,1013429777288773836),(62,140754468446260),(63,16107888772),(64,123158187999285),(68,72846340961489029965357108),(69,4722929479556337475609),(71,918828893057712269),(72,123155503644725),(73,139104395911375),(74,14362001473),(75,31572694465052850681950255554365095984),(76,12885336089),(77,16979255381),(78,131954348261448),(79,1085494519158989007),(81,131956832010345),(82,515045321926098099812703469702),(83,1080990365681115221),(84,684615317376630808),(85,139102583791745),(86,8191322758108935364761),(87,9445818459706277478588),(88,8744279165676485886020),(91,77380144655278989490143366),(92,563003285573984285),(93,72846082459332233862955144),(94,1080989267847356468),(95,986394433817002141),(96,139103255052384),(97,77380292395882359444660424),(99,74055192953587822306640072),(101,10201235497),(102,8892375604550803234868),(104,2353021985120352418747718345891846),(105,9445858992104333172870),(108,8892393620597372362928),(110,1427417854162500305519225176892233940527022149),(113,1153027618821611673),(114,596755108687679979550468710484),(115,84122639949876),(116,86321663205428),(117,14362353750),(118,86321931657268),(119,84122639835188),(120,86321663090740),(121,16980238529),(122,1080987620057096385),(123,140752186753183),(124,72542485913845223742668852),(126,131955824992388),(136,38690238418139752862228552),(141,117655261069376),(142,141300197097568),(143,123708951240879),(145,1153054010859249836),(147,53332153090079),(149,8523395679932774998217),(151,14362869846),(153,4722929499900859949116),(154,4722929479555867713556),(155,784731263351161667985510806748999130210751828869924618244),(156,7121298993149788815517),(157,68007944125088694094856325),(158,75564874335441879278264467),(159,132506655138011),(160,711647910324084761),(162,77380107928421827247038610),(163,9335047910077265846336),(164,621519653088619481380817543264),(165,9335016377731504570420),(166,544759509646406076895413289100),(167,10201235509),(168,1139543212245458996),(171,1085494518689046718),(172,1153060609204142300),(173,66497856775238581174181940),(175,9445872508950931685428),(176,5608481308422950846488),(177,941309501624582152),(178,132504104468532),(179,12550766758),(180,1139543211641413805),(181,38690238422648850383282249),(182,4722875442959019671581),(195,132506252222624),(205,1085494518890438832),(206,139103724642493),(207,70126220964844823118905396),(209,77380144799411770892738717),(210,131951194325124),(212,896281203341713490),(213,106115557081140),(214,126458938441830),(215,6235706646177697013812),(218,3914903716141953561921705747283992),(219,8892344075504718160017),(222,10201235521),(224,8892375604548789968948),(227,1031430430090666036),(228,1044961020584730676),(229,262474421489161487049996951556),(230,132506050895924),(232,4612140935321771122740),(233,139101174472756),(234,10773132750418941878276),(235,106115557040180),(236,95119098552372),(239,92919806599220),(240,125905424130100),(242,131956697530473),(243,125905692565556),(245,125905155432500),(246,139103590539457),(247,972865490711117959),(248,1026913085091250229),(249,1026913084218613784),(251,5460799257900634308660),(252,860280448097615924),(253,876630),(254,138548666662977),(260,139102583488540),(262,127008761307271),(263,3837377681477190885412),(265,123709421002838),(267,7379368705414207340568),(268,8486515704233505390745),(269,16980385985),(270,5922750837791199965689772211765252),(271,326703143682981000623654354243445804630040),(274,468430991934496847),(278,10268737620),(280,4722929499901061079109),(282,77380550627778094102216860),(283,1035953269224841246),(284,70925010264148),(287,2271884921785777626877429379833922),(289,131954281152553),(290,80273342496881),(291,12483674284),(293,9445818463007429484711),(294,76171551048213166906933438),(296,140753663410348),(297,9261337509272361509036),(298,10597091255186772397815503801025967503148705071150),(300,127006546477231),(301,15101288641),(305,4722875442960160890909),(306,1080981565830135893),(307,139104597057709),(308,11693407053131927256524673671852693229917710909469),(310,5940428105819401920541),(311,16912449560),(312,4722929492203473215579),(313,1134975282328608797),(314,1035937875927834652),(315,131956026753228),(316,77380550627777544346738844),(318,71939388270291888180371598),(322,131402243891334),(324,138001394286764),(325,109961363914805),(326,465521675725584822268471689356),(327,1135026966690889852),(328,117657945423925),(330,1013428127752855750),(333,8892375605649107067056),(334,1130509070056456244),(340,9224335917139552092294),(344,4722803382616403992605),(345,279808000370424893023302664236),(347,16913186940),(349,123709420666904),(350,1153053461439013079),(351,15436791927),(352,1466420),(353,12550823988),(354,12013690932),(358,7084410015748688412725),(362,316950432383504056055675256852),(363,103914923008052),(364,1098976177224319028),(365,131951596797993),(366,103365100077108),(367,1098981675118133300),(368,1098981675118002228),(369,1098976176620339252),(370,761199607028023348),(371,633900866833313711629301956796),(375,477897147109524877472645136524),(381,574473396463451722683612102716),(383,1035953273653952599),(384,72845197092188886196756532),(385,4612122915425703338009),(386,140752388055195),(387,9335151503865624060082),(390,262470492295739760873408970758),(393,83569863745560),(394,139103522553943),(395,123155973701728),(400,8892375605650314879142),(401,106115557187636),(402,5192893617573409778595009349943462),(403,131956832239721),(404,103916399468596),(405,139100906020916),(406,8560329705972452130985),(407,106115557072948),(408,106115556941876),(409,76473561182722533409062964),(410,8302007728900069138585),(411,2542513648970806529257551908046020154373865508),(413,103915459944500),(414,139100905906228),(415,76472859846120726573711412),(416,8264843959344669401113),(417,576529479968325724),(418,139103322169534),(419,1080987620258488521),(420,72845898136035275568423052),(421,1035953268822040600),(422,106114818867366),(423,123709420994624),(424,4722875442959690752017),(425,1013431426018943109),(426,140754267521196),(428,110620845033842073299173446),(433,783720903834050612),(434,5829873724570430832665),(437,1044958823038181577),(440,138554572800129),(441,1085473625686245545),(442,123152282419287),(443,1126030763626078369),(444,1153058959533809836),(445,1035932379846656168),(448,137999716352052),(449,105563317338153),(452,4722803382616874033183),(454,123159664459872),(455,10268737622),(456,139101174309024),(457,108311694327940),(458,109411205955716),(459,116008275722372),(460,124804368744580),(462,1013428127618572441),(463,6973445789340500926532),(465,9445818459157327061168),(466,3837377671030823395333),(469,316950433342874385867850047558),(470,35667481111223211618132047),(472,671110017394835484),(475,1080950232232017972),(476,3984965149814021595209),(478,846766900167876660),(479,1153040266292764879),(481,7121298999746992791705),(483,132506252337342),(485,53332153114644),(486,64877696344151),(487,1139530566855147724),(488,7896075727001489162325),(489,1044962122311262409),(493,1130531065322373289),(494,70126220915314025458876551),(495,69823657301866269429465128),(496,7121289987050045800602),(497,1035948325315731656),(498,316950432826297991761855283252),(499,1035945575865442438),(501,131951596798005),(502,4280113056093489889316),(503,35667149065323535231688772),(507,968354193227153432),(508,139103657705574),(509,138553499295951),(510,76171218979794942963597436),(511,1099002567986626732),(512,8449514115398290841652),(513,8302030241950000717958),(515,70126110248360382553465030),(516,4169432591651232735311),(521,8560320680630114631732),(522,1040442026183917703),(523,9445872508401847091374),(524,7121298999746992775313),(525,70125999554385140944257157),(526,7121298999746925633681),(527,112709740839044),(528,1080987620459790493),(529,123616465476733269268643844),(530,113809252466820),(531,32039153918680209994088487),(533,120406322233476),(534,783716505653289012),(537,73753035317191153793925269),(538,576514084926234656),(539,576529477485076557),(540,139102583783488),(541,12483657775),(542,9445768899767733321780),(543,1153060608331669711),(546,16912687228),(548,7564052382712339865754),(550,563003285440184340),(551,1040424433192435764),(552,4612208489316315996228),(553,633898145938499794024397373641),(554,12953116724),(555,20771540473460729793991271328740917277),(556,72240992355726661814173829),(558,4722875442960026755151),(560,4722875442960026296337),(561,1098981675117879348),(562,8892402627247341117606),(563,9445858998153123594415),(564,1130533264211607716),(565,1035953268822188056),(566,2150158272584468679683760567369732),(567,140753462059223),(570,8302007728900203356313),(571,125904349741108),(573,95118292983860),(574,846769649215381556),(576,1076486767530885288),(577,16980549684),(578,72542485913844124365258804),(579,16443547700),(580,139098758217780),(582,1013429776952729733),(583,8560158540048412770356),(584,134153036398644),(586,7084401000295847854108),(588,103915527053364),(591,103363288014900),(592,139100905914420),(594,1126032413497737409),(595,73752444791660927054290996),(596,124807187562548),(597,73753035317174658703458356),(598,1080995317645164722),(603,1139503624390484020),(606,4868293345967529398097962876371080),(607,73752887513523093794529332),(608,134698496589876),(609,139101174267956),(611,139104395968564),(613,50583239688212),(616,6308945990),(618,139104395567156),(619,1153060608667254972),(620,139102986444852),(622,139104395730996),(623,633883636688580807523528048656),(630,3579078225698861875229),(633,564567155770944674382266662964),(634,7969898751338826735668),(635,16980492481),(636,522469789684899860),(637,139103724904655),(638,1031427680103465012),(639,1031422181739896884),(640,689132665597231156),(641,8560050449807722979380),(642,126459139653737),(643,1004404982089474194),(645,576529479028670524),(647,4722803382066983731231),(648,125905088446516),(649,65287897906425674170875920),(650,963876431518736470),(651,1085493418036633764),(652,4722875442959556911136),(655,7969714099905276977204),(657,38690238368600706582650932),(658,5829855721168379822101),(662,125904350126132),(665,139098758258740),(666,8301904131261742612532),(669,1013416030373150772),(670,529898787827998932075587223584),(671,1153027618821636148),(673,8560320698774203703348),(674,127006345076788),(680,131948912115776),(681,139103389237300),(683,1098971227744149556),(684,6973445789340165382164),(689,7969714102104837128244),(692,1008928926440464542),(694,9445872513899338244253),(695,529884581399907292811589066783),(697,38690238422646651494244425),(698,1139543211977138228),(701,1139534415212847276),(702,1139516820543406132),(703,846769648611401780),(704,1044962122311327951),(721,574473699433001609407595872390),(723,15436906723),(727,13355860100),(735,1062977070777794724),(738,1071984270166614182),(759,4353940564784773193801),(782,72544330867513709645332678),(783,4612194981816908292169),(784,495452590638293065),(785,1080990364607520792),(786,77380144830927622167199917),(787,9445602257236074406041),(788,576529477887762492),(789,1035953271506542656),(794,35063018201414797586178116),(800,307042983687519092713074475045),(809,117660629925952),(812,4353927054535982620710),(814,1135039063399170220),(815,1135037413527748780),(819,563017031214735452),(830,1080995317645164718),(839,1044962119895056550),(842,9445858922827650621510),(845,963857191877648518),(846,8302030241949530955840),(854,54432000286740),(856,8255103046),(857,85772174868508),(864,139103590424767),(878,4722803378768113303581),(905,77380587377115861690359832),(908,8818548027131586863177),(919,56631157776457),(934,4612122919273994133535),(938,4169401060404647960601),(945,1080995317645164711),(950,30225949719762040749342724),(951,139104396026044),(952,1139543212447031489),(965,1040455223679312073),(968,3350821),(971,1026943871617933408),(972,1376309),(976,1080990364875956252),(977,14942340130748496445506),(982,1085494517078237350),(985,262473514794756239832910438404),(986,548888),(988,1153027619291373721),(993,9445602263833949544608),(997,1080989269927731296),(999,1026900988382969956),(1000,900800198816596040),(1002,454914145738465353),(1004,80273342496852),(1007,864771401797632064),(1008,1134987379439861884),(1010,963850593599782998),(1011,1035908187637710950),(1013,711654512695975969),(1018,657604719426961424),(1023,4722929499900859949148),(1025,4722929486155085283388),(1034,5704802357),(1035,684627416702812184),(1047,1035937875659399192),(1051,9445872513900344877244),(1052,4612194980715517452305),(1059,4624936624419614004798504805015688),(1060,702645111263600673),(1064,1035951070872674400),(1067,139104194666711),(1068,711649014467035166),(1076,13355376725),(1082,1008886589873487968),(1083,139104396042430),(1084,1085491220020134095),(1085,56631627399206),(1086,60480052568102),(1089,12885590069),(1091,1035953273654026336),(1097,1080989265364328476),(1108,309519165997544756919897989124),(1116,131956428775489),(1128,123151745007640),(1131,105563385004096),(1139,1080990367291875392),(1142,77380144857964065217847501),(1143,123710025072775),(1146,8892235973167320187033),(1153,14161526950),(1162,869278299288141848),(1184,1080969473886789656),(1197,6383316631413488566420),(1198,4722929492203204681748),(1199,12953575596),(1202,4612194980717128228937),(1205,132506722296001),(1206,1013428127148851393),(1209,1153027620096802976),(1212,792726454156722311),(1213,4722929479556337475604),(1216,977365238222061640),(1218,67793224213266465923706883321838698527),(1219,8597047484457519939624),(1223,8006598580850152505374),(1224,1153060609204256956),(1230,1031442521966821508),(1231,4722929494952252244051),(1236,846764701413171340),(1237,995397782834733202),(1240,1153027619291390105),(1241,8892375605650248040624),(1245,689132662241525788),(1247,105015844151461),(1255,7895931627206777421888),(1256,8892375584755768656008),(1264,47758325907515922109415516),(1269,4722803382616873762847),(1274,130856783601854),(1275,7969714102104837128325),(1277,711652310518341665),(1282,4722803382616403992601),(1284,463926292795432998),(1301,9298244508218461790415),(1302,8412616123095850721344),(1303,4612194978517769330720),(1304,633898146676441616215547707565),(1305,9445818464106941382829),(1306,4722929483406306213948),(1307,16845750444),(1315,1843368),(1316,1040433780048076967),(1324,4722929496600915632188),(1325,563007134804648013),(1327,132507124637873),(1331,4722803383716251172893),(1332,140753931976897),(1338,137454927200415),(1340,1040437078246555688),(1344,4722803383716720926749),(1346,53199193175658590463164552),(1350,72846230253987597116801177),(1351,9445818464106941358256),(1354,495453140528324678),(1355,16980123808),(1359,37783101295547713162223652),(1360,562996688168656916),(1367,137454054727873),(1369,106115557081245),(1371,1153058958661370015),(1374,132506655170758),(1377,4353900032387120152614),(1384,8486358055704008655001),(1393,562996688168853533),(1396,12953469094),(1398,126457259827241),(1401,4612140928723895689241),(1402,2064501),(1403,562997787881611284),(1405,56630687973449),(1406,9445804949457486725286),(1409,1153058956312453295),(1410,563012082607079492),(1412,132506655146153),(1413,131956697014313),(1416,139104194404542),(1419,16040476847),(1421,1867893),(1422,140753461821619),(1423,508960090515644448),(1427,9298185943824139460677),(1428,125355601207437),(1430,9445818463007362384041),(1435,1026930676807311390),(1436,131956697792617),(1437,131956697014356),(1443,1135032463845720169),(1449,38690238400132502117908516),(1450,3726656680789190877209),(1451,139102650900639),(1455,140754468716734),(1456,106115355779217),(1463,522470889196527684),(1464,132506654875825),(1468,981897982156210240),(1470,62871559003799854209179781),(1478,4722929486155085381664),(1484,1564844),(1486,1139544861982597308),(1493,138552894587004),(1495,1004420927289032734),(1507,141295566585920),(1509,1085494519158989001),(1510,72846340826363998915141768),(1511,4503165387915837660738304701071398),(1512,108312969494662),(1513,3837359656632179695633),(1517,1085495069048881318),(1518,140752992084143),(1519,138551351058529),(1526,4722929486155689402400),(1533,130857119236286),(1537,132506050896044),(1544,132504104681649),(1545,16980361409),(1546,648571678293106761),(1549,15089670863666976956420),(1555,126457260343401),(1558,9445858997602965242062),(1560,7969916788280344584325),(1561,8818075149170713075750),(1564,562996688168656921),(1566,4612154448320548937801),(1571,15503605935),(1572,7674638256168252850309),(1573,4722803376019267125279),(1575,85770296369245),(1576,120411020517574),(1578,1085494518957547718),(1579,454914145603756037),(1581,1076486768202145926),(1582,119859250970779),(1590,7010564445374929100873),(1591,8855513613009849483408),(1592,8227824370958781906973),(1596,454914145604149268),(1597,4280153591239049781284),(1601,140752387981484),(1602,4722929486155488092192),(1603,7121298999747663880337),(1606,56630687899667),(1608,436895897662758937),(1609,4722803382616873754653),(1610,77380144799411771899830473),(1611,139104396026076),(1614,1153058959735447774),(1626,7121289985950399848601),(1628,1130525566757953671),(1632,9445746396616225120464),(1636,1013430877135978650),(1637,140751515803838),(1639,1135039063399170237),(1642,9445818460806728720560),(1644,1049465172316979241),(1650,72846340934460285912645768),(1664,4169401057655868620831),(1669,8265145769249180598430),(1671,981897982155882520),(1694,563003286044246048),(1698,1004391235979059292),(1705,8560329705973458739335),(1709,138554572284001),(1710,8523413684433733386406),(1719,1008926177124515936),(1725,4722803383716251164701),(1734,137454927200428),(1735,138551351058545),(1747,132506655170726),(1750,972865490711109768),(1753,108308070047764),(1758,112163609419925),(1759,8781690634855623934039),(1761,1153058959735447742),(1763,140754267390145),(1768,16443228326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2080702 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcb41ed82cb0279 0x2924209413d92be 0x21320e3c607038e 0x16fa117cc4f04e6) (w 0x63c5c642339b66 0x14c35c8342831f 0x23242ad83de80a7 0xa661ea829484e7)) (q (w 0x1fec23f86dd1215 0x273c0d881bb107e 0x231c08d80eb02e6 0x3bc28a81f6854b) (w 0x46c54b838f124e 0xa944638477123a 0xcca15cc36d054b 0x6a165c48309ba))) (q (q (w 0x2243e742fd8456 0x18042fc87e70036 0x2260d285e30be2 0x74c26c844b1739) (w 0x1b4c170432d8906 0x50c1f0435f8d8a 0xd9e0f0801a8287 0xae21b7c60100d9)) (q (w 0x30542bb42b98212 0x6ee3a281730376 0xc220f5c1eb0779 0x114401543098586) (w 0x1f642fd8000871f 0xab465a43a98f9e 0x3e616e81d901f2 0xebe36186cf05c1)))) (q (q (q (w 0x243c48b822f03ed 0x7dc43143db921a 0x8bc1f48c930aa2 0x43e58b391126) (w 0x49a1efc36d07b6 0x1342d9885d0d7a 0x17d4319851b066e 0x6c415c81cf03ee)) (q (w 0x354c3e7404d8e86 0x7940ec857f027a 0x42f183271672 0x1341ba4127921e) (w 0x122026c2b90bea 0x134498891703a2 0xd7c0d88165024e 0x15f422282dd0a6a))) (q (q (w 0xae417084870db2 0x49e0ec8372809b 0x7442fd85510036 0x217209ec36d0002) (w 0x5940b981a713d6 0x1d1415c813d122e 0x69c6498862827b 0x4f449d884302ca)) (q (w 0x111415c822f0e8a 0x40938796827b 0xae409e8931121a 0x407c81e4824f) (w 0x19fc3a183db07be 0x14d415c804d024e 0x121c2be844505ba 0x2c0c1bf404d85c2))))) (q (q (q (q (w 0x49a09ec95f048e 0x1d7c0d8813d03ce 0xebc33f84dd02ca 0x13416182dd0a6a) (w 0x212c05c886a83cb 0x1d0c1ef43379262 0xd7e38681e7066e 0xf7a1f0c5ff06e9)) (q (w 0x4f43a0870d09fa 0xae429a81e506be 0xebc16e804d0586 0x243411789e087bf) (w 0x10742ff80010e1a 0x7941af895f048e 0x13416182b90a6a 0xfc61ef801b05ba))) (q (q (w 0x257c39f8541066e 0x14d41d782b906be 0x23a209c1e505ba 0xdf40a9895b16c2) (w 0x1f0c39985690a0e 0x257c12f82ee811f 0x13340d8808f0e7e 0xb7429a83af0572)) (q (w 0x23e02682c50586 0x97e19986c11621 0x257c1ae808f06bd 0x97c22285350572) (w 0xb7402686c903ca 0x1114047841285df 0x13436481e504be 0x2c2c00083da811f)))) (q (q (q (w 0xae407f81a503d6 0x1b2412f8445058a 0x79429a80f90036 0x54a12fc08f009a) (w 0x6920b7cb2902de 0x97c0b781eb01fe 0x1cfc04781a701f2 0xb1416e83af05de)) (q (w 0x31ba047c1e5009a 0xd741e18c8704ae 0x13416182dd01f2 0x217207cc08f03ca) (w 0xfc407fc90d0a92 0x6c41ef80a7066e 0x9ec3ad837d088a 0xebc123813d0cee))) (q (q (w 0x13416182b90a6a 0x29e07c808f03ca 0xdf422281b106bd 0x29c0f382570596) (w 0x79416e85350572 0xd7c22240a781f2 0x1cc40f386270596 0x29c4af835b137e)) (q (w 0xb0c0f2808f01f2 0xb7415c8535009a 0x4c400f81a4809b 0x14ec523408f83de) (w 0x17fc00040a7837e 0x21040bb87fc81f3 0x115a0b7c7eb10c2 0x1b6c290850b08ba)))))) (q (q (q (q (q (w 0x21440e4888682ef 0x6ac12c80010bc6 0xb0402682b9121a 0x75e0eb804c8393) (w 0x245c03681bb02c9 0x20f40d5826b02ee 0x1d1418581190f6a 0x74c2228c4f0572)) (q (w 0xdba0bbc04d0662 0x6c0bb800101f2 0x5de15c81c903ae 0x9643b0853f0879) (w 0xb040bb81bf0356 0x1154122404d809a 0x13407780e702ef 0x7262f980008377))) (q (q (w 0x5920e9c01b0572 0x2e442e81a7834e 0x26ec48684dd088a 0xdb40dd855103a6) (w 0xfa4053804d0572 0x8e41178a808173 0x24340a5885d01fe 0x3b415c84cd1376)) (q (w 0x274416b8cb5014e 0xab4026807b0c2a 0xdb41f485510602 0x26c093414b8172) (w 0x18544e882d70296 0x3b415c836d0aa2 0x1ec1f480a7009a 0x2053c0b90802)))) (q (q (q (w 0x5dc05340b98bda 0x29e02680e701de 0x134093c4550a01 0x18c0f089d08297) (w 0x178c0518505184e 0x3bc15c87d10002 0x29c2e3804d01ce 0x52c00085f10296)) (q (w 0x81c49a40a78572 0xab44e8822903c2 0x2ce20a5c063014e 0x6c0a580a3033e) (w 0xfa42fc86010112 0x178c02680e701de 0x71c55088428113 0x12bc02680ed019e))) (q (q (w 0x6c031848f0056 0x24d20a5c2b901f2 0x6c0a580a30802 0x69402480f90bea) (w 0x29c02680e701de 0x22415c80270bc6 0x324c0d388648093 0x24ac4228c4f0e8a)) (q (w 0xac053804d01da 0x23d2053c2b9004e 0x2af43cb414b840e 0x33c1ec814b0796) (w 0x29c15c8027009a 0x18c00d40498092 0x124550821680c7 0x12bc02680cf0232))))) (q (q (q (q (w 0x12615c80890056 0x9c02483cb10e9 0x13407380ef019e 0x211c2ce40498572) (w 0x124000408989d2 0x12602681270572 0x13618e85210a15 0x1a9a053c2270035)) (q (w 0x19a40228b7108be 0x116301875f157a 0x1292073c4410d49 0x49e2b285810d96) (w 0xb430584431ade 0x1d7c2378b71165a 0x9640d5402d8cd2 0x1ce4367879906fe))) (q (q (w 0x19a43af802d16e2 0xf4c0a4402d86ae 0x1b0c0168603008a 0x19a41ab87390d96) (w 0x332c6b740458ebe 0x1c1c5b88a8f0536 0x1d7c33483570e72 0x52e3cb83748293)) (q (w 0x182c016891b008a 0x139423a402d8292 0x12840ff8060808b 0x120c25b8463003a) (w 0x58200ec1df0582 0x526067826f12f6 0xb0417581ff0931 0x208c080886482ef)))) (q (q (q (w 0x20c03480b2833f 0x41407d827f10b2 0x2e640bb8ad105d6 0x404160833b0932) (w 0x216c27385128167 0x8dc00081d110be 0xb84243885d10c6 0x4043f682c10166)) (q (w 0x1acc299826f01da 0x205c27f834a8167 0x44c40e810f0216 0x2cc4fd88490582) (w 0x5cc0c881850332 0x207c08982ba8167 0x291c40f41998166 0x26a414641a78166))) (q (q (w 0x21611e833b010a 0x91c40b80c90611 0x7fc042847d075e 0x5840fc82e502ee) (w 0x7644bc40c99012 0x17c1758b990542 0x1fa40d380c90406 0x66440581790302)) (q (w 0x20fa02fc1730582 0x32641e80010212 0x2174000810910bd 0x10b42f180c902f2) (w 0x8ec15081d90456 0x149c3ea40c980ea 0x9bc431898f10ba 0x216400e852d0a3e))))))) (q (q (q (q (q (q (w 0x4140b9817910be 0x2cc08080fb0212 0x194420419980be 0xfc05d41a7835e) (w 0x69443a8425055e 0x3ec0cc81a700ea 0x3245cc810905d6 0x41408080b30582)) (q (w 0x1940b7403f80be 0x18408482e902ee 0xb040ef806f077a 0x60442c40618202) (w 0x40403080fb0fea 0x5e43f64061820a 0x40401f8061031a 0x9c42e403f80be))) (q (q (w 0x442e406190be 0x216429688630bd6 0x42408280fb10be 0x17c0808179033e) (w 0x218205dc03f0036 0x1fe2064c101148e 0x1f920b7c22d0a3e 0x5bc01387fb0a3e)) (q (w 0x5be07d81050212 0xbac1bd875d0495 0x2c5cc89250cbe 0x2474042861f0c36) (w 0x11dc2b787e51216 0x404160891f0ff6 0x13a409480fb020a 0x5bc032853304de)))) (q (q (q (w 0x2cc01f80c90302 0x17c08480bb02e6 0x243c5cc8c6c831b 0x2604116852d08f6) (w 0x19416081ad004e 0x6040b7818d0212 0x2cc01f80bb0192 0xdea0b7c05f02e6)) (q (w 0x2e6456882eb150a 0x3b4041808500d2 0x5bc42087fd10ea 0x404160810501f6) (w 0xfc05d80c90302 0xfe0b980b300be 0x44c48d885106e9 0x17c0bb847c80bf))) (q (q (w 0x2104430831706d2 0x2adc361849080bf 0x6941b1875d03b2 0x5dc175847d03fe) (w 0x392034c3690582 0x1f941e384a3004e 0x2ce1b487f5034a 0xf1c0d180f70019)) (q (w 0x1fe205dc55f0eba 0x20043fd88050172 0x1b0c0b884bf0276 0xdec27f8a7504fe) (w 0x3c405d82eb0902 0x43c08580690166 0xb042af83690226 0x65c0be818900be))))) (q (q (q (q (w 0x1a60b9803f0326 0x1cfc2c7828508b1 0xca40a2870707c6 0x6dc0aa814d0932) (w 0x3c42ad815b005e 0x170c431402f8106 0x216c00f86c302d6 0x9405a8bfb1b1a)) (q (w 0x156c050867b04fa 0x7e5cc83c710d6 0x121414282b51891 0x126451b81530e7e) (w 0x21ac32e874b003e 0x14ac1a9848d078e 0x2e64436802f0a1a 0x20c042800b067e))) (q (q (w 0x45442e885901e2 0x504030855b021a 0x5f40c4805f00d2 0xdb40b9803f032e) (w 0x20b408980648017 0x5f40c4805f0016 0x291a005c03f032e 0x7e00583690a8a)) (q (w 0xaec00f817d00c1 0x15e42c38304804b 0x8c2798153048e 0x10b424c847b011e) (w 0x4140768c47034a 0x1740b982c1004a 0x8f41aa40238016 0x2ca40a983af18ba)))) (q (q (q (w 0x3b4623842d0932 0xd22012c05d0582 0x1124298808d092e 0x1cdc19d8c5d11de) (w 0x2bf43658b9906c2 0x45c02080430bc2 0x19a409f875d004a 0x7c00581730046)) (q (w 0x16bc28185568047 0x2c243d6860b0d8a 0x10842cb4025840a 0x13bc10687350e62) (w 0x16bc20a84a90c3a 0x3c41db80ed03b2 0x940fc8b990932 0xb040118545188e))) (q (q (w 0x8e005805d02e6 0x12644d48b2905b9 0x113c02e82c1188e 0x2c0b98023018a) (w 0x6240bc880a8047 0x941b28808804b 0x8c0bc8064805f 0x12f2011c01f00c2)) (q (w 0x1d74279849f0b16 0xb046238c830932 0x214041844f00ba 0x205c0b087e9007f) (w 0x5cc1b6817d0302 0x454086855b0016 0x8c084802f004a 0x3c401f4025803e)))))) (q (q (q (q (q (w 0x9440588590282 0x156c0868115005e 0xdb400f80230212 0x207a00fc00b02e6) (w 0x8e4fd886102fa 0x246a012c1090226 0x9402e81970296 0x7c01183690a8a)) (q (w 0x7cc189402f8016 0xda42a2802f103a 0x94005805d0046 0xd844d54023803e) (w 0x2ca46858153049a 0x10b41d784f307f6 0x3b4623844f0932 0x8c08080fb0a66))) (q (q (w 0x1740b9836d0582 0x2e00f80250016 0x8e0c881851059 0x8c46881791081) (w 0x2c00f81190202 0x21241a0881e8047 0x2e00f800b0046 0x1f44c882610921)) (q (w 0x120c3ac83451732 0x6c00e807e803f 0x20da011c2f9003b 0x159413b40258e02) (w 0xf141f9402f8ac2 0x17bc259830d0242 0x1ab426284cb09f2 0xfe37886df0bfa)))) (q (q (q (w 0x6a020c75d1981 0xbcc40b405f8c2a 0x2b4638801280c3 0xe541c880e302e6) (w 0x6943ab87d9072e 0x107c3f0842b079e 0xbb43ef4065884a 0x343c3cc806500d3)) (q (w 0x109420f842b05e6 0xdcc29c816880cb 0x1f7c01d879901c6 0x343c03287410ea6) (w 0x10ac0d2856b05e6 0x196212841f0fc2 0x19443a821b00d1 0x12741a340658fc2))) (q (q (w 0x2360248914810b 0x1022047caf70055 0xc0c01540a18bca 0x2ce2b2812a815b) (w 0xcd2028c4e300a1 0x2fb401540b589ca 0x326160834c8177 0x12aa071c75d0245)) (q (w 0x17e41dc40e5890e 0x42e088802a81ef 0x11b2087c74f06a1 0x1bd41d641118716) (w 0x4862f38358822f 0x1b0c16c8289075d 0xa7c00d41238d9e 0x4ee150801a8257))))) (q (q (q (q (w 0x6a0a0c2a30035 0x76400d414583b6 0x536149801a8297 0x6a0a9c2ab0035) (w 0x184400d4155855a 0x5ae303801a82c3 0x6a0b7c6130035 0x183400d41718c16)) (q (w 0x5e6157801a82ef 0x6a0bec2150035 0x1d400d4181852e 0x1e603c801a80eb) (w 0x6a03dc07b0035 0x1ac00d406f80de 0x19e033801a80d7 0x6a0c2c1df0035))) (q (q (w 0x80400d418983fe 0x64e102801a831b 0x6a0cbc1dd0035 0x1cc00d419983c6) (w 0x67e101801a80e7 0x6a0d1c2230035 0x8a400d41a78442 0x6be10881f08037)) (q (w 0x9a206ec0dd0055 0xe642a941b78dc6 0x1963f08065072e 0x17020ddc5410e99) (w 0x1f9a0e3c48706ce 0x55400d41d3957a 0x7660c985dc83af 0xbc417a80490fbd)))) (q (q (q (w 0x139c03d840c83b7 0xbcc03687de83bb 0x205c0efc24505ee 0x1f440d2805f03ba) (w 0x2f320eec393072a 0x1020f0c05f00f2 0x1f7c3a385230a1a 0x78e03281a50092)) (q (w 0x79603d805f0819 0x1a40d8895f0271 0x1d140c780130312 0x11c443a87f5032e) (w 0x2a340f082fd0036 0x1f440e3807b0816 0x178c2f385f10f9e 0xe541cc839300ca))) (q (q (w 0x1f92034c7d9034a 0x6bc2f381dd0002 0x55403441398f9e 0x42f982ed0fbe) (w 0xfa409c899d0fca 0x1f9209cc1a50fb2 0x63e4ce83670392 0x40c27081bb10b1)) (q (w 0x40e00087e509ce 0x1f7c0c787cf0bce 0x1943ec81390092 0xe5462a87e7072e) (w 0x19209cc1a50732 0x40e1ca83970206 0x179c2f981c70f9d 0x1243ef81030bc6)))))))) (q (q (q (q (q (q (q (w 0xe5462a87e70726 0xde2081c1a50732 0x1b0c32486970d16 0x17042df840b0fbe) (w 0x17cc3e7807b05da 0x1f9c1c985e30bce 0x6941cc839518aa 0x1f92081c1030272)) (q (w 0x40c00081398212 0xd5c05741038fb2 0x63e58e82ea815f 0x1f420d7c6bd0b65) (w 0x5840e341bb8206 0x40c0e887d0838f 0x1f3c03287d910ea 0x6941c98399038e))) (q (q (w 0x1c429181dc8207 0x1f7c3a387d90206 0x1094215841f00ca 0xe640e387cf0092) (w 0x58a081c1a50726 0x17e409881e3008e 0x6cc0ee84e50742 0x21d4009807101da)) (q (w 0x1f3c081851b0a4e 0xe641c981a5038e 0x10ac20f80650fb2 0x4641fb4103884a) (w 0x16a41d481388263 0x17cc0e941398206 0x1f3c4ce87e50002 0x6941ca81030272)))) (q (q (q (w 0xb4c63c41038fb2 0xe8428d820f1006 0x26743e785f90273 0x58e032874503ba) (w 0x1f9400085f90375 0x1f6408181db02c6 0x55403481d28377 0x6ec3e782ed0fbe)) (q (w 0x1f640b187e50002 0x6940ed83950206 0x21d4098807080d3 0x107c215842500d2) (w 0x1762030c06100d3 0xe640d28669072a 0x4c63a2895c8207 0x40a0b1c1891565))) (q (q (w 0x132a081c1a502e2 0x6e400980d70a4e 0xe8417b87df00ca 0x71c3e781df0fb2) (w 0x184034881705f2 0x61c0d283930732 0x205c0d282f70fbe 0x7443e7401380d2)) (q (w 0x1940ef82f9038e 0x205c1cc8393034a 0x4c43a806100d2 0x33c2ac40658fb2) (w 0x12d421187dc80d3 0x32341e0823f0242 0x696088821c830f 0xfcc1d28225030d))))) (q (q (q (q (w 0x192027c04f187a 0x1ec0534187821a 0x71e5d582b68377 0x1cc5cc8145014d) (w 0xadc08481fc8393 0xbac0a2895e83a7 0x74c46a41db814e 0x71c03981db03a7)) (q (w 0xadc1ea85dd0da6 0x6be0d784c4838f 0x76e0a08181048d 0x160cc83b30009) (w 0x78603d805f081d 0x1aa20f1c19315d1 0x191c0aa876902c2 0x41403241eb892e))) (q (q (w 0x2b0c57d41ef9b5a 0x7bc031806483e3 0x7ce0a281a683df 0xbf20fcc0fb00c9) (w 0x61416e417982f2 0xd9c28840ef81de 0x18c03781f883ff 0x243404788408403)) (q (w 0x2102047c0cf01da 0xf84498420395c6 0x17cc1ba4205805a 0x1bc0f942079256) (w 0xb241ff80650256 0x64c36486d30daa 0xaa20f9c1e3020a 0x1b4c6ae85db02ee)))) (q (q (q (w 0x8ec12086770d9e 0x7cc0f181050326 0x133410281f386ae 0x80a103c207040b) (w 0x55448687b9095e 0x24cc2f68931023a 0x24ac02484cd0182 0x4761ba8207040a)) (q (w 0x1ec17e819903f1 0x24ac44385f111fa 0x7e62f18193033e 0x178c0fc82010035) (w 0x14b417f41f986ea 0x67c07d806505da 0x59c08e88c90326 0x7e60fc814103b6))) (q (q (w 0x80608e88c905ea 0x7fa08ec11d0101 0xf84494811d011e 0xdd2047c2011262) (w 0x804498808f0bea 0xbac01981a2811f 0x5e60358178823b 0x80620884db0815)) (q (w 0x30438085611b8d 0x1b2417881e28407 0x80c6b7832d004a 0x24cc060819d087e) (w 0x22e446489310e86 0x3cc6b742038e82 0x4240604205865a 0x81e49887431266)))))) (q (q (q (q (q (w 0x30415e82f30409 0x8141038090841b 0x24cc0608203057a 0x24c445c87431192) (w 0x42404842038e82 0x32417c8188840b 0x207c102832f0356 0x115405b42078212)) (q (w 0x2ba05bc3570582 0x322103c02d040e 0x32619781ab0312 0x1bdc10182070719) (w 0x1104233420f8e82 0x192c01287250942 0x2322012c4830e02 0x1584263421185ea))) (q (q (w 0x24c04080251ade 0x23243a389330182 0x2063a08203041e 0x12845bc867108dd) (w 0x30601d8093004a 0xbc4101c1610465 0x231416680df04ba 0x1434322856116be)) (q (w 0x24c64b8147106a 0x83e3b780c10076 0x5f60be816703b5 0x58410186a9032e) (w 0x110446280df05e2 0x1434322820f16f2 0x24c64b8147106a 0x3063b780c10076)))) (q (q (q (w 0x51e02f80730401 0x12c1f683ef0c81 0xbcc40942018b42 0x2ba107c1090407) (w 0x3ac10782158076 0x1d040408753006a 0x85e1608306841f 0x83c2418025001a)) (q (w 0x61c06080930b4e 0x2043a9803501d6 0x76c192420f8e82 0xd84178817114f2) (w 0x24c01288770cd2 0x135a10ec66908de 0x87401d8b7101ce 0x19a4237800d0c96))) (q (q (w 0x3ac0498187041e 0x1d040408753006a 0x39e01a80eb022a 0x20aa0c3c14b12bd) (w 0xbc4046420f85e6 0x67c0eb422185f2 0x8820ebc06700be 0x2040738bdf0e8a)) (q (w 0x335427883be8443 0xa6c2378a8f051e 0xadc0aa866902e2 0x19bc1df86a68447) (w 0x191c025893c844b 0x68a025c9090c62 0x6ac05742278296 0x2a3c33882f30453))))) (q (q (q (q (w 0x13c41f18225051e 0x46411182b702aa 0x111c0a38baa844b 0x18942498c030d52) (w 0x1c1c6e3414782aa 0xa3a115c2b70ac2 0x335415b822b028e 0xb7a0a3c22502aa)) (q (w 0x30c367832f0296 0x19bc2b283771806 0x19c411440c382ca 0x2f4c403849b0d4a) (w 0x554061828f0096 0xadc1f18909128a 0x17c59384f105e6 0x88c0a385e302c2))) (q (q (w 0x6240c7404b8232 0x12c48c40c38ce2 0x2f7c11087450e82 0x39c137808101ce) (w 0xc82073c0810e8a 0x8a0a3c171031a 0x356c055882905e6 0x2043a7875311a6)) (q (w 0x424055402381ce 0x39c46980231ab6 0x8e040874f0ea6 0xd407582ed003d) (w 0x4400940818046 0x14bc294800d001e 0x167c05886a08027 0x5c433681470302)))) (q (q (q (w 0x2c61ab89408157 0x7a073c21b1189 0xd1408480b105e6 0x7e011803501d6) (w 0x139410181690af5 0x32540ac815f018e 0x7c0498c9d0026 0x156c38088570506)) (q (w 0xd40758741068a 0x2de200fc0230102 0x21e41fe4035892e 0x20627282190082) (w 0x58432481410d51 0x1d1c04081fc8163 0x20600f802306e2 0x86402088790069))) (q (q (w 0x2c4128403589ca 0xdc4011874100ae 0x8c2ad8041803e 0x11ec08a8064818f) (w 0x3a416e4141906a 0x3a641a84950282 0x94411d814b15e6 0x156c1b8874100ae)) (q (w 0x204c00f88d50046 0x204c17980c71196 0x36f417140c79186 0x79c06681c10da6) (w 0x28b41fa40cd890e 0x1a441828247019a 0x11bc02a8cc90ce2 0x128c5bc87f30972))))))) (q (q (q (q (q (q (w 0x31c238848b092e 0x17c401a881305e6 0x20446288c3119a 0x8c2ad83710e82) (w 0x1d1c2224035803e 0x7c3a381fd003e 0x20611d80e880ab 0x31e4618b551195)) (q (w 0x144424b8dbd0381 0x204063804102c2 0x1d0402b82510296 0x7c011855b06e2) (w 0xf1443d40c7918a 0x296c1f780d10062 0x233c51688cb0b42 0x230c2f886f10dca))) (q (q (w 0x204c17980c68063 0xd428680550212 0x7c3a381fc806b 0x127402040558212) (w 0x7c011855b06e2 0x1cc6d98ce48083 0x20d406b810d00ca 0x28ac203869d07ae)) (q (w 0x143424e84e300be 0x156c1b88741192a 0x15c462801f0046 0x15440980230082) (w 0xd3a01ac0350212 0x8c01a82b70e8e 0xf040274035803e 0xa3a020c5a10be2)))) (q (q (q (w 0x13e301809f11da 0x76c2ec8a31146d 0x1b2c33481710156 0x24f45a380570e12) (w 0x3274334804f164e 0x246436f82b70ab6 0xd4011813f0e8e 0x13e3a0801f06e2)) (q (w 0x94c39b855b056d 0x1274304819b1466 0x8c3a08747009e 0x7c01a83710cd2) (w 0x15ac02b8272809f 0x8c027834f1b1e 0x94a01ac01f006a 0x13e33489b31466))) (q (q (w 0x15615e80b504ed 0xadc0138743122d 0x27e00f802301d6 0xd5c57487630e79) (w 0x156c61686cf006a 0x2ae3a08023013e 0xfaa063c0570045 0xdfc0d5820f0e86)) (q (w 0xd5c6e38a370256 0x11408f855b0e82 0x27c011801f0156 0x78a055c0c7006a) (w 0xd43a08dc70d9e 0x2ac011809f0ab6 0xed4234409f818e 0x152055c65503d2))))) (q (q (q (q (w 0x3c0304055808a 0x11410c800d0022 0x340324045816a 0x1a92006c011001e) (w 0x1a52007c4970c9e 0x30442f883c10e12 0xe741c280eb035a 0x19fc0048741037e)) (q (w 0xd5c1e3800d092e 0x27c011803504b6 0x208c43e88208023 0x198417581f505e6) (w 0x156c557873d0d9e 0x340f580110e82 0x96c04f8357078e 0x53a05ac0350046))) (q (q (w 0x8c05a80eb004e 0x45403040b58022 0x193c06c8cd90156 0x125c557810d01c6) (w 0x96c1ab83c7001a 0x1a943308a948157 0x206c020890f0c8e 0x6b401383c111b2)) (q (w 0x2bb405580eb056e 0x2400f8741016a 0xf1c00684970cfe 0x8c01a825b06ae) (w 0x942008c011013e 0x3ac0d68a5f0e32 0x5541538aed01c6 0x19fc00487410022)))) (q (q (q (w 0x46011809f006a 0x2a3c352864719b1 0x3240d58c110ce2 0x1d0400880b70646) (w 0xd5c1e3800d092e 0x27c011803504b6 0xffc1058dbe8023 0x1b340758b71001e)) (q (w 0x29a42a0855b0d96 0x4433481571b86 0xd5c12d83c7001a 0x27c01a80230e82) (w 0xdfc0c38490801f 0x12b2008c1550192 0x2abc39e83d50d9e 0x9e42ad835712da))) (q (q (w 0x27c33f8008803f 0x8c01a800f07d2 0x18c0378060801f 0x42417686528047) (w 0x52c24840358146 0xb0425381ee8083 0x1940c282e280c7 0x3ec0318105024a)) (q (w 0x120c160810909d6 0x27e3b5806f806a 0x27c055c2f30041 0x120c19e8040813f) (w 0xb8406280648083 0x624250819f08c6 0x120c0208b9905d6 0x27e3b5809f0582)))))) (q (q (q (q (q (w 0xda047c08f1235 0xde03e8041000e 0x428d853d1249 0x340442e407d801e) (w 0x1f447c89171216 0x404005808f016b 0x1bc22281090ca6 0x2ac01ac0a3006a)) (q (w 0x1c04241803680df 0x8617b8020806f 0x2de28d84791409 0x230c469881310aa) (w 0x3c01088d5118a 0x2102062c113006e 0x7fc18583b70116 0x24cc30f8929000e))) (q (q (w 0x24ac47e8931103e 0x3c08a80c5121a 0x27c01a806f006e 0xf040fa81f0806b) (w 0x23e4488890b05d6 0xafc05a807d06d2 0x194c005838d0146 0xb0401b8035056e)) (q (w 0xd6051809f00de 0x1b3465c8c5b09c1 0x252037c73b0e7a 0x18a04fc0010212) (w 0x7fc07d8129024a 0x14141768063890e 0xe6c1cf409f813e 0x5841b380e505ba)))) (q (q (q (w 0xf8c012800c818b 0x82063c7570126 0x31b418a409f813e 0x135403182c11732) (w 0x40407f872e819b 0x23e448881091216 0x13c2068c021013e 0x10c45bc83e30212)) (q (w 0x28b44658b6f0402 0x1c343ab80930182 0x1b7c45f80350cfe 0x23342f886530de2) (w 0x30606888c3118a 0x23342f881090ca5 0x31206bc0d11186 0x146c007800700d2))) (q (q (w 0x204c01880ab00d3 0x30446a851b01ae 0xd406888c5119a 0x4084891a806b) (w 0x2324010892b0be2 0xd601a890d11fa 0xbb4060c109069d 0x172a062c0ab006a)) (q (w 0x42401040d18792 0x7fc185814881af 0x3660078115000e 0x204a072c00710c5) (w 0x1d6401b40e98212 0x4541db81fe806f 0x187c04588cb106a 0x234c074803711aa))))) (q (q (q (q (w 0x232a074c00f119a 0xdc46a861f000e 0x233446980e90616 0x31401a809f069e) (w 0x8408488fa818b 0x31401a80271186 0x3a606b88c4818b 0x1ac409940eb818a)) (q (w 0x841e08063121e 0x244448b800f118a 0x231417680371232 0x23e4075890b006a) (w 0xeac12a411f818a 0x2842d086330cca 0x243a050c3c10c42 0xc3c18580a1000e))) (q (q (w 0xdc57a8919023e 0x1bc4075890b05da 0x244c46c8911122e 0x28c06288f9118a) (w 0x562050c035001e 0xbb406640138026 0x153c11f40c59216 0x16843978c3d0a9a)) (q (w 0xbb446c8063121e 0x40442e80c51232 0x8448585f10cfe 0x27c47c891101ae) (w 0x30401a409f8142 0xbcc2ba40c1813e 0x1c01840c5869e 0x20404585270616)))) (q (q (q (w 0x38c00782f30296 0x204c06288d5119a 0x27c462834f0182 0x25ca018c0350142) (w 0xce40d880358256 0x1182040c75b0f72 0x37c09a409f8a36 0x53404b40a1801e)) (q (w 0x25e1be82870256 0x1c04079833905cd 0x712060c3570eb6 0x20ac54b80c1036a) (w 0x574007847905e6 0x207c3ad820c818b 0x31441440cd9266 0x2d5c40540c585e6))) (q (q (w 0x44c43640eb9056 0x62c63840f38182 0x3c436882d1826 0xedc648884c823f) (w 0x61426182dd164e 0x234064807f000e 0x3cc08f4125822a 0x31609280c501d6)) (q (w 0x3042a08d7b1075 0x314484885b1826 0xc400780cd0226 0x6240d340c58212) (w 0x184559819900d6 0x1fa40868153043e 0x2024410847908c2 0x146c17981391052))))))))) (q (q (q (q (q (q (q (q (w 0x2440508115001e 0x4ac0a1406b8516 0x185c16e82fd076e 0x4340c2849f0312) (w 0x32403f8ae9000e 0x28ba075c1150582 0x146c23c8573007e 0x218442d886b0a4a)) (q (w 0x7ec007806b1016 0x2dc432403f899a 0x24ac4a189011046 0x3c08980eb007e) (w 0x13c41f180a30062 0x20aa01fc0c50212 0x12a035c75f042a 0x1ac179875f018e))) (q (q (w 0xd742b3806e8097 0x2bc0618ab2816f 0x30e3af880906ae 0x2082062c0a105e6) (w 0xd5c03740c781b2 0x1d7c0078bed0a82 0x5fc0c584de80df 0x31c0378173032a)) (q (w 0x2dc062870d03a2 0x424278804b0ebe 0x1b2025c031007e 0x19fc025881905e6) (w 0x81c018803f0212 0xfe018803f0ebe 0x154179821b1055 0xf4404404b8ec2)))) (q (q (q (w 0x15402580a105e6 0xd41c3404b8ec2 0xd63b081b90662 0xaf4037c11301d5) (w 0xc401f87610096 0x1ac05080c28097 0x11402582f300d7 0xc2022c031007e)) (q (w 0x156c0258045039a 0x4240a7403f807e 0x1ba01fc03f008b 0xfc02484f107c6) (w 0x324057404b8062 0xc401f804b0ebe 0x96c0e6806e8097 0xc4025855b007e))) (q (q (w 0x12e0d889f6807f 0x12c41f851d0561 0x8c032810110be 0xc414880fb020a) (w 0x23ec4928479001e 0x246c01f80a30002 0xfc27580a30002 0x73c01182fc80df)) (q (w 0x37c18e82d501f6 0x7e43dc851b04ea 0xac3af8155001e 0x23f2011c0010bc6) (w 0x36c1e5892b0be2 0x46c0008023105e 0xc41b6806f0cfe 0x5ec41e4023807e))))) (q (q (q (q (w 0x217407f804b163e 0x3ec082810100ca 0x11e41f98047121a 0x53c2f883c1121a) (w 0x26c407f84d0808f 0x1d7c0a788f90782 0x242c023891702aa 0x13ac01188f91222)) (q (w 0x1a52011c03f0062 0xe14095814d146e 0xf043b081bf06ae 0x23e40a782130be2) (w 0x8c0d68213004e 0xada011c03f0062 0x196400b866109ee 0x2ba400381f5123a))) (q (q (w 0x3c00082c10192 0x4492891f11f6 0x8c01f82bf0146 0x121c00840478062) (w 0x1d7c08d80010a0a 0xfc1b680470cfe 0x243a008c0310046 0x2ba400381f51412)) (q (w 0x244448582c10192 0x8c01f801111f2 0x11cc62540118062 0xc608480aa8047) (w 0x18c42df819911ad 0x146c401850b0736 0xfc16883ca807f 0x18ac15b80ab001e)))) (q (q (q (w 0x10e446388c90bc6 0xc4176834f0ca6 0x5f428b403f9106 0xf1c2aa80710746) (w 0x1d740588b9904a2 0xc640454047893a 0x1c600e894e80df 0x942d382170019)) (q (w 0x120c049875702a2 0x2a7c62b81d4804b 0x52c09d82fd130e 0x15043c88c830492) (w 0x1fcc03c805b130a 0x23543b5851b08c2 0xfa4007867f003a 0x21540bf82c1117e))) (q (q (w 0x77a051c8c90226 0xeec205810d00e6 0x1e8c1cd87db0242 0x11c421b854b07ca) (w 0x1a45c6805b1196 0x234c02f802511aa 0x204c0bf850f0146 0x45408988550212)) (q (w 0x35c45f88cd1192 0x441f4800f03f6 0x18d202dc001007e 0x33c0984069874e) (w 0x2ae04a86528147 0x31a02dc00100b6 0x27d414a40b78212 0x21ec43e83bb0cc2)))))) (q (q (q (q (q (w 0xb0401c82eb03ea 0x156c05b81091046 0xdac33e8bfa816f 0x6242ad816f0a86) (w 0x42061c2c105d6 0x16c33f801d016e 0xcc17e40b7807e 0x1cc0b780070186)) (q (w 0x4540868065030a 0x363458b84988187 0xedc23d838105ba 0x3c03740c58582) (w 0x2de17b80b680df 0x30e429386b90ccd 0x232c0c280c5106a 0x434061881303ba))) (q (q (w 0x156c1f48109022a 0x7405b88d50cfe 0x4402d803f0cfe 0x44012801c816f) (w 0x42441440c7807e 0x100c0bc81c281af 0x17c51584070b5e 0x4340a580b1093a)) (q (w 0x14408a811301c6 0x42424e875d192a 0x31c271855b01ae 0x31206bc011007e) (w 0x45408681dd030a 0x234c4a7806f1096 0x32062c55b07d2 0x138c298852b08a6)))) (q (q (q (w 0x3662ad875d192a 0x70c0a5817903b9 0x45408980e3021a 0x1463ae805101b2) (w 0x35c08c80c500be 0x441f480b7018e 0x158a02dc05b007e 0x62424c40b78366)) (q (w 0x5bc1b38007023a 0x16c05540c58582 0x424311405b8002 0x42401440ab80b6) (w 0xbdc47340298156 0x31e17b80288157 0x35e28d8a590899 0x1c0ff830b019e))) (q (q (w 0x36646488d50c56 0xa40558025018e 0x1b7c01f8011001e 0x30c193402580b6) (w 0xa408480508053 0x16c2f1803f07d2 0x2492012c0250022 0xa604d83f90bda)) (q (w 0xbea028c0c5064d 0xc640078a350736 0xadc02887a10a4e 0x4419383670052) (w 0x9402d85e3007e 0x2ae2f3891c80a3 0x614216818105f9 0x1ec08280fb00ca))))) (q (q (q (q (w 0x178c01f80110042 0x2aa032c05100b6 0x2ae04d83f902a2 0x252061c0630041) (w 0x3c08082370712 0x30c443822f0042 0x4402880650156 0x146012805b007e)) (q (w 0x3c028843901b1 0x9402d86df007e 0x2494023891c80a3 0x9c0d685ed0bce) (w 0x4402d802500a2 0x442023c0e9004b 0x2c1421a8c85002a 0x40448c80ff045a))) (q (q (w 0x168408b800b0912 0x3c0768063121e 0x231401f801107d2 0x245c2f6890b1226) (w 0x11c012890d1222 0x14601288c50042 0x84274807b016d 0x231401f801100a2)) (q (w 0xfc0314051804a 0x1960c884ec80b7 0x1e3c0d280150459 0x45c0b680650f46) (w 0x16c58d890f0b42 0xfa4007890d0322 0x244c462803f0022 0x17b4023890b11b2)))) (q (q (q (w 0x14441e8911122e 0x614116405b804a 0xba401981a680cb 0x1ce42c1873e8067) (w 0xbac0fa85cd0cc2 0x3bc27a829d0066 0x194082822d0a02 0xb04031890f0b42)) (q (w 0x4403d805b09d2 0x245c2f686f1007e 0x8402880251222 0x34f2019c025118a) (w 0x242c48680ff045e 0x13a406981e080a3 0x1304028849d0eba 0x10b409182e30656))) (q (q (w 0x6040ed850101de 0x19417e8105045a 0x1ec160800b0202 0x11c01288c5007e) (w 0x84008803300be 0x6a012c025118a 0x105c39c814d0502 0xce3ad87010d82)) (q (w 0xfe436817f1055 0x20ac405809f0fd1 0xaf42b6800c808f 0x1463ad870103da) (w 0x16e49580b91235 0x109c0cb81670875 0x17342e585bf03ea 0x8c41a182b30c62))))))) (q (q (q (q (q (q (w 0xe6c35c86bd0962 0x132c22683110636 0x3c378851b01ae 0x198c06840638dbe) (w 0x18dc45486b70eda 0x200c314850b0e2a 0x54c20c40658a36 0x11fc0d08096813f)) (q (w 0xc2c04f87e9008e 0x18c06a80e100ca 0x208c41586f10a36 0x1b7c04e800f0f6a) (w 0x7ec17985a906ae 0x6a023c051099a 0x54c03c809f02c6 0xfa4023809080a3))) (q (q (w 0x712023c16f0212 0x2d5c54b803300f2 0x20aa032c16f0212 0xbcc03cc8090142) (w 0x94084804700ca 0xbcc31140478022 0x142a023c109008e 0x146c3198b53059e)) (q (w 0xbcc00788211056 0x19604880c1064e 0x1d6c609871318e1 0xbcc007880900f2) (w 0x210405080cc80f3 0x11c084806500f2 0x9400883e9013a 0x11e012801101ea)))) (q (q (q (w 0xadc00280cf00c5 0x3ec082803300c2 0x27402d881500f6 0x247c49083e9004a) (w 0x440b780470002 0x18e02380010522 0x82454b854104d9 0x19600780811826)) (q (w 0x142c35c82d30989 0xf443ff8633153e 0x20600086df001e 0xadc060806500f1) (w 0x4031891d0102 0x9404e804700b6 0x168a031c01107d2 0x161d980050252))) (q (q (w 0x1ec07d81050fce 0x194056862280cb 0x17b41938029123e 0x27402d80630bc6) (w 0x11c00883e9004a 0x18e01382128053 0xa601280470052 0x261418f8c1b035d)) (q (w 0x202c0a4863302f6 0x1ed404688211012 0x33c02486df001e 0x30cc39f4047845e) (w 0xfc3788a670a82 0x3c4a2893d109a 0x14643d98c90807f 0x210c0ba80230a1e))))) (q (q (q (q (w 0x1132011c00f01ca 0x11c01f8023133e 0x441f4800f045e 0x13340fd80250092) (w 0x199432c4023819e 0x149c045831f036e 0x24cc49488410de2 0x3c4011892b103e)) (q (w 0x7d405e82dd0d86 0x1c00a818508c6 0x7403f81fb05d6 0x115416080c90226) (w 0xfa404e800f06ae 0x9401480490022 0x7400f4023899a 0x440118761006a))) (q (q (w 0x1a00fc0250052 0x9401480078192 0x4dc127850a8047 0xf443198a9f18ae) (w 0x199433184f7056e 0xbac0fa887d0cc2 0x168403483570582 0x248448f881d123a)) (q (w 0x8c193800111ba 0x12400f806300b6 0x27400786df0052 0x7e00883e9004a) (w 0x4040a74023808a 0x8c485810f10ba 0xfa404e80510ff2 0xd5c00f890d0022)))) (q (q (q (w 0x140304023804a 0x3ec08281090066 0x7c0a7816f00f6 0x2df2002c011004a) (w 0x101408787f902a6 0x404025890b10ba 0x27401181090362 0x4403d890d07d2)) (q (w 0x7c07d810500c2 0xf340e54023804a 0x150413184d109a6 0xa6378800f1826) (w 0xa448c86330099 0x244c00781091216 0x18400a8023107a 0x9404e80fb020a))) (q (q (w 0x243c488801107d2 0x53c00f890d000a 0x8d41f34015803e 0x13a40df81050112) (w 0xf43b0807b00aa 0x39c0a7825b010a 0x7c1b68005002a 0x5b2002c011004a)) (q (w 0xb7408883b10316 0x31ec13881cf0032 0x13dc48c8633160a 0x3c43e86610cc6) (w 0x1154024881b1226 0xb0457481f51636 0xb9a00ac90f0b42 0x4ac51b8c830aba)))))) (q (q (q (q (q (w 0x54486876106fe 0x3240038ae90312 0x244400283570582 0x441f4809d003e) (w 0x4240354005804a 0x2f4409681e4800f 0x17c03d80fb05fa 0x1d7c1ab838503ae)) (q (w 0x2c4601401582aa 0x2ec5c6854108e2 0x54235881f0ebe 0x46c1f382b70002) (w 0x19fc1b6800f000e 0x440eb805f19aa 0xe140b980af0076 0x140aa875f06ae))) (q (q (w 0xfa400482f3004a 0x94002867f0022 0x4241f38014800f 0x1c0eb82f31036) (w 0x4402f815519aa 0x1e01280050ebe 0x1c1f4867f00d9 0x160088025000a)) (q (w 0x230c46985fd0ca5 0x2601882ed000f 0x1a3a008c2ed069d 0x6ec00d82571732) (w 0x560c9817700f6 0x2417680991026 0xf741cb4009800a 0xf5414c841b0976)))) (q (q (q (w 0x369a00cc4e30f16 0x14004801f94f2 0x8742378b788047 0x19fc46a8bc70126) (w 0x232c2fc81390cd2 0xbb446188c90046 0x8e0028009001e 0x8c23282ed14f1)) (q (w 0x8e00280090cd2 0x230c2fc801f1195 0x540568812803f 0x194c464801f118e) (w 0x14004802305da 0x160424b800c803f 0x156c64e86cb009e 0x44011c13f0eba))) (q (q (w 0x140048171003e 0x674133813c8013 0x1b3c163820f0eb6 0x64c0f181091ba2) (w 0x46004800506ae 0x206441489651041 0x68a00fc16b05e6 0x19dc1ff812b028a)) (q (w 0x1b4c081801f0b8a 0x4340848dd11206 0xd5c0c981e3022a 0x8140088009000a) (w 0x78c36981d88023 0x440bb83d5003f 0xffa008c009000a 0x374448186d304ce))))) (q (q (q (q (w 0xd5c0c981e317ba 0x2400282b70eb6 0x18cc07b40258022 0x5ac000891d11f6) (w 0x10c00140298bc6 0x78c3698193003e 0x178c01482648007 0xe00480050006)) (q (w 0xffc039812b0035 0x17141ec86770206 0x374448186d30592 0xd5c0c981e3003e) (w 0x1428d800302ee 0x21a40ec40038012 0x78c00086d30bc6 0x2400280031236))) (q (q (w 0x32001c0250022 0x19a43af846f024e 0x1be42a084a48023 0xadc28d87110ae2) (w 0x1dc423886310022 0xb414d86a1151e 0x5543af866902e2 0x1b7c002800f0006)) (q (w 0x1b3c55740038012 0x24001806303c6 0x5dc00c4003800a 0x1d5423d822e8013) (w 0x235449989091732 0x7403f82eb04de 0x1c400282c10326 0xc00e40118006)))) (q (q (q (w 0x640c981c68033 0x46002801102ee 0x10cc2238ccf05b9 0xd9c24385bd0b82) (w 0x232a00cc5a502d6 0x6e01088c312ca 0x76464806f1081 0x6c469806f1095)) (q (w 0x2e6401c847b003a 0x43408a82eb0206 0x424160819300ba 0x460088003000a) (w 0x1704318839b00a5 0x16941b384870b7a 0x724081401b801e 0x64c086811505d6))) (q (q (w 0x1400881770582 0x47424840118006 0x176c08186c5030a 0xb040c9810d022a) (w 0x14008866902e2 0x5ac00d40118006 0x1045cc82ea8037 0x4ba00ec2c10326)) (q (w 0x1f200fc0110056 0x1c02e800b1672 0xb74033869a800f 0xda40a5811d014e) (w 0x64c00a82eb1732 0x7da00ac1770582 0x9628d86330146 0x1400f8015000d)))))))) (q (q (q (q (q (w 0x82003c0110006 0x1c014c8c9011e 0xe2459b40078022 0xb600780010202) (w 0x24741d085f907c9 0x6c007802d11f6 0x6e00280030a36 0x10c362869b05b1)) (q (w 0x2f6c2ed8b9906d2 0x6c160819305d6 0x140b886690006 0x440018005002a) (w 0x230a003c01f000e 0x17400a88cb03a2 0xc002801f000e 0x1e00880290022))) (q (q (w 0x1c008c2c103c5 0x4a003c0050006 0x156c3ac848309f6 0xc00381d30027) (w 0x2400c401b800a 0x1400180070026 0x210c00b884a8027 0x11ec02c806f1076)) (q (w 0xbac0818b990072 0x64c08681150212 0x4c004800f0582 0x6c00280070006) (w 0x4e04a834e8013 0x2600380270012 0x5c401180270025 0x4400380050012)))) (q (q (q (w 0x220c001c0050006 0x1c08481f2800f 0x1e001814f000a 0x261b6800301d1) (w 0x1c00480111189 0x72004c003000a 0x2d2009c005000e 0x2cec46283690016)) (q (w 0x17400a801105d6 0x1c00282c10326 0x4c48c8009121a 0x4240de40098006) (w 0x69c03a80208017 0x23e441c87f90276 0x2e640a5800b002a 0xbac48c890f118a))) (q (q (w 0xdc0c9805d0022 0x245c00380050582 0x89a001c0090006 0xbac1b08b9903b6) (w 0xc0b882c10326 0xbc4001c005000e 0x3144618800c800b 0xf5427380fd0166)) (q (w 0x2617a8002800f 0x1400482f90151 0x207a005c1090006 0x41c052400d85f2) (w 0x121c18584628023 0x940fa8821179e 0xb0401c807f15d2 0x17fc00782f91046))))) (q (q (q (w 0x2022009c3830a36 0x202c410817b09fe 0xb04089807f004a 0x240848012802b) (w 0x4e00180050016 0x230c23880770021 0x1fcc04385730ae2 0x2ebc0bd8183106a)) (q (w 0x150428d800f0092 0xbe400a401182e6 0x159c0178d3d0022 0x2400985410aca) (w 0x2c28d8003000a 0x230c00387f28023 0xbd42bb847908fe 0xc002800f0092))) (q (q (w 0x1e008800b0a36 0x1c02e80251041 0xbe4002800b0022 0x110405240078006) (w 0x20c05f83fb0a6e 0x20243f48b6102b6 0x5ec0c1837d093e 0xd5c12c880b0356)) (q (w 0xb04089845500fe 0xc17a82f91026 0x14003810902e6 0x1e008800b0e1a) (w 0x1400680490421 0xc02b80070006 0x2e0018243000f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6980034645),(1,40),(2,53),(3,131955824664661),(4,65),(5,131955825311829),(7,129),(21,8322211925),(36,12953264180),(43,1843241),(46,15504023604),(54,106110388863028),(77,16979255381),(84,684615317376630808),(101,10201235497),(110,174244844943475722500767938027985362812997),(124,62128246136873),(133,4722870936061528940616),(141,117655261069376),(178,132504104468532),(212,896281203341713490),(230,132506050895924),(259,9445818456409219014752),(294,76171551048213166906933438),(338,963854438668697652),(365,131951596797993),(455,522470888928092228),(1205,132506722296001),(1374,132506655170758),(1413,131956697014313),(1509,1085494519158989001),(1698,1004391235979059292)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2080702 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0xc005804905b5 0x2072003c007000a 0xbd407c82a505f2 0x2e0018007000a) (w 0x17cc585805d1285 0x1c00589250002 0xa003c003000a 0xbd4462400b80ae)) (q (w 0x1400380030092 0x1e00380030196 0xc17c81090151 0x1c33f802b0236) (w 0x2f2c461400d85e2 0x592008c96b1196 0x42440981cd1a8a 0x146c003800305f2))) (q (q (w 0x340014005800a 0x3400288c8801b 0x1410340138012 0x3400380130ebe) (w 0xbd408d40058012 0x1c33f8003000a 0x600180570002 0x1646682f100d9)) (q (w 0x178c003867f0022 0xc2fd86010be6 0x18042f98004801b 0x16003867f0006) (w 0x151c12686f901b9 0x2af41dd84cf0a82 0x2324465851b071e 0x12bc01585e312d6)))) (q (q (w 0x15240d440118136 0x23244658855157a 0x42c008896b06d2 0x18042f186df001e) (w 0x12bc37980030bf6 0x1c33f800d0236 0x2c0008009000a 0xbe4024881a8003)) (w 0x400488c505e2 0x6 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h44 h60 h75 h81 h91 h106 h127 h188
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2080702 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3911,(R u1 Z3 1),(R u1 Z3 1)⟩,Z969,Z1855,(R u60 Z2667 60)⟩,⟨⟨(R Z272 u5 5),Z4003,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1168 85),Z2033,Z2862⟩,⟨⟨(R u91 (R u75 Z544 75) 91),Z4107,(R u91 (R u75 Z544 75) 91),(R u91 (R u75 Z544 75) 91)⟩,(R u85 Z1481 85),(R u101 Z2310 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨Z785,(R Z1655 u92 92),Z2470,Z3415⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3932,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1036 u92 92),(R u101 Z1891 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z336,Z4030,Z336,Z336⟩,Z1220,Z2056,Z2907⟩,⟨⟨(R u28 Z582 28),Z4127,(R u28 Z582 28),(R u28 Z582 28)⟩,Z1521,Z2345,Z3201⟩,⟨Z806,Z1726,(R u57 Z2490 57),Z3559⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3952,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u85 Z1066 85),(R u101 Z1933 101),Z2777⟩,⟨⟨(R u1 Z414 1),Z4066,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u121 (R u91 Z1265 91) 121),Z2135,(R (R u57 Z2929 57) u185 185)⟩,⟨⟨(R Z665 u69 69),Z4149,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1546,Z2382,Z3264⟩,⟨Z823,Z1773,Z2591,Z3663⟩⟩,⟨⟨⟨Z174,Z3972,Z174,Z174⟩,(R u85 Z1109 85),(R u101 Z1986 101),Z2806⟩,⟨⟨Z479,Z4085,Z479,Z479⟩,(R Z1337 u92 92),(R Z2217 u123 123),(R u60 (R u57 Z2950 57) 60)⟩,⟨Z739,(R u127 (R u91 Z1592 91) 127),(R u127 Z2420 127),(R u127 Z3300 127)⟩,⟨Z924,Z1813,(R Z2646 u123 123),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3918,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z979 91),Z1866,Z2679⟩,⟨⟨Z291,Z4017,Z291,Z291⟩,Z1188,Z2044,(R Z2885 u184 184)⟩,⟨⟨(R u91 (R u75 Z548 75) 91),Z4112,(R u91 (R u75 Z548 75) 91),(R u91 (R u75 Z548 75) 91)⟩,Z1496,(R u101 Z2320 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨Z789,Z1659,Z2474,Z3475⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3936,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1040 u92 92),(R u101 Z1896 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z374 u136 136),Z4037,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1224,Z2060,Z2911⟩,⟨⟨(R u75 Z595 75),Z4133,(R u75 Z595 75),(R u75 Z595 75)⟩,Z1532,Z2358,Z3207⟩,⟨Z810,Z1732,Z2541,Z3603⟩⟩,⟨⟨⟨Z146,Z3956,Z146,Z146⟩,Z1076,(R u101 Z1938 101),Z2792⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4070,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,(R u121 (R u91 Z1277 91) 121),(R Z2142 u170 170),(R u121 Z2934 121)⟩,⟨⟨Z678,Z4155,Z678,Z678⟩,Z1553,Z2389,Z3278⟩,⟨(R u21 (R u1 Z842 1) 21),Z1784,Z2606,Z3689⟩⟩,⟨⟨⟨Z178,Z3976,Z178,Z178⟩,Z1128,(R u101 Z1997 101),(R u127 Z2837 127)⟩,⟨⟨Z491,Z4091,Z491,Z491⟩,(R u91 (R u75 Z1384 75) 91),Z2267,(R u57 Z2956 57)⟩,⟨(R u75 Z751 75),(R u127 (R u91 Z1598 91) 127),Z2430,Z3310⟩,⟨Z928,Z1818,Z2650,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3923,(R u65 Z32 65),(R u65 Z32 65)⟩,Z989,Z1870,Z2686⟩,⟨⟨(R Z297 u69 69),Z4022,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1202,Z2048,Z2891⟩,⟨⟨(R u75 Z556 75),(R Z4117 u106 106),(R u75 Z556 75),(R u75 Z556 75)⟩,Z1507,Z2332,(R Z3179 u190 190)⟩,⟨Z793,(R u37 (R u1 Z1678 1) 37),Z2481,Z3496⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3943,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1050 21),Z1905,Z2753⟩,⟨⟨Z398,Z4041,Z398,Z398⟩,Z1228,(R u57 Z2070 57),(R u57 Z2919 57)⟩,⟨⟨(R Z617 u92 92),Z4137,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1538,Z2370,(R u127 Z3246 127)⟩,⟨Z815,Z1751,(R Z2562 u178 178),Z3633⟩⟩,⟨⟨⟨Z152,Z3963,Z152,Z152⟩,(R u21 Z1083 21),Z1957,Z2796⟩,⟨⟨Z463,Z4074,Z463,Z463⟩,(R u28 Z1300 28),(R (R (R Z2192 u11 11) u44 44) u171 171),(R u121 Z2942 121)⟩,⟨Z710,(R u127 Z1583 127),(R Z2406 u63 63),(R u60 Z3282 60)⟩,⟨Z898,Z1796,(R Z2619 u179 179),Z3769⟩⟩,⟨⟨⟨Z182,Z3983,Z182,Z182⟩,(R u21 Z1142 21),Z2011,(R u127 Z2841 127)⟩,⟨⟨Z502,Z4095,Z502,Z502⟩,(R u60 (R u28 Z1409 28) 60),(R (R Z2275 u106 106) u124 124),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z774,Z1634,(R (R Z2456 u44 44) u176 176),Z3321⟩,⟨(R Z933 u81 81),(R (R Z1842 u44 44) u164 164),(R u60 Z2655 60),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3928,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1019,(R u37 Z1882 37),(R Z2695 u124 124)⟩,⟨⟨Z309,Z4026,Z309,Z309⟩,Z1216,Z2052,Z2900⟩,⟨⟨Z565,(R Z4122 u106 106),Z565,Z565⟩,Z1516,Z2340,(R Z3183 u190 190)⟩,⟨Z797,(R u101 (R u65 Z1704 65) 101),Z2485,Z3506⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3948,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1910 37),Z2768⟩,⟨⟨Z403,Z4045,Z403,Z403⟩,Z1232,(R u121 Z2102 121),(R u57 Z2924 57)⟩,⟨⟨Z647,Z4143,Z647,Z647⟩,Z1542,(R Z2377 u106 106),(R u127 (R Z3259 u123 123) 127)⟩,⟨Z819,(R Z1763 u106 106),Z2574,Z3644⟩⟩,⟨⟨⟨Z161,Z3968,Z161,Z161⟩,(R u85 Z1104 85),(R u37 Z1969 37),Z2801⟩,⟨⟨Z474,(R Z4081 u106 106),Z474,Z474⟩,Z1332,(R u75 Z2200 75),Z2946⟩,⟨Z721,Z1587,Z2413,(R u127 Z3293 127)⟩,⟨Z920,Z1801,(R Z2641 u123 123),Z3823⟩⟩,⟨⟨⟨Z186,(R Z3995 u106 106),Z186,Z186⟩,(R u85 Z1158 85),Z2028,Z2851⟩,⟨⟨(R u75 Z539 75),(R Z4103 u106 106),(R u75 Z539 75),(R u75 Z539 75)⟩,(R u60 (R u28 Z1414 28) 60),(R u37 Z2287 37),Z3105⟩,⟨Z780,Z1646,Z2462,Z3328⟩,⟨Z943,Z1848,(R u60 Z2661 60),(R Z3907 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3913,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u91 Z970 91),Z1857,Z2674⟩,⟨⟨Z284,Z4006,Z284,Z284⟩,(R u85 Z1170 85),Z2034,(R Z2880 u184 184)⟩,⟨⟨(R u75 Z545 75),Z4108,(R u75 Z545 75),(R u75 Z545 75)⟩,(R u85 Z1482 85),(R u101 Z2311 101),(R u121 Z3137 121)⟩,⟨Z786,Z1656,Z2471,Z3418⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3933,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1037 u92 92),(R u101 Z1892 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z349 u69 69),Z4032,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1221,Z2057,Z2908⟩,⟨⟨(R (R (R Z587 u11 11) u44 44) u140 140),Z4128,(R (R (R Z587 u11 11) u44 44) u140 140),(R (R (R Z587 u11 11) u44 44) u140 140)⟩,Z1527,Z2346,Z3204⟩,⟨Z807,Z1727,Z2511,Z3560⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3953,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u85 Z1068 85),(R u101 Z1934 101),Z2778⟩,⟨⟨(R (R Z429 u11 11) u137 137),Z4067,(R (R Z429 u11 11) u137 137),(R (R Z429 u11 11) u137 137)⟩,(R u121 Z1268 121),(R (R Z2138 u44 44) u170 170),(R u121 Z2931 121)⟩,⟨⟨(R Z666 u69 69),Z4150,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1547,Z2383,(R u60 Z3275 60)⟩,⟨Z824,Z1774,Z2592,Z3665⟩⟩,⟨⟨⟨Z175,Z3973,Z175,Z175⟩,(R u85 Z1110 85),(R u101 Z1987 101),Z2812⟩,⟨⟨Z480,Z4086,Z480,Z480⟩,(R Z1338 u92 92),Z2254,(R u57 Z2951 57)⟩,⟨(R (R Z745 u11 11) u143 143),(R u127 Z1595 127),(R u127 Z2424 127),Z3304⟩,⟨Z925,Z1814,Z2647,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3919,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z980 91),Z1867,Z2680⟩,⟨⟨Z292,Z4019,Z292,Z292⟩,Z1189,Z2045,Z2888⟩,⟨⟨(R u91 (R u75 Z550 75) 91),(R Z4114 u106 106),(R u91 (R u75 Z550 75) 91),(R u91 (R u75 Z550 75) 91)⟩,Z1500,Z2325,(R u121 Z3150 121)⟩,⟨Z790,(R u37 (R u1 Z1666 1) 37),Z2475,Z3491⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3938,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1041 u92 92),(R u101 Z1898 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z376 u136 136),Z4038,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1225,Z2061,(R u57 Z2915 57)⟩,⟨⟨(R u75 Z596 75),Z4134,(R u75 Z596 75),(R u75 Z596 75)⟩,Z1533,Z2359,Z3208⟩,⟨Z811,Z1734,Z2547,Z3604⟩⟩,⟨⟨⟨Z147,Z3957,Z147,Z147⟩,(R u21 Z1078 21),(R u101 Z1939 101),Z2793⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4071,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R u121 Z1280 121),(R (R Z2143 u44 44) u170 170),(R u121 Z2939 121)⟩,⟨⟨Z683,Z4158,Z683,Z683⟩,Z1561,Z2391,Z3279⟩,⟨(R u21 (R u1 Z847 1) 21),Z1785,(R Z2615 u179 179),Z3690⟩⟩,⟨⟨⟨Z179,Z3977,Z179,Z179⟩,Z1129,(R u101 Z1998 101),Z2838⟩,⟨⟨Z496,Z4092,Z496,Z496⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),(R (R Z2270 u106 106) u124 124),(R u121 Z2977 121)⟩,⟨(R u75 Z757 75),(R u127 Z1599 127),Z2435,(R Z3316 u124 124)⟩,⟨Z929,Z1819,Z2651,Z3896⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3925,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z1012 u148 148),(R u37 Z1875 37),Z2689⟩,⟨⟨(R Z298 u69 69),(R Z4023 u106 106),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1213,Z2049,Z2892⟩,⟨⟨(R u91 (R u75 Z557 75) 91),(R Z4118 u106 106),(R u91 (R u75 Z557 75) 91),(R u91 (R u75 Z557 75) 91)⟩,Z1510,Z2333,(R Z3180 u190 190)⟩,⟨Z794,(R u101 (R u65 Z1692 65) 101),Z2482,Z3501⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3944,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1052 21),(R u37 Z1906 37),Z2764⟩,⟨⟨Z400,Z4042,Z400,Z400⟩,Z1229,(R u57 Z2074 57),(R u57 Z2921 57)⟩,⟨⟨Z621,Z4139,Z621,Z621⟩,Z1539,Z2371,(R u127 Z3247 127)⟩,⟨Z816,Z1754,(R Z2563 u178 178),Z3635⟩⟩,⟨⟨⟨Z156,Z3964,Z156,Z156⟩,(R u21 Z1084 21),(R u37 Z1959 37),Z2797⟩,⟨⟨Z466,Z4075,Z466,Z466⟩,Z1305,(R (R (R Z2193 u11 11) u44 44) u171 171),(R u121 Z2943 121)⟩,⟨Z718,(R u91 Z1584 91),Z2409,(R u60 Z3283 60)⟩,⟨Z901,Z1797,Z2627,Z3810⟩⟩,⟨⟨⟨Z183,Z3987,Z183,Z183⟩,(R u21 Z1144 21),Z2019,Z2842⟩,⟨⟨(R Z507 u106 106),Z4096,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u60 (R u28 Z1410 28) 60),Z2276,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z777,Z1635,(R (R Z2458 u44 44) u176 176),Z3322⟩,⟨(R Z934 u81 81),(R (R Z1843 u44 44) u164 164),(R u60 Z2656 60),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z3929 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1021,(R u37 (R Z1888 u5 5) 37),(R Z2697 u124 124)⟩,⟨⟨(R Z326 u5 5),Z4027,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1217,Z2053,Z2901⟩,⟨⟨Z576,Z4124,Z576,Z576⟩,Z1518,Z2341,(R Z3184 u190 190)⟩,⟨Z798,Z1712,Z2486,Z3517⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3949,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1060 85),(R u37 Z1911 37),Z2770⟩,⟨⟨Z404,Z4046,Z404,Z404⟩,Z1235,(R u121 Z2106 121),(R u57 Z2925 57)⟩,⟨⟨Z648,Z4144,Z648,Z648⟩,Z1543,(R Z2378 u106 106),(R u127 (R Z3260 u123 123) 127)⟩,⟨Z820,Z1765,Z2588,Z3645⟩⟩,⟨⟨⟨Z165,Z3969,Z165,Z165⟩,(R u85 Z1106 85),(R u37 Z1970 37),Z2802⟩,⟨⟨Z475,(R Z4082 u106 106),Z475,Z475⟩,Z1334,Z2201,(R u60 (R u57 Z2947 57) 60)⟩,⟨Z723,(R u127 Z1588 127),(R u127 Z2414 127),(R u127 Z3294 127)⟩,⟨Z921,Z1808,(R Z2642 u123 123),Z3824⟩⟩,⟨⟨⟨Z187,Z3997,Z187,Z187⟩,(R u85 Z1159 85),Z2029,(R u127 Z2852 127)⟩,⟨⟨(R u91 (R u75 Z541 75) 91),Z4104,(R u91 (R u75 Z541 75) 91),(R u91 (R u75 Z541 75) 91)⟩,(R u21 Z1456 21),(R u37 Z2290 37),(R u57 Z3111 57)⟩,⟨Z781,Z1647,Z2465,Z3353⟩,⟨(R Z957 u27 27),Z1849,(R u60 Z2662 60),Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3914,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u91 Z971 91),Z1861,Z2676⟩,⟨⟨Z287,Z4009,Z287,Z287⟩,(R u85 Z1171 85),Z2042,(R Z2881 u184 184)⟩,⟨⟨(R u91 (R u75 Z546 75) 91),Z4109,(R u91 (R u75 Z546 75) 91),(R u91 (R u75 Z546 75) 91)⟩,(R u85 Z1487 85),(R u101 Z2313 101),(R u121 Z3138 121)⟩,⟨Z787,(R Z1657 u92 92),Z2472,Z3420⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3934,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1038,(R u101 Z1894 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z352 u69 69),Z4035,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1222,Z2058,Z2909⟩,⟨⟨(R u75 Z592 75),Z4129,(R u75 Z592 75),(R u75 Z592 75)⟩,Z1529,Z2347,Z3205⟩,⟨Z808,Z1728,(R u121 Z2516 121),Z3598⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3954,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1073 85),(R u101 Z1936 101),Z2790⟩,⟨⟨(R u75 (R u65 Z434 65) 75),(R Z4068 u106 106),(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,(R u121 Z1271 121),(R (R Z2140 u44 44) u170 170),(R u121 Z2932 121)⟩,⟨⟨(R Z670 u69 69),Z4152,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1550,Z2386,(R u60 Z3276 60)⟩,⟨Z825,Z1775,Z2593,Z3668⟩⟩,⟨⟨⟨Z176,Z3974,Z176,Z176⟩,(R u85 Z1111 85),(R u101 Z1995 101),Z2813⟩,⟨⟨Z486,Z4088,Z486,Z486⟩,Z1339,Z2256,(R u57 Z2952 57)⟩,⟨(R (R Z747 u11 11) u143 143),(R u91 Z1596 91),(R u127 Z2425 127),Z3305⟩,⟨Z926,Z1815,Z2648,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3920,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u91 Z982 91),Z1868,Z2683⟩,⟨⟨Z293,Z4020,Z293,Z293⟩,Z1192,Z2046,Z2889⟩,⟨⟨(R u91 (R u75 Z554 75) 91),(R Z4115 u106 106),(R u91 (R u75 Z554 75) 91),(R u91 (R u75 Z554 75) 91)⟩,Z1503,Z2329,Z3158⟩,⟨Z791,(R u37 (R u1 Z1672 1) 37),Z2476,Z3493⟩⟩,⟨⟨⟨Z87,Z3940,Z87,Z87⟩,(R u21 Z1044 21),(R u101 Z1901 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z389,(R Z4039 u106 106),Z389,Z389⟩,Z1226,Z2064,(R u57 Z2916 57)⟩,⟨⟨(R u75 Z598 75),Z4135,(R u75 Z598 75),(R u75 Z598 75)⟩,Z1536,Z2365,Z3209⟩,⟨Z813,Z1735,Z2553,Z3613⟩⟩,⟨⟨⟨Z148,Z3959,Z148,Z148⟩,(R u21 Z1080 21),(R u101 Z1940 101),Z2794⟩,⟨⟨(R u65 Z450 65),Z4072,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1288,Z2170,(R u121 Z2940 121)⟩,⟨⟨Z698,Z4159,Z698,Z698⟩,(R u91 Z1580 91),Z2395,Z3280⟩,⟨(R u21 (R u1 Z849 1) 21),Z1787,(R Z2616 u179 179),Z3752⟩⟩,⟨⟨⟨Z180,Z3979,Z180,Z180⟩,(R u21 Z1130 21),(R u101 Z2000 101),Z2839⟩,⟨⟨Z497,Z4093,Z497,Z497⟩,(R u60 (R u28 Z1407 28) 60),(R (R Z2272 u106 106) u124 124),(R u121 Z2979 121)⟩,⟨(R u75 Z761 75),Z1606,Z2437,Z3317⟩,⟨(R Z930 u81 81),Z1822,(R u60 Z2652 60),Z3897⟩⟩⟩,⟨⟨⟨⟨Z35,Z3926,Z35,Z35⟩,Z1016,(R u37 Z1879 37),Z2692⟩,⟨⟨Z305,Z4024,Z305,Z305⟩,Z1214,Z2050,Z2897⟩,⟨⟨(R u91 (R u75 Z558 75) 91),(R Z4119 u106 106),(R u91 (R u75 Z558 75) 91),(R u91 (R u75 Z558 75) 91)⟩,Z1513,Z2335,(R Z3181 u190 190)⟩,⟨Z795,(R u101 (R u65 Z1698 65) 101),Z2483,Z3503⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3946,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1053 21),(R u37 Z1907 37),Z2765⟩,⟨⟨Z401,Z4043,Z401,Z401⟩,Z1230,(R u57 Z2076 57),(R u57 Z2922 57)⟩,⟨⟨Z622,Z4141,Z622,Z622⟩,Z1540,Z2375,(R u127 Z3257 127)⟩,⟨Z817,Z1757,(R Z2565 u178 178),Z3637⟩⟩,⟨⟨⟨Z159,Z3966,Z159,Z159⟩,(R u21 Z1085 21),(R u37 Z1960 37),Z2798⟩,⟨⟨Z469,Z4077,Z469,Z469⟩,(R Z1313 u154 154),(R (R (R Z2194 u11 11) u44 44) u171 171),(R u121 Z2944 121)⟩,⟨Z719,(R u91 Z1585 91),(R u127 Z2411 127),Z3284⟩,⟨Z904,Z1799,Z2630,Z3816⟩⟩,⟨⟨⟨Z184,Z3990,Z184,Z184⟩,(R u85 Z1156 85),Z2023,(R u127 Z2849 127)⟩,⟨⟨(R Z509 u106 106),Z4099,(R Z509 u106 106),(R Z509 u106 106)⟩,(R u60 (R u28 Z1412 28) 60),(R u37 Z2278 37),(R u57 Z3013 57)⟩,⟨Z778,Z1636,(R (R Z2460 u44 44) u176 176),Z3325⟩,⟨Z936,(R (R Z1844 u44 44) u164 164),(R u60 Z2658 60),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3930,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1022,(R u101 Z1889 101),(R Z2699 u124 124)⟩,⟨⟨Z334,Z4028,Z334,Z334⟩,Z1218,Z2054,Z2903⟩,⟨⟨(R u28 Z577 28),Z4125,(R u28 Z577 28),(R u28 Z577 28)⟩,Z1519,Z2342,Z3193⟩,⟨Z804,Z1723,Z2487,Z3521⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3950 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1062 85),(R u37 Z1912 37),Z2771⟩,⟨⟨Z405,Z4048,Z405,Z405⟩,(R u57 Z1245 57),(R u121 Z2109 121),(R u57 Z2926 57)⟩,⟨⟨Z650,Z4146,Z650,Z650⟩,Z1544,(R Z2380 u106 106),(R u127 (R Z3262 u123 123) 127)⟩,⟨Z821,Z1770,Z2589,Z3647⟩⟩,⟨⟨⟨Z172,(R Z3970 u106 106),Z172,Z172⟩,(R u85 Z1107 85),(R u37 Z1972 37),Z2803⟩,⟨⟨Z477,Z4083,Z477,Z477⟩,(R Z1335 u92 92),(R u75 Z2211 75),(R u60 (R u57 Z2948 57) 60)⟩,⟨Z724,(R u127 Z1589 127),(R u127 Z2416 127),(R u127 Z3298 127)⟩,⟨Z922,Z1810,(R Z2644 u123 123),Z3825⟩⟩,⟨⟨⟨Z188,Z3999,Z188,Z188⟩,(R u85 Z1166 85),Z2030,Z2855⟩,⟨⟨(R u75 Z542 75),Z4105,(R u75 Z542 75),(R u75 Z542 75)⟩,(R u85 Z1475 85),(R u101 Z2304 101),(R u57 Z3112 57)⟩,⟨Z783,(R Z1653 u92 92),Z2466,Z3380⟩,⟨(R Z962 u27 27),Z1851,(R u60 Z2664 60),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3916,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z972,Z1865,Z2677⟩,⟨⟨Z288,Z4013,Z288,Z288⟩,Z1182,Z2043,(R Z2884 u184 184)⟩,⟨⟨(R u75 Z547 75),Z4110,(R u75 Z547 75),(R u75 Z547 75)⟩,(R u85 Z1493 85),(R u101 Z2317 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨Z788,(R Z1658 u92 92),Z2473,Z3471⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3935,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1039 u92 92),(R u101 Z1895 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z353,Z4036,Z353,Z353⟩,Z1223,Z2059,Z2910⟩,⟨⟨(R u75 Z593 75),Z4131,(R u75 Z593 75),(R u75 Z593 75)⟩,Z1530,Z2348,Z3206⟩,⟨Z809,Z1729,(R Z2537 u81 81),Z3599⟩⟩,⟨⟨⟨Z141,Z3955,Z141,Z141⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1937 101),Z2791⟩,⟨⟨(R u65 Z437 65),Z4069,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 (R u91 Z1274 91) 121),(R (R Z2141 u44 44) u170 170),(R u121 Z2933 121)⟩,⟨⟨Z671,Z4154,Z671,Z671⟩,Z1551,Z2387,(R u60 Z3277 60)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1782,Z2594,Z3670⟩⟩,⟨⟨⟨Z177,Z3975,Z177,Z177⟩,(R u85 Z1112 85),(R u101 Z1996 101),(R Z2830 u63 63)⟩,⟨⟨Z488,Z4090,Z488,Z488⟩,(R Z1340 u92 92),Z2258,(R u57 Z2954 57)⟩,⟨(R (R Z749 u11 11) u143 143),(R u127 (R u91 Z1597 91) 127),(R u127 Z2427 127),Z3306⟩,⟨Z927,Z1817,(R u60 Z2649 60),Z3871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3922,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z985 u81 81),Z1869,Z2685⟩,⟨⟨(R Z296 u69 69),Z4021,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1201,Z2047,Z2890⟩,⟨⟨(R u91 (R u75 Z555 75) 91),(R Z4116 u106 106),(R u91 (R u75 Z555 75) 91),(R u91 (R u75 Z555 75) 91)⟩,Z1504,Z2330,Z3178⟩,⟨Z792,(R u37 (R u1 Z1677 1) 37),Z2478,Z3495⟩⟩,⟨⟨⟨Z88,Z3941,Z88,Z88⟩,(R u21 Z1048 21),(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z395,Z4040,Z395,Z395⟩,Z1227,(R u57 Z2067 57),(R u57 Z2917 57)⟩,⟨⟨Z602,Z4136,Z602,Z602⟩,Z1537,Z2369,Z3210⟩,⟨Z814,Z1750,Z2560,Z3632⟩⟩,⟨⟨⟨Z150,Z3961,Z150,Z150⟩,(R u21 Z1081 21),(R u101 Z1941 101),Z2795⟩,⟨⟨Z459,Z4073,Z459,Z459⟩,(R u28 Z1299 28),(R (R Z2191 u44 44) u171 171),(R u121 Z2941 121)⟩,⟨⟨Z700,Z4163,Z700,Z700⟩,Z1582,Z2400,(R u60 Z3281 60)⟩,⟨Z883,Z1788,(R Z2618 u179 179),Z3756⟩⟩,⟨⟨⟨Z181,Z3981,Z181,Z181⟩,(R u21 Z1133 21),Z2009,(R u127 Z2840 127)⟩,⟨⟨Z499,Z4094,Z499,Z499⟩,(R u28 Z1408 28),(R (R Z2273 u106 106) u124 124),(R u121 Z2981 121)⟩,⟨(R u75 Z763 75),(R Z1630 u160 160),Z2444,Z3318⟩,⟨(R Z932 u81 81),(R (R Z1839 u44 44) u164 164),Z2653,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3927,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1018,(R u37 Z1880 37),(R Z2694 u124 124)⟩,⟨⟨Z308,Z4025,Z308,Z308⟩,Z1215,Z2051,Z2899⟩,⟨⟨(R u75 Z560 75),(R Z4120 u106 106),(R u75 Z560 75),(R u75 Z560 75)⟩,Z1515,Z2336,(R Z3182 u190 190)⟩,⟨Z796,(R u101 (R u65 Z1703 65) 101),Z2484,Z3505⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3947,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1057 21),(R u37 Z1908 37),Z2767⟩,⟨⟨Z402,Z4044,Z402,Z402⟩,Z1231,(R u57 Z2080 57),(R u57 Z2923 57)⟩,⟨⟨Z630,Z4142,Z630,Z630⟩,Z1541,(R Z2376 u106 106),(R u127 (R Z3258 u123 123) 127)⟩,⟨Z818,(R Z1760 u106 106),(R Z2567 u178 178),Z3639⟩⟩,⟨⟨⟨Z160,Z3967,Z160,Z160⟩,(R u85 Z1103 85),(R u37 Z1961 37),Z2799⟩,⟨⟨Z472,Z4080,Z472,Z472⟩,Z1331,(R (R (R Z2195 u11 11) u44 44) u171 171),(R (R u121 Z2945 121) u123 123)⟩,⟨Z720,(R u127 (R u91 Z1586 91) 127),Z2412,(R u127 Z3292 127)⟩,⟨Z908,Z1800,Z2639,Z3820⟩⟩,⟨⟨⟨Z185,Z3993,Z185,Z185⟩,(R u85 Z1157 85),Z2025,(R u127 Z2850 127)⟩,⟨⟨(R Z510 u106 106),Z4100,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u60 (R u28 Z1413 28) 60),(R u37 Z2284 37),(R u60 (R u28 Z3070 28) 60)⟩,⟨Z779,Z1642,(R (R Z2461 u44 44) u176 176),Z3327⟩,⟨Z942,Z1845,Z2659,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3931,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1028,(R u101 Z1890 101),Z2700⟩,⟨⟨Z335,Z4029,Z335,Z335⟩,Z1219,Z2055,Z2906⟩,⟨⟨(R u28 Z579 28),Z4126,(R u28 Z579 28),(R u28 Z579 28)⟩,Z1520,Z2344,Z3199⟩,⟨Z805,Z1724,Z2488,Z3524⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3951,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1064 85),(R u101 Z1932 101),Z2776⟩,⟨⟨Z406,Z4065,Z406,Z406⟩,(R Z1256 u27 27),(R Z2112 u106 106),(R u57 Z2928 57)⟩,⟨⟨Z654,Z4148,Z654,Z654⟩,Z1545,(R Z2381 u106 106),(R u127 (R Z3263 u123 123) 127)⟩,⟨Z822,Z1771,Z2590,Z3661⟩⟩,⟨⟨⟨Z173,Z3971,Z173,Z173⟩,(R u85 Z1108 85),(R u101 Z1985 101),Z2804⟩,⟨⟨Z478,Z4084,Z478,Z478⟩,(R Z1336 u92 92),(R u75 Z2214 75),(R u60 (R u57 Z2949 57) 60)⟩,⟨Z728,(R u91 Z1591 91),(R u127 Z2418 127),(R u127 Z3299 127)⟩,⟨Z923,Z1811,(R Z2645 u123 123),Z3854⟩⟩,⟨⟨⟨Z189,Z4001,Z189,Z189⟩,(R u85 Z1167 85),Z2031,Z2859⟩,⟨⟨(R u75 Z543 75),Z4106,(R u75 Z543 75),(R u75 Z543 75)⟩,(R u85 Z1478 85),(R u101 Z2307 101),(R Z3129 u63 63)⟩,⟨Z784,(R Z1654 u92 92),Z2468,Z3390⟩,⟨(R u91 Z967 91),Z1854,(R u60 Z2665 60),Z3910⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
