import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2076022 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126454038577176) (lf 57349) (lf 57349)) (lf 106113677910169) (lf 12819325111) (lf 7047274537)) (node (node (lf 84122371432581) (lf 131956831289446) (lf 84122371432581) (lf 84122371432581)) (lf 163831125229612) (lf 468418346611163144) (lf 679987)) (node (lf 98966046916740) (lf 97318390276241) (lf 132505178579145) (lf 17249050817)) (node (lf 7969822186296669536392) (lf 864792845495992488) (lf 68725987057741) (lf 3326271))) (node (node (node (lf 4630814725) (lf 105564391079976) (lf 4630814725) (lf 4630814725)) (lf 99517413531813) (lf 106115691421873) (lf 1639371844329504812)) (node (lf 9961593105864873607183) (lf 15906250925) (lf 1794255) (lf 9224480056518695862450)) (node (lf 47832447049751) (lf 12550840499) (lf 679955) (lf 3318163)) (node (lf 6241394709) (lf 12819325083) (lf 52232909938719) (lf 3293515))) (node (node (node (lf 4764917767) (lf 105565330604086) (lf 4764917767) (lf 4764917767)) (lf 10847144912193109417990) (lf 4899512325) (lf 16175194319)) (node (lf 7674638247921714299016) (lf 11879702695) (lf 8707854109071898083468) (lf 8389615675)) (node (lf 118209782145171) (lf 9002857884217955877012) (lf 119311441748167) (lf 3244315)) (node (lf 52231030431759) (lf 68723570810925) (lf 123709890961569) (lf 3211631))) (node (node (node (lf 22541666164743) (lf 123158724870216) (lf 22541666164743) (lf 22541666164743)) (lf 216195324652584968) (lf 127007486189767) (lf 132507057856721)) (node (lf 1677893651) (lf 62126769446959) (lf 62127843434569) (lf 68726725247036)) (node (lf 17593863946248) (lf 7010591510958326464662) (lf 8255152219) (lf 3162411)) (node (lf 18144022437905) (lf 35738356211743) (lf 4353900032388126785574) (lf 105562780467216)))) (node (node (node (node (lf 1106053) (lf 98966650126366) (lf 1106053) (lf 1106053)) (lf 123708011454623) (lf 12819226783) (lf 7047028777)) (node (lf 110511187370117) (lf 12483674284) (lf 8560262142083443769540) (lf 2007267)) (node (lf 47830433718291) (lf 106114751733905) (lf 132506252353737) (lf 141304224686305)) (node (lf 3959676955) (lf 1531963) (lf 1024093) (lf 3227973))) (node (node (node (lf 13221568645) (lf 126455112319016) (lf 13221568645) (lf 13221568645)) (lf 94569275629700) (lf 141300197744817) (lf 132507057627309)) (node (lf 113810124972175) (lf 12684992653) (lf 7315529805) (lf 974903)) (node (lf 84023517546408279781031942) (lf 1482805) (lf 6241689621) (lf 3211529)) (node (lf 6241624085) (lf 4362575931) (lf 1843297) (lf 3211615))) (node (node (node (lf 10134560903) (lf 1490998) (lf 10134560903) (lf 10134560903)) (lf 100616656707719) (lf 13691822212) (lf 16040714415)) (node (lf 1204243) (lf 12819226791) (lf 7449747535) (lf 16980599003)) (node (lf 118209782145159) (lf 34638307680279) (lf 9076770979996205891734) (lf 3178789)) (node (lf 88521357615247) (lf 139101174472891) (lf 1153045214430691488) (lf 3162491))) (node (node (node (lf 40133852209157) (lf 138551887888456) (lf 40133852209157) (lf 40133852209157)) (lf 468400752277356552) (lf 127008023109831) (lf 8892402629997261095088)) (node (lf 1677893637) (lf 35737416605713) (lf 62128917192781) (lf 9445872513899808129212)) (node (lf 101715631349911) (lf 9076653869361651826838) (lf 8255135771) (lf 3309867)) (node (lf 53330676293663) (lf 11732417495893935570990) (lf 131407143526599) (lf 126453501706256)))) (node (node (node (node (lf 1089541) (lf 117658348077086) (lf 1089541) (lf 1089541)) (lf 123708011454609) (lf 35738356260897) (lf 132506789159081)) (node (lf 110512261243017) (lf 3288702989) (lf 8560262142083443769480) (lf 2023635)) (node (lf 30238247673863) (lf 1466419) (lf 8855446076609906966728) (lf 1157563658807279808)) (node (lf 102265185853586) (lf 4228341811) (lf 138553499295962) (lf 3211591))) (node (node (node (lf 13221798021) (lf 105565196386356) (lf 13221798021) (lf 13221798021)) (lf 25841275035655) (lf 7121298999747529801888) (lf 1957999)) (node (lf 1187857) (lf 3288719399) (lf 7315628109) (lf 2023655)) (node (lf 87421443301511) (lf 32988906012692) (lf 6174572564) (lf 3211535)) (node (lf 1302559) (lf 8389107771) (lf 53332555735073) (lf 3162467))) (node (node (node (lf 13355835527) (lf 109964048269376) (lf 13355835527) (lf 13355835527)) (lf 819750800968704134) (lf 56630687899719) (lf 508967238281003088)) (node (lf 5570224147) (lf 16040583343) (lf 14027448519) (lf 16846119099)) (node (lf 1253401) (lf 531458844581576742) (lf 123709622509721) (lf 3309861)) (node (lf 720663361889681550) (lf 139101174472877) (lf 1859683) (lf 3277179))) (node (node (node (lf 40134926082057) (lf 131955757547606) (lf 40134926082057) (lf 40134926082057)) (lf 6789194545579406164104) (lf 1035945575865442438) (lf 1007735)) (node (lf 1677893637) (lf 62125695639569) (lf 62127843385361) (lf 140754267586798)) (node (lf 119309428007063) (lf 101717107974297) (lf 1810525) (lf 3244337)) (node (lf 4362346513) (lf 106115691405471) (lf 9076843046387410583718) (lf 92369177608216)))) (node (node (node (node (lf 4630585349) (lf 131951999451166) (lf 4630585349) (lf 4630585349)) (lf 29140078370853) (lf 35738289143856) (lf 131957033337000)) (node (lf 9887797121270329483268) (lf 7315234853) (lf 745551) (lf 2056371)) (node (lf 47830836371475) (lf 3959873587) (lf 8855446076609772716176) (lf 3227907)) (node (lf 4093861909) (lf 8254873627) (lf 53332690034719) (lf 3162443))) (node (node (node (lf 2617319431) (lf 1474612) (lf 2617319431) (lf 2617319431)) (lf 56627600613383) (lf 9445602264933327044768) (lf 1648379043718479918)) (node (lf 2951623176328392572936) (lf 3154436111) (lf 14027432077) (lf 16577781943)) (node (lf 118207768879239) (lf 6936804533563976614036) (lf 423386199232135190) (lf 3227927)) (node (lf 52231030448159) (lf 4362575917) (lf 436900847076114464) (lf 3342691))) (node (node (node (lf 7305658333200028598407) (lf 126456722931776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 57727112241189) (lf 56630151012359) (lf 508966138500743216)) (node (lf 14161191059) (lf 35737416622121) (lf 13893165199) (lf 68727664902236)) (node (lf 18143619751945) (lf 105015777091735) (lf 119311374549144) (lf 3227943)) (node (lf 2214846489) (lf 1564735) (lf 56631493189671) (lf 86871082516496))) (node (node (node (lf 84122371432583) (lf 138553498501216) (lf 84122371432583) (lf 84122371432583)) (lf 8560118009301034107016) (lf 44535120453641) (lf 1007699)) (node (lf 3556941829) (lf 132503030849705) (lf 132505178595529) (lf 140753999085758)) (node (lf 119307817394313) (lf 106115288703145) (lf 761947) (lf 3162431)) (node (lf 53330676293657) (lf 12953575607) (lf 7584161895) (lf 109961363914776))))) (node (node (node (node (node (lf 155653) (lf 131951596797976) (lf 155653) (lf 155653)) (lf 123705863954585) (lf 12819325087) (lf 7584161865)) (node (node (lf 92918464454789) (lf 138553901154406) (lf 92918464454789) (lf 92918464454789)) (lf 1433773) (lf 468418346611146760) (lf 549504032302579762)) (node (lf 1237015) (lf 132503030833321) (lf 114912724066449) (lf 17248952545)) (node (lf 7969822190145161576584) (lf 833265998702641304) (lf 8389402717) (lf 3350935))) (node (node (node (lf 9463472261) (lf 109962437656616) (lf 9463472261) (lf 9463472261)) (lf 95119098552453) (lf 106115691421857) (lf 1639378441399271468)) (node (lf 9961593105864873598982) (lf 12684992677) (lf 14631420108) (lf 16980549813)) (node (lf 47832446984199) (lf 12148170899) (lf 5839151123) (lf 3326211)) (node (lf 6241624097) (lf 9224227824150620029082) (lf 52232641437727) (lf 3342667))) (node (node (node (lf 4765048839) (lf 109963377180726) (lf 4765048839) (lf 4765048839)) (lf 100617059377319) (lf 1459208065542299652) (lf 16175194287)) (node (lf 7674638256168252850316) (lf 12819243183) (lf 1695823) (lf 8255135803)) (node (lf 100615985488007) (lf 9002857885867424645268) (lf 1108004270019068102) (lf 3277083)) (node (lf 2287540397372235497486) (lf 8389107765) (lf 141302345441441) (lf 3285391))) (node (node (node (lf 40133852209159) (lf 1638472) (lf 40133852209159) (lf 40133852209159)) (lf 468400752277372964) (lf 127008023060679) (lf 132507057660081)) (node (lf 1677893651) (lf 35737416605737) (lf 62128917192783) (lf 9445872513900345131228)) (node (lf 17593863929864) (lf 9076653869361651925158) (lf 6376087635) (lf 3195179)) (node (lf 35736342749209) (lf 35738356146207) (lf 4353927054535982366758) (lf 109960827043856)))) (node (node (node (node (lf 1204357) (lf 100066161770526) (lf 1204357) (lf 1204357)) (lf 106113677861009) (lf 7084410014100092207262) (lf 132506789404873)) (node (lf 110512261111941) (lf 1417261) (lf 7969930299079227113608) (lf 2007251)) (node (lf 17044108140551) (lf 132504104607913) (lf 123709085524113) (lf 141304224686273)) (node (lf 6107160603) (lf 4228358203) (lf 139103322218715) (lf 3293509))) (node (node (node (lf 10000375941) (lf 131952670539816) (lf 10000375941) (lf 10000375941)) (lf 98967590576260) (lf 106115557105825) (lf 138554573168812)) (node (lf 113810124955783) (lf 15906349229) (lf 6241755205) (lf 7986798679)) (node (lf 87421443301523) (lf 33538661834789) (lf 6174687300) (lf 3293449)) (node (lf 270233571573268492) (lf 68723839311931) (lf 53332690051153) (lf 3277151))) (node (node (node (lf 11208302727) (lf 126456051843126) (lf 11208302727) (lf 11208302727)) (lf 127005875314855) (lf 1630279) (lf 1080995317645164718)) (node (lf 1543675923) (lf 11745419407) (lf 6375989319) (lf 16980598971)) (node (lf 6715326495144419672198) (lf 30239992635415) (lf 1108004270018969750) (lf 3195173)) (node (lf 105014166282395) (lf 139100906021045) (lf 1153045214430625952) (lf 3187075))) (node (node (node (lf 22541666230281) (lf 123159664394326) (lf 22541666230281) (lf 22541666230281)) (lf 97318121824421) (lf 118211393151111) (lf 9445818464107209818288)) (node (lf 3556974613) (lf 62126769446957) (lf 53331750395921) (lf 9335178535360133824700)) (node (lf 119307817394327) (lf 9076653868811560468630) (lf 4501428942933745877018) (lf 3326251)) (node (lf 2214797329) (lf 11732417495893935505438) (lf 131407143297191) (lf 131951059927056)))) (node (node (node (node (lf 872488965) (lf 123155906297886) (lf 872488965) (lf 872488965)) (lf 864779649745617040) (lf 35738356162593) (lf 131957033582792)) (node (lf 7379382255801213173892) (lf 7315267629) (lf 8560262142083443753096) (lf 2023603)) (node (lf 47830433718279) (lf 3691421747) (lf 8265082710607389065360) (lf 3162371)) (node (lf 119857371898002) (lf 4228341787) (lf 138553297944780) (lf 3227975))) (node (node (node (lf 7231862348606289805445) (lf 109963242962996) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628003282983) (lf 9445602264933595545776) (lf 62129856897103)) (node (lf 26939175854089) (lf 4228259887) (lf 14027432133) (lf 2023639)) (node (lf 100615985504407) (lf 29140413874196) (lf 1761367) (lf 3244303)) (node (lf 52229017165851) (lf 35738221977645) (lf 53332622934096) (lf 3195235))) (node (node (node (lf 11208417415) (lf 117660629778496) (lf 11208417415) (lf 11208417415)) (lf 1035923583082487942) (lf 47833655336967) (lf 508967238281003056)) (node (lf 3025491222364862709779) (lf 16040452239) (lf 16040730831) (lf 2072701)) (node (lf 18143619768341) (lf 531458844581576726) (lf 119311441666201) (lf 3326245)) (node (lf 855771900802187414) (lf 139100905971885) (lf 23757373539) (lf 3309947))) (node (node (node (lf 79790579942186610048679940) (lf 1835104) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8560118009301034123428) (lf 1646665) (lf 974931)) (node (lf 3556974613) (lf 62126769446929) (lf 62128917192721) (lf 1153058960071049406)) (node (lf 88520954912905) (lf 106115288719529) (lf 6510321755) (lf 3309873)) (node (lf 6509830161) (lf 12953575611) (lf 9076870068535266164902) (lf 98966247473176)))) (node (node (node (node (lf 4630618117) (lf 138549069316126) (lf 4630618117) (lf 4630618117)) (lf 29139809902597) (lf 35738289143840) (lf 1941613)) (node (lf 94567664820356) (lf 7315365933) (lf 181425459019852) (lf 1859795)) (node (lf 47832446984211) (lf 3691405331) (lf 1728595) (lf 3252619)) (node (lf 6241345557) (lf 4501284810151336230938) (lf 53332690001999) (lf 3195211))) (node (node (node (lf 4764803079) (lf 126455917625396) (lf 4764803079) (lf 4764803079)) (lf 56628540203047) (lf 9445602263833815416992) (lf 1648378493358686254)) (node (lf 2951695233922430500872) (lf 7449468967) (lf 14832738501) (lf 16577650871)) (node (lf 118209782161559) (lf 9002857885867424759972) (lf 531476438915366934) (lf 3277079)) (node (lf 17044242358287) (lf 68723839311917) (lf 53332622835744) (lf 3178861))) (node (node (node (lf 1122313) (lf 131954281152576) (lf 1122313) (lf 1122313)) (lf 26940786663433) (lf 56630687883271) (lf 132507192107241)) (node (lf 10403111059) (lf 26941189333009) (lf 16040714383) (lf 68727664902204)) (node (lf 144128933447761928) (lf 101717107859607) (lf 123159866572952) (lf 3260711)) (node (lf 2214846481) (lf 35738356244535) (lf 61029808136231) (lf 92368640737296))) (node (node (node (lf 92919001325703) (lf 1884262) (lf 92919001325703) (lf 92919001325703)) (lf 385069) (lf 44535120437257) (lf 1007667)) (node (lf 99516071190675) (lf 106114751783057) (lf 132506252353743) (lf 137455464202430)) (node (lf 6789122479188201341064) (lf 106115288703129) (lf 6510321741) (lf 3211583)) (node (lf 53330676293649) (lf 106115691307167) (lf 62129454243913) (lf 117657945423896))))) (node (node (node (node (node (lf 155655) (lf 138548666662936) (lf 155655) (lf 155655)) (lf 106113677910161) (lf 12819292335) (lf 7584161833)) (node (node (lf 110510650499205) (lf 138554572243056) (lf 110510650499205) (lf 110510650499205)) (lf 1532077) (lf 114912455614661) (lf 2023669)) (node (lf 17044108140563) (lf 106114751766673) (lf 132506252353741) (lf 17248952513)) (node (lf 7969822190145161560200) (lf 864792845495894168) (lf 8389369933) (lf 3178821))) (node (node (node (lf 10000343173) (lf 123156577386536) (lf 10000343173) (lf 10000343173)) (lf 99517145063557) (lf 141300197744829) (lf 139104396091597)) (node (lf 87420906365063) (lf 11611185293) (lf 5436448837) (lf 974951)) (node (lf 84022336846697872777953286) (lf 12550856883) (lf 14698602707) (lf 3350935)) (node (lf 4093812749) (lf 1548349) (lf 12913153249393756454942) (lf 3178833))) (node (node (node (lf 2582715319200744800263) (lf 117659958689846) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 96218610196615) (lf 112713432342661) (lf 16040911055)) (node (lf 7674638256168252850312) (lf 11879702671) (lf 5436465223) (lf 1702428837122097210)) (node (lf 118208171532423) (lf 1499191) (lf 972895731106496662) (lf 3211553)) (node (lf 3468267126628559306766) (lf 8389107757) (lf 1153045214430691536) (lf 3309935))) (node (node (node (lf 40134925950983) (lf 126457259802696) (lf 40134925950983) (lf 40134925950983)) (lf 468396903785332744) (lf 118210990497927) (lf 9445818464107210014928)) (node (lf 172051) (lf 26941055115281) (lf 53331750412305) (lf 9445872513900345131196)) (node (lf 88520954929301) (lf 9076653869361651925142) (lf 8255168603) (lf 3244331)) (node (lf 53328528793625) (lf 34638576148511) (lf 131407277777095) (lf 123154966773776)))) (node (node (node (node (lf 1204359) (lf 105563719991326) (lf 1204359) (lf 1204359)) (lf 123705863905425) (lf 1581121) (lf 132506789404841)) (node (lf 92919001391241) (lf 3288703013) (lf 8560226109437932765320) (lf 2007219)) (node (lf 30238650343447) (lf 132503030800529) (lf 132505178546321) (lf 141304224555201)) (node (lf 10404369013426501148690) (lf 4094124083) (lf 139103322218701) (lf 3342661))) (node (node (node (lf 11074183301) (lf 138549740404776) (lf 11074183301) (lf 11074183301)) (lf 1368103) (lf 141300197728433) (lf 131957301805228)) (node (lf 927837190414786694) (lf 15906218125) (lf 7315497029) (lf 7986798647)) (node (lf 100615582834835) (lf 33538661720085) (lf 6174687252) (lf 3326217)) (node (lf 414364153214615564) (lf 4094124085) (lf 53332690051105) (lf 3318163))) (node (node (node (lf 13355786375) (lf 131953610063926) (lf 13355786375) (lf 13355786375)) (lf 127004935774343) (lf 47834058006599) (lf 1974385)) (node (lf 3422724115) (lf 16040452263) (lf 5302181903) (lf 2056411)) (node (lf 7895918115861830975622) (lf 34638307581975) (lf 1108003719927611542) (lf 3227941)) (node (lf 105014166282391) (lf 106115557138605) (lf 1153045214162190496) (lf 3195259))) (node (node (node (lf 40133852274697) (lf 1753174) (lf 40133852274697) (lf 40133852274697)) (lf 97318121808009) (lf 127008023044231) (lf 9445818464106941382832)) (node (lf 204821) (lf 35737416572945) (lf 62128917192777) (lf 9445872510601273245884)) (node (lf 101715094462601) (lf 106115288719541) (lf 16846119067) (lf 3178801)) (node (lf 4362346521) (lf 11732412989545260630046) (lf 9076870068535266394310) (lf 138548129792016)))) (node (node (node (node (lf 1409359877) (lf 1294366) (lf 1409359877) (lf 1409359877)) (lf 1008911880453079184) (lf 35738221944865) (lf 131957033582760)) (node (lf 7379454313395251101828) (lf 4094009381) (lf 647245) (lf 2056419)) (node (lf 47832447000599) (lf 3959857203) (lf 8855378520966094717072) (lf 3187075)) (node (lf 119859250970779) (lf 8254906427) (lf 138553499295948) (lf 3260743))) (node (node (node (lf 1105927) (lf 117659824472116) (lf 1105927) (lf 1105927)) (lf 30239321546759) (lf 9445602264933595545760) (lf 62129856897071)) (node (lf 26940249612297) (lf 7449485359) (lf 14832771277) (lf 2023607)) (node (lf 118208171548823) (lf 32988905898004) (lf 52232641372183) (lf 3293455)) (node (lf 34636831121431) (lf 4362575925) (lf 436900847076114464) (lf 3228003))) (node (node (node (lf 13355901063) (lf 123158187999296) (lf 13355901063) (lf 13355901063)) (lf 1035927981531652230) (lf 56629748359175) (lf 4169459615997977296944)) (node (lf 10134659219) (lf 8781505959783715618958) (lf 14027448463) (lf 68727731888189)) (node (lf 13745439023113) (lf 531454995955236886) (lf 123709622395033) (lf 3162407)) (node (lf 855771900802154638) (lf 1135012671898730668) (lf 1884387) (lf 3342715))) (node (node (node (lf 79791760533807327459983364) (lf 126458870415456) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8560118005452542083208) (lf 44535120453701) (lf 974899)) (node (lf 172037) (lf 91882494649641645491191824) (lf 101553901283135817486237712) (lf 140754267586750)) (node (lf 119307817394325) (lf 106115288719513) (lf 68725987057755) (lf 3277107)) (node (lf 6510092321) (lf 106115691372719) (lf 9076870067985174806694) (lf 100065759117336)))) (node (node (node (node (lf 2483200005) (lf 98967321215016) (lf 2483200005) (lf 2483200005)) (lf 1315075283132653572) (lf 35738289045536) (lf 68727060930637)) (node (lf 25840603766799) (lf 11879686309) (lf 1695949) (lf 1859763)) (node (lf 30238650327047) (lf 11289668611578937106450) (lf 712787) (lf 3260675)) (node (lf 6241624091) (lf 12819341499) (lf 53332690001951) (lf 3244363))) (node (node (node (lf 4764852231) (lf 131953475846196) (lf 4764852231) (lf 4764852231)) (lf 56628540137479) (lf 1613893) (lf 16175194343)) (node (lf 2951695242168969052172) (lf 4228243471) (lf 13758931085) (lf 2056315)) (node (lf 100615985488019) (lf 9002857885867424759956) (lf 531472590289027094) (lf 3293463)) (node (lf 52228882882575) (lf 8389140541) (lf 53332488618016) (lf 3309933))) (node (node (node (lf 13745036271623) (lf 138551351017536) (lf 13745036271623) (lf 13745036271623)) (lf 57727649128487) (lf 12027736546106405347334) (lf 132507192107217)) (node (lf 7748434236364146507923) (lf 62125695688745) (lf 1712209) (lf 68727664771132)) (node (lf 17593863946260) (lf 100617327796375) (lf 1794139) (lf 3309863)) (node (lf 4362346527) (lf 35738356244511) (lf 4353927054535982596166) (lf 98965710602256))) (node (node (node (lf 110511187370119) (lf 1966192) (lf 110511187370119) (lf 110511187370119)) (lf 483373) (lf 468418346611163204) (lf 811091)) (node (lf 99516071190661) (lf 132504104607919) (lf 123709085573265) (lf 17249050865)) (node (lf 7969714099905612644488) (lf 101716973658265) (lf 8389402717) (lf 3244351)) (node (lf 87046201075363972919787536) (lf 12953575599) (lf 62129454243881) (lf 123155503644696))))) (node (node (node (node (node (lf 141838207991812) (lf 92369580261406) (lf 141838207991812) (lf 141838207991812)) (lf 123705863954577) (lf 12819292319) (lf 62129453998121)) (node (lf 92919001325701) (lf 1532079) (lf 114912455614601) (lf 2056437)) (node (lf 30238247673875) (lf 132504104607917) (lf 123709085556881) (lf 17248821441)) (node (lf 2080595987) (lf 864792845361676440) (lf 761933) (lf 3195205))) (node (node (node (lf 11074084997) (lf 1376296) (lf 11074084997) (lf 11074084997)) (lf 99517413499013) (lf 106115691389089) (lf 139104396091565)) (node (lf 96217938927759) (lf 15906218149) (lf 6241787981) (lf 974935)) (node (lf 84023517438318590189256710) (lf 12282388627) (lf 14430134419) (lf 3178761)) (node (lf 6241296397) (lf 35738222026805) (lf 12913148743045081579550) (lf 3293521))) (node (node (node (lf 9597689991) (lf 123157516910646) (lf 9597689991) (lf 9597689991)) (lf 127005338443943) (lf 13423386756) (lf 16040911023)) (node (lf 7674638256168252833928) (lf 16040468655) (lf 6376005711) (lf 2072827)) (node (lf 118209782210711) (lf 34638307680295) (lf 1108004270019068054) (lf 3244321)) (node (lf 88521357615255) (lf 106115557187765) (lf 1013430876934635680) (lf 3252619))) (node (node (node (lf 22541666164741) (lf 131954818023496) (lf 22541666164741) (lf 22541666164741)) (lf 468400752277372936) (lf 127007083520135) (lf 9445818464107210014896)) (node (lf 3556941843) (lf 62125695672361) (lf 53331750395977) (lf 9445872513900345000124)) (node (lf 88520954929289) (lf 9076626847213796245654) (lf 6376087579) (lf 3260715)) (node (lf 35736342749201) (lf 34638307647519) (lf 131407277777063) (lf 1179664)))) (node (node (node (node (lf 9798992004) (lf 109961766567966) (lf 9798992004) (lf 9798992004)) (lf 123708011454617) (lf 35738356260913) (lf 128108608430249)) (node (lf 110512261177481) (lf 4094042157) (lf 8560262138234951729288) (lf 2056439)) (node (lf 47830836387863) (lf 132504104607889) (lf 132506252353681) (lf 141303419248833)) (node (lf 120409073901723) (lf 8254890043) (lf 123160135155916) (lf 3162439))) (node (node (node (lf 13221666949) (lf 100067638165556) (lf 13221666949) (lf 13221666949)) (lf 30239724216359) (lf 141300197728417) (lf 138554371571884)) (node (lf 927837191354310790) (lf 1433647) (lf 5167947789) (lf 7986667575)) (node (lf 118207768879251) (lf 32988906012708) (lf 5503483924) (lf 3244301)) (node (lf 414364153214566412) (lf 68723570860085) (lf 53332689952801) (lf 3342687))) (node (node (node (lf 11208351879) (lf 138550679928886) (lf 11208351879) (lf 11208351879)) (lf 127005875364007) (lf 56630151028807) (lf 62129722499121)) (node (lf 3422740499) (lf 12819226767) (lf 7449862223) (lf 2056379)) (node (lf 7896026205551422750854) (lf 279253416822489110) (lf 123709622509769) (lf 3260709)) (node (lf 105014031999119) (lf 139101174472885) (lf 9445746396616225063072) (lf 3219847))) (node (node (node (lf 40134926016521) (lf 126458199326806) (lf 40134926016521) (lf 40134926016521)) (lf 128104984289445) (lf 1035941177416278150) (lf 9445818463007429755056)) (node (lf 29138736029701) (lf 62126769446953) (lf 53331750363153) (lf 17248936127)) (node (lf 119307280507017) (lf 101717107974313) (lf 1126020867820241050) (lf 3211569)) (node (lf 6509830169) (lf 106115691405495) (lf 9076870068535266394278) (lf 86871619387416)))) (node (node (node (node (lf 2483101701) (lf 126454441230366) (lf 2483101701) (lf 2483101701)) (lf 1351717) (lf 292768064666468384) (lf 128108541313192)) (node (lf 7379454317793297612932) (lf 3020201997) (lf 745549) (lf 2056403)) (node (lf 30238650327059) (lf 3557187603) (lf 8855446076609906933904) (lf 3195139)) (node (lf 119859250946194) (lf 3959840795) (lf 53332690034775) (lf 3342663))) (node (node (node (lf 1543577607) (lf 123157382692916) (lf 1543577607) (lf 1543577607)) (lf 56628540153895) (lf 9445602264933595480224) (lf 62129856700463)) (node (lf 1771031555610981269512) (lf 4228243495) (lf 15906513101) (lf 16577781975)) (node (lf 100615582834823) (lf 103915996881045) (lf 531476438915366982) (lf 3326223)) (node (lf 52229017165847) (lf 68723839311925) (lf 53332622934048) (lf 3309923))) (node (node (node (lf 13356032135) (lf 1572928) (lf 13356032135) (lf 13356032135)) (lf 1384489) (lf 56630687948871) (lf 508967238012370992)) (node (lf 10403094675) (lf 1450033) (lf 16040714439) (lf 68726792364093)) (node (lf 18143619768329) (lf 531458844581478422) (lf 123159866687688) (lf 3211559)) (node (lf 1318945) (lf 1135011022429913260) (lf 1892455) (lf 83572547584016))) (node (node (node (lf 79791760605869320014209028) (lf 131956428636256) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (lf 8560118009301034123400) (lf 40136939708425) (lf 1007715)) (node (lf 434197) (lf 106114751783081) (lf 123709085573321) (lf 140754267521214)) (node (lf 119307280490633) (lf 101717107875993) (lf 8389369947) (lf 3309875)) (node (lf 35736342700049) (lf 106115691372703) (lf 1908841) (lf 105563317338136)))) (node (node (node (node (lf 4630683653) (lf 100066832859176) (lf 4630683653) (lf 4630683653)) (lf 1315079681447600132) (lf 35738154827808) (lf 68727060930605)) (node (lf 9961593105863934074886) (lf 12685025453) (lf 1794253) (lf 1728691)) (node (lf 47830836371463) (lf 12282405043) (lf 745555) (lf 3293443)) (node (lf 4093911061) (lf 12685107355) (lf 53332689936415) (lf 3260747))) (node (node (node (lf 2617434119) (lf 138550545711156) (lf 2617434119) (lf 2617434119)) (lf 10847144907794660253702) (lf 5167980613) (lf 132507192058031)) (node (lf 6493974569610265067656) (lf 7449600047) (lf 15906611405) (lf 8389615707)) (node (lf 118208171532435) (lf 9002839869819446395028) (lf 531476438915268630) (lf 3326231)) (node (lf 52231030431767) (lf 4094074925) (lf 123709890961617) (lf 3342701))) (node (node (node (lf 22541129293831) (lf 117661166649416) (lf 22541129293831) (lf 22541129293831)) (lf 57727112224777) (lf 118211393167559) (lf 132507192107185)) (node (lf 1220629) (lf 35737416622097) (lf 53331750412361) (lf 563017030879117372)) (node (lf 13745371906056) (lf 105015642742935) (lf 6376104027) (lf 3326247)) (node (lf 6509830175) (lf 35738356211759) (lf 4353927054535982596134) (lf 100065222246416))) (node (node (node (lf 110512261111943) (lf 2064508) (lf 110512261111943) (lf 110512261111943)) (lf 483375) (lf 468414498119122952) (lf 811059)) (node (lf 83572884127876) (lf 106114751766697) (lf 123709085556937) (lf 17249050849)) (node (lf 7969822190145161576596) (lf 106115288604825) (lf 794717) (lf 3277119)) (node (lf 88521357598865) (lf 12953575583) (lf 7047274569) (lf 1245208))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x774443c3e10835 0x115c2cd85369113 0x212c2fc884c9117 0xd843498368911b) (w 0xce4346834286c3 0xda618f83648673 0x14aa447c51d0a75 0xa22448c6d90cf2)) (q (w 0x12321f9c3f307fa 0x19cc29c48938c1e 0x1a1c37445398a7e 0x3cc198453f8dda) (w 0x150a376c3130dd3 0x19fc1aa48958d66 0x3cc0ae48978bc2 0x226e16980ac9133))) (q (q (w 0x2276349869d0bdd 0x1bc244fc11502b9 0x642450c6910d2e 0xc4c1a940d781ae) (w 0x229635985469147 0x3f400748a7826a 0x4c400748a981f6 0x1a442a548ab8256)) (q (w 0x22b622f85458a8a 0x206a3adc7c30eb5 0x22be43c885d0412 0x2082458c2030305) (w 0xa22459c37d06f6 0x60a1fdc3f107f6 0x1c0437348b58402 0x1f3c3cd48b78d8e)))) (q (q (q (w 0x28c24d87311173 0x80440948bb8002 0x1b1c37348bd841e 0xf3c35188b6917f) (w 0x230e38385c89183 0x1bfc36383d30dcd 0x231e2048288918b 0x2326430855310d5)) (q (w 0x23242a8855510bd 0x232e20383609193 0x233635a840706c9 0x233e41083771081) (w 0x233c1ba837f103d 0x1fc41b987f6919f 0x632468c8cf0fea 0xd921ccc5690732))) (q (q (w 0x233442045698d76 0x2356231854891a7 0x235e428855510a9 0x152a46cc6c70dc9) (w 0x22fa2a5c6b308ca 0x88414448db8dfe 0x237e349833c91bb 0x10ea470c2ff0511)) (q (w 0x14242e748e38616 0x239618983328b9f 0x239e2b8861b0dd5 0x1b92390c7210e79) (w 0x207239ec68d0d32 0x22ce459883106fe 0x126c3b487ad0f41 0x190c14448e98502))))) (q (q (q (q (w 0x23b6185843291d7 0xd92477c465001d 0xf3c37348f187b2 0xffc21c48f38d46) (w 0x1c943b548f58402 0x1ad41b2476b8502 0x23e61ff81d491ef 0xf3c11083f30865)) (q (w 0x23f61fc843491f7 0x100420286270511 0x2406365828891ff 0x1ce2481c3d90839) (w 0xddc41747398f8e 0xdc440f4905903a 0x1242482c90506fa 0x1cfa483c48f0966))) (q (q (w 0xa74144473f8e4a 0x242e312853e9213 0x20c2486c4010511 0x9e2487c837041e) (w 0x186c29f49118616 0x245628e852e9227 0x171248bc6c90add 0x1ad41b349198b1a)) (q (w 0x2476340852e9237 0x17323b4c7690501 0x88413c491f8406 0xc0c337492185fe) (w 0x82447c49238c4e 0x249634386f491f3 0x249e09c812f001d 0x22ae49388ab1021)))) (q (q (q (w 0x3a494c6bb06cd 0x602495c137025a 0x1a82496c10301be 0x1a0419846d18da2) (w 0x24c60f487ee925f 0x1f5a499c6c70de1 0x1f1c38c493580de 0x24e60038765126f)) (q (w 0x24ee1e583d30511 0x126c00389370f39 0x24f6189832e926f 0xd4249fc7c70f39) (w 0x1c9439149418626 0x1c9619282888e47 0x1a824a1c67d0a5d 0x3dc29649458d92))) (q (q (w 0x14da4a4c57f128f 0x16f24a5c51d0d5e 0x18a4251494d89da 0x253e336866709a2) (w 0x19924a8c51d0a59 0x10724a9c66d0542 0x1b3c144495585de 0x1c6c38c800692af)) (q (w 0xb2416084328e33 0xccc340852c8e37 0x19b425b862e92b3 0x19ec1aa495b8cce) (w 0x1b4629286d092bb 0x5724afc3b70db9 0x12b436c49618206 0x259618f833a92c7)))))) (q (q (q (q (q (w 0x12024b3c2470511 0x23924b4c4ed0c0e 0x24e4140496b81e6 0x25b630d86d89273) (w 0x257c1db867b0661 0xa024b8c0f312df 0x19fc1a847658eca 0x25d61ec86fa92e7)) (q (w 0x25de29686790db1 0xa223cec79d0935 0x19e436e4979878e 0xcf24bec52b12f7) (w 0x3cc199497f8546 0x13b427987e29303 0x1c403687da9307 0x1c5438980068fb7))) (q (q (w 0x1c562bf852c8e27 0x5824c2c57f0b6d 0xf841ab49878222 0x1b1c37949898d5e) (w 0xd5c33a834e9317 0xd5e0348162869f 0x58a33ac4070df5 0x19ec36e498d81de)) (q (w 0xc441b2498f8662 0x264e20186fa9323 0xf0c4cac0f70661 0x187c1e086da932f) (w 0x126c45c87a89333 0x1b3c4c948b98b4e 0x266e16580ac9327 0x107a4cec0910309)))) (q (q (q (w 0xf344bc499f85da 0x15c40eb85ca92f3 0x19b425b86669343 0xb2e16580ae9347) (w 0x181c4d2c07104cd 0x10d417d8978934f 0xc141f949a98872 0xcea4d5c4350876)) (q (w 0xa843728699053a 0x26be2c4852c935b 0x62e0c4818b11d1 0x150a4d8c6470511) (w 0xa7419c49b38a4a 0xfe437a49b58876 0x1f8a4dcc6bb136f 0x20324ddc07100d6))) (q (q (w 0x1f3c3c348d391a6 0x40c08788d28f0f 0x15402b836691a7 0x26fe2c985c4937b) (w 0xcfa4e0c67d0bc1 0x270e07e8185004e 0x5fa4e2c2fd0871 0x10e24e3c183004a)) (q (w 0xc1421d49c98582 0x26a41fe83f312f2 0x272e34c833c9353 0x273631682a10875) (w 0xfbc1fa83070511 0x14f24e7c4350876 0xfbc14449c19382 0x1ad41fc836293a3))))) (q (q (q (q (w 0x26f64de800e93a7 0x275601280270671 0xda24dcc7071371 0x14c12849d78d6a) (w 0x24221afc2c906be 0xd0c19089098586 0x223a1a1c43b067a 0xb1c37949d98d4e)) (q (w 0x1c8e391800693b7 0x27761d283d90869 0x27261fa89c906c5 0x20624efc60510f9) (w 0x24324f0c84d0242 0xa1c1ea490d880a 0x278e166836287ab 0x1ad436384050de6))) (q (q (w 0xda4164836693cb 0x25fc19f49e7863e 0x2c004814e92ff 0x27a631886fa829f) (w 0x27ae35a890d06d1 0x24ea4ebc3f913ad 0x1bca4f2c31f13ca 0x2407f49ed92ae)) (q (w 0x14744d740ff801a 0x27c635a898a93df 0xa224f9c2c712ad 0x26ba4fac3d10792) (w 0xa1c1eb49f781ee 0xb1c4c543d78506 0xfdc1b049f993ea 0x1f641de899e93f7)))) (q (q (q (w 0xef4427499f9036 0x1bd4321895693fb 0xef444149ff8df2 0x280e1de88689403) (w 0x1af41a983d90de9 0x24fc3c44a058cf6 0x187449fc4430936 0x18243028866940f)) (q (w 0xc7c09988cc9413 0x264c46389fe9417 0x10ea506c6b10c7a 0x1bd2507c3cd060e) (w 0x28464ab82890806 0xd0e1e783430869 0x1bde37b868f0df1 0xb2a37cc4db1135))) (q (q (w 0x13c4cd42cb809e 0x22b62a788ac9137 0x282a4cdc36d13ad 0x1a8c46249d786e2) (w 0x282e2a7854a918b 0x24822a5c1450a95 0x1aac445492186f2 0x262609089889117)) (q (w 0x234a4d6c3d31359 0x10b44fc48d3822a 0x19c63388a0493f3 0x1a38fc71f000d) (w 0x1c7400347178e2e 0x1c763b08280800f 0xa023b0c7630501 0x1dd418e42818ece))))))) (q (q (q (q (q (q (w 0xc763bb831c8ec7 0x126a3b3c7990935 0x1e7c24d47758f36 0x1e663d0849a8eef) (w 0x174a24dc7a30935 0x1ee42e9479b8f6a 0x1e863d985d28f3f 0x174a3d1c7b70ba5)) (q (w 0x1f4436245d38f62 0x1ece3ea86c48f63 0x1b123dac7cd0d89 0x1f2436247b78fa6) (w 0x1de63e587788d8b 0x1e3a3aac7cb0ea9 0x1f2c38e478f8f96 0x1d9e3e587668e3b))) (q (q (w 0x1b122e9c7cb0ba5 0x1f3c3a546c58f96 0x1c5e3e787168e97 0x1dd23b0c7cf0ec1) (w 0x1f3c3d047758f9e 0x1ed63e787b48f43 0x1d623a6c7c70e99 0x1f1c3c447598f8e)) (q (w 0x1e4e3e387928f13 0x1d3a3cdc7c70f35 0x1f0c3ca474f8f86 0x1e3e180068f2b) (w 0x1dda140c7c30501 0x1eb439547778f86 0x1cd63d687348e57 0x1e9a3c5c7ad0f15)))) (q (q (q (w 0x1eb438f47a78f5a 0x1e663d687988e3f 0x1cda3c0c7830f01 0x1e0c3a947378f06) (w 0x1d7e3c1875e8ea7 0x26b2396c7830e59 0x10844fc47838d46 0x1eb61bc88fa8843)) (q (w 0x24e23dcc60910c5 0xd4a3e1c317062a 0x1b9a3e3c3e10242 0xcc23e4c62d0556) (w 0x243447b47cb8626 0x1f3e1da841e8f9b 0x20ea3e8c0f70a5d 0x102a3e9c83308a2))) (q (q (w 0x1b1c49986f505a2 0x148c22987188fab 0x1e62291c53b0a72 0x107229cc5a30b42) (w 0x4dc007453b85e6 0xc7c112833e91f7 0x180c43149ad8d46 0x2816124800e93f3)) (q (w 0x22223e4c7c90dc5 0xa7c4f94a13877a 0x10e421a86f50dee 0x10e24f9c6b307fe) (w 0x10864fa842107fa 0x10d417d830513a1 0xfd421c49d18876 0x10862108434942b))))) (q (q (q (q (w 0xcea50bc31106a5 0x147c49b402d805a 0x13b42414a198a42 0x2876153862c9437) (w 0x287250fc0611431 0x1b9c19d8a1d897e 0x288634786930dca 0x2402511c91d0661)) (q (w 0x240629f86e70542 0x289611982391271 0x194a513c6c70de9 0x23644c5861b0c62) (w 0xc1417d82889453 0x28ae083871885f7 0x28b627184e90935 0x28be0af825b069d))) (q (q (w 0x1962518c0e902c5 0x16da473c5bd11ce 0x1acc5144a338b32 0x28d618c89389453) (w 0x14b251bc2ef083d 0x16c427184e91432 0x19c03081591473 0x205410287e682b3)) (q (w 0x28f6003873a9477 0x38c01f81298252 0x58c0b0826701e2 0x14b40338a1e947f) (w 0x29062bf80ed02c6 0x37c0a98a170681 0x1e643de8622942f 0x291625685309487)))) (q (q (q (w 0x3c407181110e45 0x572523c16302c2 0x1c8a524c10701c6 0x2924523806700c2) (w 0x293618d83529497 0xfdc1b24a4f820e 0x1aec18f836d028e 0x294e085872294a3)) (q (w 0x28fc52ac0f101c6 0x14aa51fc16302c2 0x9041314a578ae6 0x296e3598a2694b3) (w 0x15c44894a5d87b2 0x236252fc5bd0cb2 0x1a8c5144a618c36 0x28e401085309453))) (q (q (w 0x99c10b8235142e 0x5662d8815904d2 0x1a8c0ac8a610cb1 0x14ac078844282b3) (w 0x15cc2d8c51f0a5a 0x13b4274878d145a 0x1aa40ac8a5f1496 0xfe41ff880a82b3)) (q (w 0x28e62b98a32942f 0x2986071810502b9 0x28fc03380610e46 0x285c51fca39145a) (w 0x5640f78a5f1452 0xdb44b2415994ba 0x1c040ac886c9453 0x12fc31641598c0a)))))) (q (q (q (q (q (w 0x297e086815c94bb 0x2902531c1f910ad 0x239c532c4e309d2 0x56453186a30d8e) (w 0xffc52d41598c0a 0xee420f48e78e02 0x29a611b85e094cf 0x2252535c4bf0dcd)) (q (w 0x38438f4a6d88be 0xe9420f885681c3 0x5660ac83cf03de 0x28d2537c23506a9) (w 0xd3c1a980f1046a 0x289a517ca4f145e 0x15c42964a358e02 0x29ce30d865094e3))) (q (q (w 0x205253ac3ff086d 0x29e642b8a7791ce 0x10c253dc1e505de 0xdb41b24a7d86da) (w 0x215c528884894ff 0x56453d886c9503 0x29f61fb8a7c94f7 0x22da541c4e90b79)) (q (w 0x42c0b04a858ae2 0x40c4cd4a8780c2 0x299653285bc9513 0xbbc42b86a3150a) (w 0x186c2678650950b 0x29ec54281589517 0x12bc2718a1e82b3 0x58c29685310026)))) (q (q (q (w 0x15fc07681af0b7a 0x4e53d8159074a 0x20320acc1111455 0x15f42de41af828e) (w 0x10c41b68848943f 0x28ae0eb81e5142e 0x2a2453dc0ed02b9 0x28ae16b8a2b1092)) (q (w 0x25e4076896113cd 0x7bc42486bb06da 0x1afc5164a2b9456 0x15f42de864f0db2) (w 0x28ac0f78a4b10fe 0x193e17788570026 0xfac515c2810efd 0x16ea544c38b150b))) (q (q (w 0x28b424d8657099e 0x2a0451f8814951b 0x1e342d88a8c947f 0x13b42748a3f1496) (w 0x7bc43f857d0b7a 0x1034302864f0026 0x15f45318a648b63 0x4e00985b110fe)) (q (w 0xec42d8c6c10db9 0x28fe38f87508c9f 0x21b2531c6b30df5 0x1c0446c40138026) (w 0x189c1f98a5a94cb 0x2a363858a8194ca 0x1840b0803f04c9 0x2a4631383f2951f))))) (q (q (q (q (w 0x1db253ac70514e9 0x1e923b6c2f50e3a 0xcf23d2c4f50ece 0x24ca549c31f06da) (w 0x101c5134a958dfa 0x2a6631e8932952f 0x96e0b0825b06a9 0x296a546ca8d1099)) (q (w 0xf344ff4a9b8dfa 0x1c141b683f90866 0x5240a0800e953b 0xacc158834e953f) (w 0x2a8e15983509543 0x16c2552c28f0dc1 0x81453a45b18756 0x2a9e02085e0840b))) (q (q (w 0xd02554c63d1105 0x19c5184aab879e 0x1a8c1e78a809463 0x2ab626785dc9503) (w 0xf3c5494aaf8996 0xfc5534a938d46 0x101c35986f4954f 0xf641a84ab18d8e)) (q (w 0xffc54888189567 0x2ad63518a5b11b2 0x19b255bc39507d5 0xf3c5464ab98c7a) (w 0x2a3642788410d46 0x216a55dc76b0f7d 0x217255ec6fd0e02 0x2af655e88850e0a)))) (q (q (q (w 0x17b255fc63d0ded 0x2b0631e860b08c6 0x6aa561c4071035 0x1c42404ac58752) (w 0x29fe18f8a7e958f 0x106a018c031001d 0x261a564c3ab07ba 0x741324acb80c2)) (q (w 0x38c068852c959b 0x1d3410f8a8e959f 0x2a3e3b487650e3e 0xe9452d88ff0dc9) (w 0x6fc20d86c70dfa 0x2b4e076816295a3 0x1a8c568812900c2 0x2b3c54785b110fe))) (q (q (w 0x21240fc8a310652 0xb8c16c887d14f6 0x147c2d34acf83f2 0x43411b879f0d06) (w 0x106c5178351071e 0x2a3c3d783db0632 0x2b3c3548a491496 0x16dc2de84c71462)) (q (w 0xca40fc82d905c6 0x212435d8a9c8b4f 0x188436c4a2f90ae 0xbd454784eb0d82) (w 0x2a961498aa4951f 0xb6c4bc8a3b14e9 0x28ee40a82d7055e 0x2ad253acaa5151d)))))))) (q (q (q (q (q (q (q (w 0x29d443f83cf0e16 0x16f442b83291476 0x1c5c3b78a4b0f7e 0x21f45178acb1492) (w 0x14aa51dca3105ae 0x96c24d8681094a 0x292c51d810d1472 0x16f42638a2f0d52)) (q (w 0x7bc43e82d70b6e 0x96e009857f0b4e 0x1bd437d863d0e21 0x28be35d8a7e8b4f) (w 0x28ee359863d0be5 0x24ca524c3bd083d 0x189c46c4a4b8c82 0x292253ac6a307a6))) (q (q (w 0x1bf445f4a7f83f2 0x2a6c43f48bf8d46 0x4c43e8a7f151f 0x96c0fc841d07b2) (w 0x12a4448425b90ae 0x131c5208a7f894a 0x29062be85bd0b6e 0x1c145208a8110fd)) (q (w 0x1e643de86209483 0x7bc520887c9503 0x1532009c01304b6 0x16da12dc6fb06be) (w 0x1a6c12d4a418afa 0x28ec31e85ed0d2a 0x277c2fb86b704ae 0x1ee4300887b08c6)))) (q (q (q (w 0xb8c3b440138026 0x93c2f7425b85b2 0x1bf453a424f8c7e 0x2a7418389fe9477) (w 0x2a7638286b507f2 0xfb2009c01310d9 0x1a6c2f64ab58efe 0x182c231863d0a9a)) (q (w 0x2b462ad8546959f 0x29d456ac90d0de9 0x15aa56bc6c70dfa 0x147c295456b8332) (w 0x1c141f989fe95b3 0xbf41f989ec95b7 0x268a4f6c705060e 0x18f44f6860b0c7a))) (q (q (w 0xb445084add8e0a 0x2b7e53a8a5b1266 0x2a1c5308a310e31 0x8c61188266950f) (w 0x295a570c40913fd 0x51c4664a578a3e 0x2b9627585bc95c7 0x2b9e18382fd0511)) (q (w 0xcfa53aca7507e5 0x112c2a64ae98d32 0x17c2576c10315d7 0x128a577c54d0d36) (w 0x1ab45344af188be 0x2bce222849294d3 0x151257ac3bb083d 0x11242474af788c6))))) (q (q (q (q (w 0xa42444af9920e 0x11242444afb8922 0xb6016833c95fb 0x24cc57fc2d10c95) (w 0x140c2454b0194b6 0x3a042c085088a 0x11242454b038a4e 0x2c1e18f8ae2960b)) (q (w 0x2c2632184090de5 0x582585c0ed135d 0x113c5564b0d88f2 0xc0c17c8288955b) (w 0x2abe55785ba961f 0x1884221878b0f79 0x14b414d801f1623 0xf7c11d83509627))) (q (q (w 0x8f41aa4b158d5a 0x1d9438f8159162f 0x13142ee4b198ed2 0x30a557caaf0992) (w 0x16ea011c0c50046 0x1acc5604b1b8b3e 0x2c663568b189583 0x19dc37d86310bbd)) (q (w 0x2c7635286dd0d7a 0x11ba36dc3b70db5 0x17962f28b1f89ae 0x16462ca849f0b21) (w 0x1656003873b0249 0x2b2590c1f51309 0x74e0e981d1059e 0x612591c07d001d)))) (q (q (q (w 0x26d2592c08901fa 0x26d638383f3079a 0xd0e38686a30685 0x2c9e21c82c712f1) (w 0x10861fc86b50841 0xf244fa8ae71429 0x1c3421049cf939e 0x18f44f64421841e)) (q (w 0x4d42a349ed8d62 0x4ec2a34b298aa2 0x10cc32f8a649657 0x197e4c5864313ea) (w 0x273a596c7011315 0x13b42dd470b8e16 0x18cc22785dc939f 0x2cc61f98434965f))) (q (q (w 0x4844ec4b33941e 0x5fc0248184966b 0x1c4c3c28442966f 0x1be637c86fa9673) (w 0x10d259dc3f906c9 0x2b40ea4b3d8e02 0x1be634c86f8967f 0x278a5a0c6031055)) (q (w 0x50c00749e385a2 0x1aac447413d827a 0x197e53a865e8287 0x1c8a5a1c05304a5) (w 0x148c5a2c1090226 0x10ca291c79d0936 0x1d343ce4b478542 0x1bd44f189569693)))))) (q (q (q (q (q (w 0x20b25a5c90d0dee 0x14243374b4d9182 0x2d461798656969f 0x2d4e1dd8aa5083d) (w 0x153c5aac5090b99 0x157c2b1852c96af 0x2d6608a853c8ac7 0xd4a471c37911c5)) (q (w 0x14c25adc3130d52 0x1bda5aec0ed0afe 0xb4c0ea4b5f8c86 0x77c2db4b618dee) (w 0x153c2e24b638b3a 0x143c2e54b658a12 0x191423085ec96cf 0x18f437844618d62))) (q (q (w 0x190437b4b698d62 0xdfc100817e96d7 0x2dbe048818096db 0x2bf246ac6b711a9) (w 0x1b1c5844afd95f6 0x2dce27e85cc96e3 0x7525bac20f0869 0x2340bd4b778812)) (q (w 0x7a42db4b7983fe 0x2df6176841c96f7 0x2dfe2a180550a8d 0x2e061f081e90839) (w 0x1bd25c1c0530a91 0xd4a57fc6f115fe 0x10c25c2c6a90cf6 0x1a5c5bf4b8787f6)))) (q (q (q (w 0x83c2e44b898d1e 0xdec0804b8b8e1a 0x106a5c6c18302fa 0x3725c7c3e103c6) (w 0x4bc07d83230a4e 0x2e46161866a81bb 0x15ba5c9c0df02f9 0x134c37b4b958d9a)) (q (w 0x1adc23185f2972f 0x2e6e2928b7e9733 0x23525cec2ef0cad 0x13e43364b9f8a4e) (w 0x2dc637e8b709743 0x185a56fc6fd15bd 0x11bc2a14ba384ae 0x2e9e2928546974b))) (q (q (w 0x124a5d4c6c71371 0x92c13a4bab8a12 0x2ebe03e8182975b 0xdd43854bb1826e) (w 0x2ece1fc83608e17 0x6025dac24b06cd 0x14fa014c029005e 0xc441984bb7873a)) (q (w 0x2d1e5a388d89773 0x19d25ddc2ed082d 0x101c1b546758d6a 0xdbc19e4bbd8d6a) (w 0x2f0634f8bbc977f 0x15142a3846d1605 0xbdc4704b038d6e 0x2f0e35c836291c3))))) (q (q (q (q (w 0x11225e2c51d0a79 0x1ac42f64bc7805e 0x17ce35885f29793 0x1f622fdc5fb165d) (w 0x24c2597c1fb03d2 0x8244f9493183f2 0x1c8a5e5c70713e7 0x25f25e6c0e701f2)) (q (w 0xab4061497d8afa 0x162c2928916979f 0x2f461d08196922f 0x1a5c34886ff0de9) (w 0x13dc27f84a297a7 0x17fc301888097ab 0x27c648689f097af 0x1b8c155839d0511))) (q (q (w 0x76444c4bd98dce 0x1f0e3e1833097b7 0x7425eec6b31365 0x15442a24bdf97a2) (w 0x29bc10e4be18276 0x1d9438f874d0246 0xa643704be38ed2 0xb4c26d864a97cb)) (q (w 0xf045f2832e97cf 0xd54021853c97cb 0x77420d4be98246 0xdbc07e89ac97d7) (w 0x92406d814c935b 0x2fb60358162829b 0x1b925f7c69f067d 0x1bd25f8c58d0c5a)))) (q (q (q (w 0x1ac44c54bf38d62 0x1cb403a4bf58c7a 0x186c1d286ea97ef 0x16f432c841f0ae2) (w 0xbcc27981fb17f3 0x1a842f4854c97f7 0x2ff634b854c8bd3 0x1a5c2a34bff8df6)) (q (w 0x300e1e683f29803 0x2542602c37d16f1 0x13bc2de4c078afa 0x2e1e1008b869813) (w 0x2712605c1eb02c5 0x2ccc507897907e6 0x4dc03d817a938b 0x2cce3208ba0941f))) (q (q (w 0xd8a5d0c22304f1 0x15542e74c0d864a 0x244e1d289128b9f 0x155a4cec5551339) (w 0x303e0bf817b0122 0x1722541c57b1505 0x190c4fa4c118406 0x3056048817c9827)) (q (w 0x61260bc44b091d 0x2e7a60cc37f010e 0x154c46a4b9f825e 0x306e28785cc91ab) (w 0x1af437a4c1d841a 0x2f1e25d8bc6983f 0x2e7a5fac6fd17e9 0xc3c1024b9f8aa6))))))) (q (q (q (q (q (q (w 0xc3e1bb8a0e840b 0x2b3a3e3c6af0f8d 0x1abc5ac4a0f8d66 0x1eb638087ac959f) (w 0x2b5a510c6851441 0x1ac456e4ad78d6a 0x2c063598b0095bb 0x29d24e2c7051389)) (q (w 0x1a9c5e24a758e0a 0x2f163578be896b3 0x2d2a57ac2eb15e9 0x1adc2f44b4b8d6a) (w 0x169e35885a68bd3 0x145a32fc7050cbd 0x29fa28bc519093a 0x1acc56f45198b0a))) (q (q (w 0x197e351865e94ff 0xbe247802f15f1 0x126a56fc60110f5 0x38257cc5730af6) (w 0x24d43fc40e181d2 0x6bc42040e99376 0x24d637f8932835f 0x15624ddc70316cd)) (q (w 0x2d9e2e485cb0a12 0xd4254bc6b5152d 0x177a5f4c38b071a 0xad4159897392e6) (w 0x308e08a815e9843 0x2fce363870117e5 0x309636386b50d41 0x162c613c58d0945)))) (q (q (q (w 0xaac5ec89fe9853 0x236c37189330c86 0x30ae3638a4b1852 0x14b260ec5511839) (w 0x275c40d4c2d8cfa 0x30be41f8805109e 0x402618c4b70c59 0x24da080c00d0012)) (q (w 0x50c29b810908ae 0x30ce3d485a48287 0x114429e4c358eea 0x14942a646ab8d56) (w 0x15dc2954c378d66 0x30e63918b390936 0x30ee08d831b06a9 0x30f62c289630a55))) (q (q (w 0x303a61fc2bb0c75 0x131c2404c4186fa 0x87a4a5c44d1296 0x3ec0bf4c43851a) (w 0xb341384c45825e 0x27e64fc887c988f 0x1bea624c5830fd9 0x4ac0074c4b8c8e)) (q (w 0x77c0f987d8989b 0x13cc2778866989f 0x14c42208a1898a3 0x314e36b861d0a5a) (w 0xd8262ac6b30a99 0x195a62bc3f706e6 0x1bd262cc2b10576 0xa4c5214c5b87fe))))) (q (q (q (q (w 0x2efa62ec6510cae 0xfc0934bbf863e 0x151262fc35306a2 0x1512630c05300ae) (w 0x26ca631c049009a 0x7424d9c6b708c6 0x1e5c22e4c65840e 0xc543744c678e46)) (q (w 0x141c27e84a28dd3 0x141e37f8a9689fb 0x31a608781e302c1 0x31ae38f875d047d) (w 0xd9a636c4ed10bd 0x2f3424d4c6f913a 0x31ce389872698e3 0x195a51fca3f0439))) (q (q (w 0xf6c12d4c7589da 0x24fa63bc41b083e 0x19fc2ef4c7989da 0x5042a34c7b86aa) (w 0x2cb263ec5270d76 0x9c1394c139826 0x183c2f74c7f84ee 0x17ca640c69d0d26)) (q (w 0xdc44f34c8392ce 0x4ec1ba836493cf 0x1512642c69f0d22 0x28fa643cb0308de) (w 0x32261978331003a 0x572645c37b1649 0x17c2646c1e3021e 0x323e35b824d08da)))) (q (q (q (w 0x32462cd85970f39 0xd843e682430e49 0x162407b898e9927 0x325e48686fa992b) (w 0x24da64cc3b51329 0x3d40728c9b887e 0x113428e89ef0a56 0x1ae45da4c9d88a6)) (q (w 0x327e2be8b7a976b 0xc4c357811506a5 0x1e743c9845c9943 0x328e09d83668f27) (w 0x32960c180d50309 0x1532653c2371281 0x7840b04ca98d16 0x32b6079815e9957))) (q (q (w 0x99a657c61f11d1 0x2d0c1b24cb1846e 0x1ac43794b4386c6 0xd543408ace9967) (w 0x2cb63588b2c996b 0x24da65bc13b0305 0xecc3b54cb9898e 0x1a341b14cbb874e)) (q (w 0x2e965bf8ba4997b 0x32fe1ec810306d5 0x2702639cc7300e9 0x10724e0c45b0246) (w 0x1d343b24cc183f2 0x1afc2bb86d89987 0x14b40818b92998b 0xd825c9c51d13b2)))))) (q (q (q (q (q (w 0x4d42a24cc78276 0x2e0e02b8b829993 0x23a2665c05708dd 0x15f44b84ccd8c6a) (w 0x4d44e38b02999f 0x146c29649c78406 0x146028846e99a3 0x2b62669c10702b9)) (q (w 0xc5c0944cd58aee 0x1d9411a871899af 0x336e177841899b3 0x337635f855f0db1) (w 0x195c66fc2930ca1 0xe6e18a839a99c3 0x32d2671c57b0b79 0x32d608a803b0072))) (q (q (w 0x30f2672c0430e45 0x19dc2ef4ce78a3a 0x33ae037848099d3 0x1c622c0c58115c9) (w 0x28f462f4ae58246 0x2dbe2a98b6e947b 0x252262fc4770a55 0x1c62676cc990d02)) (q (w 0x44c0af4cef81f2 0x10c1334cf180c2 0x195a679c45d0076 0x106267ac4cf098e) (w 0x14f267bc41d033e 0x33ee4478cf98996 0x1da267ec6ff144d 0x1c7c15b838b052a)))) (q (q (q (w 0x107420f826704d2 0x54e0a981550226 0x2d14391845b0a79 0x146430e865899ff) (w 0x110c2af8ad89a03 0x30aa681c78d0936 0x21cc43f86a30d6a 0x15843414d059092)) (q (w 0x342635c8a989a0f 0x15dc685c6bf0db9 0x343e3d585a49a1b 0x215442085071019) (w 0x34441e788b69a23 0xe4418e48b78d46 0x9a415882408723 0x142c2e54d1384ca))) (q (q (w 0x210c3ef88470e1a 0x345e030815e9a2b 0x99268cc5a3116d 0xffc5f94d1b8086) (w 0x87c13e831c9a3b 0x158468986831a3f 0x113429187570ea2 0x1c5c38f879f00e2)) (q (w 0x42408a8b451672 0x348625585370226 0x2ce4691c1ed1461 0x348c6904d2588a2) (w 0x147429b83291a4a 0x215c25581130212 0x1474353852d0a5e 0x9ec1204d2393b2))))) (q (q (q (q (w 0x344c621821f04ce 0xa541f684169a4b 0x310c10f827d04f6 0x348e0768d2287db) (w 0x29f421d870d1025 0x230253ec3cf06da 0x349e28e852d0ae2 0x42469084511671)) (q (w 0x348625585370226 0x213c40d836d13f5 0x34a63af8d1293f7 0x99411689ef13f5) (w 0x349c69080190042 0x40c194852d0a5e 0x1a9c4ec810f022a 0x348669180ed0a3a))) (q (q (w 0x2ce456384c70935 0x348e29a8109168a 0x26bc693cd1110b9 0x16b4087811503da) (w 0x33c42558d231462 0x1474296852f0ac6 0x29f468a4d2b9a42 0x34ac4d781eb13f6)) (q (w 0x75c2d6822d05ae 0x84518826504d2 0x43c69184410032 0x34842b18103022a) (w 0x14bc255857119e2 0x24fa4fdc51d0a5a 0x57c265807100ce 0x158c25589fb0a7a)))) (q (q (q (w 0x1474353852d0a5e 0x12942de49fb9a42 0x34563db868294fb 0x1c7c3ab87511a49) (w 0x1a8c43f4d218e2e 0x32c462182649a57 0x1c7c6338751046e 0x34be460884e9a5b)) (q (w 0x34c61328c4304cd 0x2ce24fdc0ed13f5 0x24fa699c01908ee 0x57c265801908ee) (w 0x223c2b18d358a7a 0x1474296852f0956 0x27ee4fd8826911f 0x20da69bc8cd1011))) (q (q (w 0x20bc404883f0a0e 0x34ee1da83349a73 0x14dc22685790a45 0x44c0848b390a3a) (w 0x14bc25586a713b2 0x2032291c51d0a5a 0x20f269ec8411196 0xcd441b87dd1376)) (q (w 0x34f40fb82ef082a 0x99413481d7045a 0x148c00c80211462 0x1474296852f0ae2) (w 0x276408781150206 0x1c0c177883c8fbb 0x1a6420386f502a6 0x202441b8d370d26))))))))) (q (q (q (q (q (q (q (q (w 0x3cc0788831105e 0x45408183870fba 0x27ec4ec810f0212 0x1a645de415382a2) (w 0x8b438386b518b6 0x20bc40488371a62 0x1d4429180f302aa 0x42408a81030e3e)) (q (w 0x148e4ec810f0226 0x1f7641c81a30669 0x1f7269ec6b506d5 0x28c4296852f0042) (w 0x14740a9852301e2 0x348c69a415393f6 0x14bc255856319e2 0x54c353851d0a5a))) (q (q (w 0x1f7607988388a47 0x20e2291c9fb0a46 0x17746894cf193f6 0x23a43b084cf0eae) (w 0xa3c13282690562 0x260419a867f062a 0x8429a826919e2 0x158c611815f0956)) (q (w 0x3c4033852d0a5e 0x1a9c0a985230002 0x129459c41538a3a 0x14744a488388a47) (w 0x33c60fc85bc9847 0x54e0a989fb1845 0x2ec400749fb904e 0x20341b88203164a)))) (q (q (q (w 0x32408d81191082 0x1fd428387ee9763 0x2d9e3818b669847 0x348e4218507101d) (w 0x34d642389d71025 0x21041b888c513d5 0xdc44f54d3f90ba 0x203437f8c109a83)) (q (w 0x182c40b4c1191ae 0x173c28482030912 0x12dc48f4d438aaa 0x15546a189e10f92) (w 0x351637f86c70dc6 0x219443386b11531 0x350a54cc6ff1a8a 0x1d646924d438e06))) (q (q (w 0x35163b3879d0e92 0x1d7c391811b1a49 0x2ec26a3c49b0ea6 0x2ec659c885111ae) (w 0x3526341834b1a61 0x11dc22885791a8d 0x12ac4188bb1089a 0x1d7c6924bb18082)) (q (w 0x1d7e2e9879f0e92 0x24fa5d8cbb110a9 0x351e25584570af2 0x1b141f6827f14b1) (w 0x1d434182ed03e2 0x117469287a30932 0x1e2c067851d1a8e 0x10459c811b0232))))) (q (q (q (q (w 0x1e143c787550ef2 0x110c3c6872d0ea6 0x15846a243ed8956 0x3484067875f0d06) (w 0x1d442b08d488933 0x1c7c24d872d8f3e 0x114424c811b0e46 0x2ec41f6844d08ee)) (q (w 0xfb602084ab0a3a 0x217460881211a7d 0x1266081883110aa 0x212452cc3711235) (w 0x15862b086830622 0x7740c583dd0389 0x1ce439b8125013e 0x27e3ce849b11d2))) (q (q (w 0x9942ec8d290f3d 0xf740c481c48e6f 0x1d84390812503ba 0x115c68987570eba) (w 0x1cdc2b0809f099a 0xac402081030a3a 0xb8c1768265045a 0x1a8c54c409f84d2)) (q (w 0x350c442456185de 0x21cc177856110d2 0x27c1a28b35046e 0x9a413284991072) (w 0xc22080190042 0x10f42b889d907da 0x1a9c29b844b0956 0x87c131409f8a3a)))) (q (q (q (w 0x2ce4010826487db 0x12666998451046e 0x1586220844d126d 0x14b429789ef013d) (w 0x27e4fd87ff0a3a 0x1584391871f0e59 0x1264699851d0882 0x1c8625580410236)) (q (w 0x2eca396c99b1a5d 0x1cb4417873986ea 0x30bc45b8d388e5b 0x310c3a487130232) (w 0x10413382650042 0x30bc4608d388ec3 0x8b43b08d330232 0x12ac2b881030e5a))) (q (q (w 0x10ea3b0c40d0082 0x23d245bc3cf0e1a 0x83c45b881b0e0e 0x230443c4a9986f6) (w 0x15545c54bb19532 0x2ec441b8833107e 0x2ce4010826905ae 0x2cd408d87211a66)) (q (w 0x10425585710ec2 0x276428e86a70a6e 0x10ec60184388e43 0x27c4f787208ec3) (w 0x14b429789fb0ffe 0x8cc474409f8a3a 0x275c40c472188ae 0xe3c3414b8b909a)))))) (q (q (q (q (q (w 0x1cfc00181249767 0x15cc2558af9127e 0x2cee1ba8b3a8e7f 0x1474296857f013d) (w 0xfbc1fa8288813f 0x24da601c36507eb 0x34a607a85790b0e 0x9a2566c0151599)) (q (w 0x34fa6a1c015003a 0x276408185710b12 0x11346944d3f8fee 0x351642a85711822) (w 0x2cd46a2858910b9 0x32c42a87f71a7e 0x147435385370082 0xc7c52c4d3f93b2))) (q (q (w 0x1d26a2c84f14b3 0x90412d8267017a 0x115c0e283e307ba 0x34a426284cd089a) (w 0x1c5c38f87290eae 0x6840d3819b0b2a 0x14dc02080cb01ea 0x1d64ec851d0d4e)) (q (w 0x906101820d0fb1 0x1a0c69484570f3d 0x105c1ed83490f6e 0x15e40d481a10a3a) (w 0x3d438f87230b12 0x31da394c0410196 0x3d438f81a90342 0x147429b80410196)))) (q (q (q (w 0x34fc03a86a713b2 0x2e4a0d4c09f13f6 0x14ac02d847711ae 0x235e28e86a70a6e) (w 0x211c1bd820f0685 0x1d921a1ca930fea 0x83c45b4d4785b6 0x2c8c2ab4d4986f6)) (q (w 0x2e1c0bf817b044e 0xce46a488130402 0xf3c1bd833d0646 0xecc19a4b238d46) (w 0xa3c19a4b878432 0xa4c1344d498432 0x353600f8d209a97 0x83c0bd83751091))) (q (q (w 0x2124385887c9a9f 0x11dc2288d128e17 0x354e05e8c729aa3 0x1d646894d5584d2) (w 0x1c8613287650e42 0x20523accd511671 0x354642488730a0e 0x2cea6abc5050945)) (q (w 0x15e42b04d598d6a 0x356e255821b1672 0x12ac38b87570eb1 0x14dc020852d0a5e) (w 0x1d5e4ec851d0d4e 0x352415885790e41 0x1d5c00c826504d2 0x12ac6ad8333062a))))) (q (q (q (q (w 0x14dc020852d0a5e 0x1c864ec851d0d4e 0x1e8a3abcd5110fd 0x1d6622684510f32) (w 0x11343ac87991a29 0x35263d186829a2b 0x1e143c584570d8a 0xeb468a8443127e)) (q (w 0xc5c19889f70af2 0x14bc25587210006 0x147435385370a5a 0xb743b246c5813e) (w 0x12c431142e785ce 0x16142bb879c8e43 0x351e1728d469ab7 0x21cc3ff8d4f10ad))) (q (q (w 0x235c3fb4d4f80b6 0xac4639826491af 0x357638c87651a8e 0x1d920d4c1a91071) (w 0x99a6afc3dd07c6 0x71404e82b918e6 0x105c1d481990eca 0x27638c8d5f03ba)) (q (w 0x66c69484cd0389 0x11dc6a6419b8342 0x34fc41842b988a2 0x1b041d886de9a7f) (w 0xc7c4f2833c8763 0x354c1334d4d86e2 0x358607b86c49aa7 0xae46b1cd290a55)))) (q (q (q (w 0x106a6b2c51d089a 0x2746af825b0752 0x2760ee871f0e32 0x2746b3c2e314cd) (w 0x104065859503ba 0x276428e86a70a6e 0x7c03a852a813b 0x32c4fd8d65013a)) (q (w 0x1a9c29b80410d8a 0x1d66b089d90a3a 0xacc1f483951a91 0xe44396822d1aa6) (w 0x1ffc26284cd08ae 0x69c0d08d290336 0x40c2b88d3f0b12 0x1c643be871f0b2a))) (q (q (w 0x147429b80411aca 0x2764ec80cb0d4e 0x76c05e81bb0359 0x1a0c2ec826718e6) (w 0xc743708c670f66 0xa5c24a8497094a 0x2ce413e82950532 0x1d443918595043e)) (q (w 0x66e28e80410e3e 0x66c0818d4f04d1 0x1c7c3a88c428337 0x1ecc39b86828377) (w 0x35746a38aa518e6 0x1c7c38c8723063a 0x34c42ed86508bb3 0x1c643b88c7305ea))))))) (q (q (q (q (q (q (w 0x1cda396c71f0ea2 0xe3c0e286830166 0x76c0d6838b071a 0x9f413f81890e5a) (w 0x12b42578c670bb2 0x2ce424a8497094a 0x274295819b0376 0x32c06f85951aca)) (q (w 0x147435385370082 0x1b144fd80f513b2 0x341a03ac0751ac2 0x14bc25585610f46) (w 0x1a9c28e83130a5a 0x12ac59c409d88a2 0x2172059c52d0a5e 0x62642a87f71822))) (q (q (w 0x66e07c821b11c9 0x1c7c28e809d0165 0x46c09180f70336 0x14ac25686e08377) (w 0x71638c8d5b1872 0x21f443d8a0d1029 0x9a423b8d6283b7 0x31cc0f881ac8bb3)) (q (w 0x125424b8d2d031a 0x1a9c394852b1672 0x1c643a081210a3a 0x1f4a362c1230236) (w 0x2e4c1bd88370aaa 0x75c46b87ff02f6 0x14ac59c84a51aa6 0x34a42eb823700b6)))) (q (q (q (w 0x40c6338d2d0146 0x147435385370242 0x46c38c873301be 0x316a396c9d90246) (w 0x202441d87378d62 0xe561ca86828ee3 0x2c8c43c48d786a2 0x28363fe8855106e)) (q (w 0x1a0c0fe83990359 0x2ec1a6834b0832 0x14ac23b84751a62 0xa5c13d80a31a52) (w 0x1ccc2ec821f052a 0x1d4438c87470e82 0x1b0c2b040bb8e3e 0x34c41a5868304b6))) (q (q (w 0x6a42958477087e 0x1e8c05d8751081a 0x27c226871f08a2 0x48409185370376) (w 0x27ec03a89d90236 0x6b22ecc6a70a3a 0x351c147829103fa 0x1a0c1cc86c30eca)) (q (w 0x1584698822f0696 0x34a42958477087e 0x11443d180bb0bb2 0x6ec04f8121089a) (w 0x1d0428e86a70a6e 0x1c7c3a887190e8e 0x276409189fb0236 0xa5436240bb80ea))))) (q (q (q (q (w 0x2ce41318765095e 0x14ac1a683df07b6 0x1474353872919ee 0xa46091811b0e32) (w 0x1cb411b827b07d9 0x2ce424a84af18ce 0x1d4428e86a70a6e 0x2764091811b0e3e)) (q (w 0x1a0c13e87b28bb3 0x35543d1834b043e 0x131426684571aa6 0x69c2bc81a11a52) (w 0x14dc14885d90a56 0x1d44391851d0d4e 0x2764091811b0e3e 0x14ac24a8b38834f))) (q (q (w 0xbb463981a91a5a 0x69c091811b081a 0x14dc0dd809f0176 0x1d44ec851d0d4e) (w 0xe4c0d641a993f6 0x351c18c8be906a2 0x34b411b8c73016a 0x2ce424a84af18ce)) (q (w 0x1cda05ac7190a52 0x20ec41f86c70e0e 0x1ffc54c84571012 0x2d42958d3f1a52) (w 0x69c16b81a9141a 0x46c08185330176 0x27ec06f81230242 0x1a9c29b81bb013e)))) (q (q (q (w 0x2ee03a89d90a3a 0x147468686bf0ad5 0xf141f641a78b12 0x125467981c5046e) (w 0x69c64e8b39016a 0x27c05d85890a56 0x147435385370376 0x1c7c3a887230f2e)) (q (w 0x276409189fb0236 0x19ec36c40bb80ea 0x27c07a80ba834f 0x276435385370376) (w 0xcc203ac51d00ea 0x158418b8d151766 0x252205dc51d0eb2 0x1c2c3ff41a98a3a))) (q (q (w 0x6a403a41bb90ae 0xa464608838838b 0x16da1c9c57f00e9 0x12942da43ed83ea) (w 0xae42ca8b3903be 0x1316020801f0196 0x2af441c88f310ad 0x15ae1bd8838899b)) (q (w 0x37c42b87ff02fe 0x155c2da81d70206 0x16a4299847308ea 0x14ac353853707da) (w 0x27c1c989d90a3a 0xfb64fd8075038a 0x34b42da81f318e5 0xfb459c8495094a)))))) (q (q (q (q (q (w 0x14dc00f8041098a 0x1a9c4ec80cb0a56 0x27c03a89fb0a3a 0x2fd203ac393038a) (w 0x20ec41e880907fe 0x7161bd8338813f 0x126c391821b1a75 0x35442d18119023e)) (q (w 0x1bfc37e88768727 0x21a426e8cea87db 0x26ec2e785cb0fda 0x6fc5dd44c58e06) (w 0x80c4cf83b50fda 0x221426281d7041a 0x14d41c98879100a 0xc5412d43938ae2))) (q (q (w 0xed464c81dd082e 0x1e6435a8a2707b2 0x21cc6a888490dfe 0x2ee22980ba8b6b) (w 0x16d443f45cf90d2 0x1a9c1c9853d0996 0x14bc29684ab0ac6 0x1bf454b43938a3a)) (q (w 0x16d6424887d102a 0x18f469e804f04a5 0x1bd437b86990c86 0x25241c9404f8d6a) (w 0x120422143938a3a 0x10fc22985608bb3 0x14f408f8bcc8d87 0x147421f86c30936)))) (q (q (q (w 0x15545aa46c581ce 0x168c2d086c48e17 0x101c02781d48d8b 0x3dc1c9404f8266) (w 0x346a1c9c9fb00ea 0x342440b47298076 0x992396c6fd1016 0x1ca429e803f006e)) (q (w 0x1cce10788568e53 0x6ee3ff81bb10e6 0x83c38585cf0989 0x6ec42e880510f2) (w 0x80402741bb957a 0x2174402884f1036 0x21f40dd859d0b6a 0x14bc2b185710956))) (q (q (w 0x3dc55e851d0a5a 0x1d44fd86a70726 0x16940dc84188377 0x1ea42d583b50f9e) (w 0x12ac52187750cb2 0x14b42978563170e 0x19621c9c2ef19ea 0x24fc2e7c4a5095a)) (q (w 0x147407b83928e6f 0x28d21c9c1bb00ea 0x215c3a3c6b507f2 0x47c29e49bb9092) (w 0x24fc39180bb141b 0xcd4198821b062e 0x2dd205dc49b0a3a 0x213c43c83f906ea))))) (q (q (q (q (w 0xe944dd885d100a 0x2a6625585a30176 0x2cea591ca250bbd 0x1ad40998c5b0d32) (w 0x2174402884f1036 0x1a0a54cca991376 0xaec3d182630656 0x290c16e86530c6a)) (q (w 0xeb41df876b0f62 0x14e405d849b0eee 0x2ee255851d0b46 0x21e2195c7011a21) (w 0x2ec195885d0e0e 0x14b429785631532 0x1bfc42a40bb8a3a 0x3dc05d432b8e02))) (q (q (w 0x27ec28e86a71292 0x2ee1c981bb00ea 0xcd20ddc0650901 0x1c8a1c9c219077e) (w 0x46c0694777862e 0x133c2f187a29533 0x27424d822f0d06 0x2cc3918be30f62)) (q (w 0x67454c80070e3e 0x2f14353819b075a 0x12ac18983310ac6 0x86428e852d0a5e) (w 0x18f4659409d91ca 0x1d407b809c8f63 0x96c118409d8176 0x24fc3cc88e900ca)))) (q (q (q (w 0x1eec16c871c8177 0xdc01f862104ce 0x131c267853d173a 0x26da05dc0bb0996) (w 0x12b405d42318d6a 0x1a9c2d88d0d0dc2 0x1b1461940bb8a3a 0x1b1607c893f0eea)) (q (w 0x132c2d181250a79 0x2f34003849b0e76 0x26de07380f90a3a 0x2cee229806508fd) (w 0x27628e89f70139 0x34925aac2370bc5 0x2dd629e86ab08ee 0x2e4e2218723019e))) (q (q (w 0x246a5ddc1dd0b49 0x21043fb83711256 0xdd44e9491b9062 0x2f8c697882e97c7) (w 0x2eec48dc91b0ffe 0x1dd43d485710356 0xbd25ddc265045a 0x106c05c85db18ba)) (q (w 0x16ac2d688bb0a7a 0xe345dd859d0e7e 0x344c13e827f072e 0xc741c8826504d2) (w 0x8422080190036 0x1e145c980110006 0x126c3a8875d0ee6 0xc4435387990ece)))))))) (q (q (q (q (q (q (q (w 0x14b429784ab0ac6 0x1d6c68940b98a3a 0x165439d80210032 0x14f42ee80cf024a) (w 0x2e426584cf0b46 0x1474297867f0d4e 0x33e3a88d1e8173 0x110c26584c70375)) (q (w 0x1ca4067878b0f32 0x12ac05c80050002 0x1a9c296852f0ac6 0x230441b40b98a3a) (w 0x2e2067c87910aa 0x2e604e807513f6 0x34e0c3811901a5 0xb8c12d818b1589))) (q (q (w 0x344c13282690466 0x1c8c01080190036 0x1ea42d281dd01a6 0x1e643ba849b0eba) (w 0x3544617401b8956 0x9a200dc01b0b46 0x27ec00d41198532 0x1d42b180b9013a)) (q (w 0x6e28e852d0a5e 0x1ea42298a0d0b49 0x4960008775127e 0x110c0c3c78b0ea1) (w 0xdc01f84811a62 0x426584c70a7a 0x34c401f853c8317 0x24fc3a8845300ca)))) (q (q (q (w 0x6000818b0f32 0x20bc41883f9144d 0xc7c47988408377 0x1a64349832b0376) (w 0x20fc18f884e8377 0x994116891b0376 0x1c8c00880210032 0x126c3d485a501a6)) (q (w 0x400d85710eea 0x14bc2b1852d0956 0x27ec03a809d0172 0x30ba05cc6a70a3a) (w 0x2e42d18d391a32 0x15c425580010036 0x1a9c296852f0ac6 0x27403a89fb0a3a))) (q (q (w 0x2e61778bf88037 0x6c0ddc51d0e29 0x14f422d8cf28037 0x1ca459d811f1886) (w 0x1e4407280f51a52 0x14743cc87750ea2 0x168c2af85870a52 0x24da119cd510d4e)) (q (w 0x9fe2d085a30002 0x21fc1f68d0510f9 0x1d443ae8b74863b 0x449f83918196) (w 0x168c00f827f0a72 0xbbc2e783978b42 0x14ac3538839063a 0x8ce28e887f0466))))) (q (q (q (q (w 0x14742ca82b90a79 0x34d43fe42b9803e 0x120615c8b38863b 0x8ce43f82331aa1) (w 0x20bc41886c70461 0x21046a687f68b9f 0xcac2e786a30686 0x8ce06f887f0466)) (q (w 0x43cc83910571 0xd0e28e801f087e 0x24fa1c8cd430e6e 0x210a1a1c01f0686) (w 0x39469445cf8e16 0x1d44fd82328bb7 0x14aa119c01b013a 0x2e7417785ab0722))) (q (q (w 0x1bf44188631107a 0x101c54b8a350df6 0x20bc40486c70d6a 0x165c2cd859d0a3a) (w 0x16d417783908e6f 0xe462cb859b0b3a 0x16b436380b90b69 0x14741c8852b0b56)) (q (w 0x1a9c39b86a30b3a 0x1fdc4eb880c8173 0x2cf22d5ca930723 0xdec50b83cf0402) (w 0x16ac3fa880b1082 0x37c35387370172 0x8cc2ce8c2f0b3a 0x27403a89fb0036)))) (q (q (q (w 0x9fc18d80d28037 0x1f4c3188b548173 0xffc35886f71076 0x34e38686c718b6) (w 0xc220849908b9 0x43ba80b90f22 0x1a9c09085a30a7a 0x14b429784ab0ac6)) (q (w 0x191c49a40b98a3a 0x126649d82338d62 0x1b9c37182ab03b5 0x16ae1f686a30d8e) (w 0x2d542d582ef19e9 0x16d626585ab899e 0x46c5264737986a 0x1cde35387368e7f))) (q (q (w 0x230446d849910b1 0x230442a44998d46 0x132c2678b550932 0x64132475b986a) (w 0x1d7661d87230042 0x1a9c41c87370eb5 0x14bc25585710ac6 0x1cde05c851d0a5a)) (q (w 0x23e421a82c512f1 0x1c1c5d8837b07fe 0x40c4428b9d10ba 0x131c267853d098a) (w 0x80c3538c350996 0x20fc40288791036 0x12ac05c8737098b 0x14b429785630ae2)))))) (q (q (q (q (q (w 0xbbc67b40b98a3a 0x7c3618c668e6f 0x1d6c2ed852a8eb7 0x262439f8235046e) (w 0x1a9c090853d07c2 0x26d421a47738a3a 0xf3c3bac37b041e 0xcac42b87ff1177)) (q (w 0x16843b9883910e6 0x21fc05c80df0b46 0x246e01d8d308ee7 0x246c29e4937846a) (w 0x1d2c38b8123046a 0x283604e88389237 0x1d743c7823708b9 0x110c3a98785126e))) (q (q (w 0x76a3c7c4971a06 0x1da439b8a4d8516 0x34c418c8347045e 0x1c7c3cf87490d06) (w 0x7c35387230e26 0x1aac22980e50dfe 0x1e3c43984770a3a 0x159400f86a70a6a)) (q (w 0x19fc55986f69527 0x8dc5aa85e10c62 0x98c526821e958b 0xd2c1a4825b0e6e) (w 0x2b143cf86830632 0x1d2438f87230dfe 0x21cc00f80cb0e26 0x1a9c29e8123013a)))) (q (q (q (w 0x1d42b28a930a3a 0x10fc22e4349813a 0x30ec29e8237186a 0x246c3ca80050236) (w 0xd242d287a90f56 0x27403a851d0d4e 0x7fc0be4349803e 0x1ff440985570fca)) (q (w 0x16c0378c290e6f 0x32c59c84731296 0x62c2da853d0206 0xd2426184950996) (w 0x14743538533003e 0x6c3b980b901be 0x28344fd8075013a 0x157c2c38c348693))) (q (q (w 0x246a526c4cb0b6b 0x157c2d287a901ea 0x14ac526853d0196 0x2e428e86a70ee6) (w 0x14ac2b88a4d0b56 0x1dcc28e86a70692 0x27ec03a809d0036 0x128a1a4c87f141a)) (q (w 0x22ec42c45ab8c8a 0xcac0ed48bb9002 0xb9c08c865483b7 0x30fc3b2828b03b6) (w 0x1a0c6988319045e 0x1c64389879f0e92 0x114c23a84770e46 0x1f042d285650f1e))))) (q (q (q (q (w 0x39428e891b0f52 0x1e3c6874119803e 0x116c3558c3b000e 0x147429a8119046e) (w 0x27c4184119803e 0x1ac42d58934813f 0x13342c6809f1176 0xa540d6409f8d8e)) (q (w 0xb9c131821f052e 0x1bc39b81fd013e 0xc641a58d3100b6 0x159c59c868308e6) (w 0x169424b855d0aca 0x1d143d4879f0e92 0x246c39187190e26 0x2b1408180cb0246))) (q (q (w 0x147429981190a7a 0x37c195801f0a52 0x20240698830813f 0x34c614849881a7) (w 0x252c02d806f0e6e 0x40c0658b3908e6 0x132c0c5853d158a 0xcac04f84c3092a)) (q (w 0x7c06f851d0a66 0x351c146876c813f 0x33cc18c874d1542 0x1b0c5e28729126e) (w 0x147448d87910eb6 0x1d3417340d3803e 0x2f1449b8cf30632 0x246c3ad86c30f22)))) (q (q (q (w 0x14aa08cc01f0a3a 0x2e43b9809f0b6a 0x6c353815300ea 0x27436983490a3a) (w 0x23043b841db84ae 0x132c263847d0312 0x15c4363832b03b6 0x1dcc1a4809f0a56)) (q (w 0x54c03a809d0172 0x95c369801b0d4e 0x132c69441898a3a 0x8dc5628c3b1382) (w 0xcac04f852b0312 0xd243b986a70a3a 0x274369801b0172 0x27e12b815300ea))) (q (q (w 0x98c10b8aab10ad 0x62635183110696 0x1a0a0edc31911ad 0x76c3d98d470312) (w 0x1c8c3698d3118e6 0x62638987490e32 0x7cc63982f504d1 0x9f41c7821f035a)) (q (w 0xd2c34187b30732 0x1c8c3698189045e 0x1c4c3a480070e86 0x196415a863a8313) (w 0x12b425781890ca2 0x126c29e84a5087e 0x1674391875b0f3e 0x1d404f85970b36))))))) (q (q (q (q (q (q (w 0x1f043b7852901be 0x1b4c00d801f1236 0x147412b8153013a 0x46406941898d4e) (w 0x14740c481230a7a 0x1b4c00d809d0d4e 0x1d404f85970b36 0x347441d418984ae)) (q (w 0x1a0a0d6c8091062 0x1e843c081db956e 0x34520fec7910f2e 0x117421f8759072a) (w 0x1cfc29e822f03fa 0x1408d80cd1876 0x1a9c28e81ad0312 0x1674369801b013a))) (q (q (w 0x1d404f85970b36 0xafc1a8418984ae 0x2d542f086390cfe 0x7cc2de41ad846e) (w 0x129421f8c7303fb 0x27c2cb859b0936 0x34c43ae852900ea 0x30ec4e087130e92)) (q (w 0x8dc04e81530d4e 0x95c369801b003e 0x15fc29541898312 0x27c28e818905eb) (w 0x62604f851d0e2a 0x1c8c0fa8a7d0935 0x104c679432b803e 0xd3c252843f0b7a)))) (q (q (q (w 0x48c11a80010a7a 0x147448d87910656 0x1b4c00d809d0d4e 0x95c03a85970b36) (w 0x7c294809f0312 0x1e843da86828693 0x117421f8d14871f 0x14f41ed838f0f22)) (q (w 0x1408d80cd0e7e 0x6c353851d0692 0x27c2cb859b0da6 0xd260c4825700ea) (w 0x1a0a1c7c3191765 0x96c3db841d068e 0xd2417a4347871e 0x1d721a4c09f0a3a))) (q (q (w 0x43d18c77068e 0x16b42bd8af90f32 0x14741a4852d0a5e 0x1b4c00d809d0d4e) (w 0x95c03a85970b36 0x2ce21a3c09f0312 0x16f469884a508f6 0x15fc0fa87490a56)) (q (w 0x126a1a4cacd0e26 0x14b4297857b0eba 0x8dc61d89c10692 0x166c2cb8189068e) (w 0x1474369801b013e 0x95c04e80750d4e 0x3340ed873e813f 0x7c3ae8723045e))))) (q (q (q (q (w 0x1e6c00081898f02 0x166c2ce849b1922 0x67c2de41db8b2e 0x12b443f83478dc2) (w 0x76c294809f094a 0x27403a86a70a3a 0x12b41a341db84ae 0x6c1a18347894a)) (q (w 0x2740a986a703b6 0x1d42cb859b0b3a 0x87a0edc52904ae 0x15f429543498532) (w 0x14740ed887f071f 0xe343b141db813e 0x1d243a785d30d06 0x159466e8d0d0692))) (q (q (w 0x7c00d81530686 0x2740c58729000a 0x1a9c28e825700ea 0x1a0c23b875e872b) (w 0xae406580cd0a7a 0x2740a986a70a3a 0x1a0a15cc01f04ae 0x110c06687850ba6)) (q (w 0xd0c2b282b91872 0x27403a86a70a3a 0x7c12b801b02a6 0x32c2ca42b9872a) (w 0xe5415c8cf90687 0x95c0a9801f00ea 0x34c215cc51d0d4e 0x14f401f8395806e)))) (q (q (q (w 0xe663948c4319e6 0xe641a1845d0a79 0x1ea43d5874b0f2a 0x125424b843f0b4a) (w 0x54c353851d0572 0x7c12b809d00ea 0x6640cf81c28573 0xdb41bd87f48333)) (q (w 0xacc0cc86e08387 0x1d2414683b10e3a 0xf40218d3104ce 0x1ca408f853d0076) (w 0x31cc6a380bc807b 0x6f469087190762 0x1d6a0ccc0cb036e 0xf40cc853d01ca))) (q (q (w 0x129421f84ad095e 0xae42d185a1072e 0x1a9c28e8529003e 0x2740ed801b00ea) (w 0x196201ec25702a6 0x666328863b05ba 0xf40dec5890a55 0xf612b851d0036)) (q (w 0x429e84530f1d 0x1d4353851d0246 0x188215cc257013a 0x104e36c8d0d0536) (w 0x11de1bd88bd02f5 0x98a24cc2091835 0x104c17381990692 0x2741a58d3108f6)))))) (q (q (q (q (w 0xc6412b80750aca 0x1b7c14c8d4a8697 0x34c41178769078a 0xc641a5853d1a66) (w 0x126c3a485650d06 0x1c7c59c87bf0f3e 0xae439187190e26 0x27448d87c100ea)) (q (w 0xae6353851d04ae 0x1f5c2ac87070931 0x2afa1a5c7ef1006 0x20ec41e83ff0e0e) (w 0x215c1a584771012 0x193c173434b8e6e 0x16c037834b19ea 0x2ce408184731296))) (q (q (w 0x132c0c5853d0e32 0x147429980e50572 0x1d40a9809d0d4e 0xf40ed80df04ae) (w 0x25e215cc01f0a52 0xffc37b84350c8e 0x21e4457837b0e0e 0x201442e88831036)) (q (w 0x54c04e82b9107e 0xae60ed809f04ae 0x1e843ca83990311 0x1ea43d587af0e96) (w 0x125c21f801f0b4a 0x1a9c28e82b9092a 0x76c12b809d00ea 0x2c9c3ba4189807a)))) (q (q (q (w 0xae6383837b041e 0x1bdc33886b11002 0x20e41a5c8730e0e 0x1cfc34183d910ae) (w 0x14e413f87a3019a 0x2740ed801f01be 0x48412b815300ea 0x1474353803d0312)) (q (w 0xd2c3d086828733 0x1cfc22e83d90f22 0x168c0698005019a 0xe6421f88570b42) (w 0x48429e80df00ea 0x1474353803d0312 0x95c0a9809d03b6 0x168c0728118800b))) (q (q (w 0x624090853d0b42 0x95c04e803d00ea 0x20e2066c51d0d4e 0x95c04e80cd000a) (w 0x95c2da8074800b 0x1474002852b03b6 0x147400281bc819b 0x2740668495098a)) (q (w 0x15c40ed809f02a6 0x1474002852b0abe 0x1dca066c25700ea 0x54c04e80cd0b12) (w 0xf4002852b03b6 0x1612b80750a3a 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,160630559077679926512202807881830192455687),(2,3837382182326629638165),(3,220453289377796),(9,815204864639705113),(13,6198664512300646842409),(17,7674638256168252850309),(20,7969880750134456926341),(22,9002857885867424759941),(23,8560262138234951344264),(24,108312969494662),(39,77380144610230896709329049),(40,1035941177416278159),(58,756661918311833641),(66,7969916788280344584325),(78,756661917841793065),(79,139095200948265),(89,3025590298257861427204),(90,88307583484549960380177251357384252338604992423313412),(92,20605143542978178544723155567031549972),(93,1393938148159251703798618304680416135249715204),(103,8265132205116064530484),(107,102265185853589),(110,968373436022988947),(112,222652782518278),(116,900803498021822473),(127,10201768071),(128,12080816263),(146,19608060284385271190958241343483715591),(148,25993897505195122300600324),(158,100615985488004),(161,19608202258776616674080447321509773316),(166,529893651406141811864989008023),(167,963870386419851397),(169,756661917841694745),(172,1787959290313760772),(195,2662693),(197,160630559077672497360699140617452072017927),(204,906206264896267624863316426793),(205,30240126869509),(211,68726725247027),(212,6510272565),(214,7423654102639543060800165913223209),(215,7932964725840985636894),(221,6510272532),(225,869296445055221784),(226,7121289988698641997972),(233,62265583384414002768642182),(254,53332488618001),(258,1085473625686139025),(280,140754267152567),(281,139103724904623),(288,1013398437112299536),(295,74357830281905344559374511),(301,1819489987478298665),(319,1315885539964293098377940407242472128505856004),(320,220455974060076),(328,139102986444852),(348,72241619626106456322023572),(357,113260906135695),(371,1783487578738401321),(378,6510231620),(381,106115355779217),(391,6752269527285920596103),(398,8264956549334615441432),(405,1967621539725149485282229760442374),(412,846777897163456660),(417,16321605477540953281576964),(419,4612122918173945667605),(420,1315111018065862660),(423,34088551759894),(427,328780366661976069),(431,105014636109975),(432,855785096552431766),(436,9076653869361651949718),(455,68725986967620),(456,7084373982546374148120),(457,29140078370836),(458,722988416932618113042410954756),(459,1315885539964293098377940407251485375745744917),(461,4501284810151336255514),(472,68726725247035),(490,1135012671898640556),(491,138551150149807),(502,141304223629408),(505,12953575596),(506,106115691372716),(509,106115691282591),(528,9335065917328413089945),(560,1044962122311262409),(576,88307583651812355016475061276149497737593511871561732),(589,224306412503116),(638,123709689569425),(643,139103321907359),(651,1080987069898621072),(652,8389271629),(657,2988696837048477204484),(669,508942496181780497),(671,1153060608667254972),(674,118761685827734),(677,972895730502197383),(688,222855504012178968680335556614),(689,6376087572),(692,7932955736791659724950),(693,106115288473652),(704,563003284902903825),(712,16913268957),(723,9298285040065083605182),(725,131407143452876),(728,68725651284027),(743,633898146196601058428805775414),(748,802216580480057762345920823300),(749,51132525355014),(754,1076488417469587590),(756,619043772936270746787901751446),(761,1071984270166769830),(765,4353940564784773193801),(807,8389361723),(815,9335160519309470924981),(826,137454926880927),(853,463918595878494230),(865,3320805786572240232466),(866,19608060284385271190940225844992712725),(872,74357940935341591244529842),(877,563017030878896181),(884,32989308690457),(886,32989040255001),(891,17181819070),(892,9076653866610255323270),(901,9445818456958035034265),(905,213856219611140),(906,6510231572),(907,216055242866692),(908,218254266122244),(909,9445602263833815408807),(910,213858904293420),(911,222652312633348),(912,1639378441399410732),(913,224851335888900),(914,100617327853740),(916,35667148993257142550298631),(917,3318025),(918,9335137955675493548062),(921,123705863905344),(922,3318031),(924,869295344537772182),(926,1153060608666992819),(927,531472588946726931),(931,16980123831),(933,3219749),(934,3252517),(937,3350821),(938,3186983),(939,68176163815454),(944,9445602261634590834848),(946,217707194990636),(947,213861052039244),(948,222105241501740),(949,224854020571180),(950,33852284393686771224117264),(953,20605143542978178544723155567031607320),(954,77379554359467530802897044),(955,1842001388075270148),(956,3187007),(961,9445872477612233072813),(963,3219781),(964,3252549),(965,3318085),(967,10779734343388153777326980959877744320844797386756),(969,30830929165428868883472390),(970,3285319),(972,222657145061452),(974,217709342736460),(978,33853243727977340482420752),(979,3318097),(982,9334921795542730481829),(984,1153058959735447742),(988,13422633001),(993,18135842856281024290144260),(995,391848905400533023),(996,77380587633871627583455436),(997,32989040254996),(998,828762948696899734),(999,35737685065760),(1000,5503483957),(1001,8486403092793753395252),(1002,77380587615828638147461278),(1005,756683907134595081),(1006,12079800341),(1091,292766964819165215),(1092,35738154885151),(1093,463924093772251215),(1094,1080990366620786742),(1095,531472586463428628),(1096,68726725247044),(1097,69823140833611887920095368),(1098,118761685926086),(1099,35667149065308140458000406),(1100,29139205824534),(1101,113260906021007),(1102,1071984270166614182),(1103,391843406298685460),(1104,17181819091),(1105,531458844581601302),(1106,118761685926038),(1107,972895731106177177),(1108,99516071190662),(1109,689133764974657566),(1110,1013428127551529110),(1111,9297884160865784561694),(1112,68010047175512486482985096),(1113,833250047998459944),(1114,65289115531152180200521864),(1115,76472859994754359898800288),(1116,3505286745255513260062),(1118,869283249036984350),(1119,1139543211641372853),(1120,139102986444981),(1121,1013430876934512800),(1122,1139534415548293293),(1123,105015844110495),(1124,977365238222078024),(1125,828762947891486870),(1126,828762948696793238),(1127,833250047998476328),(1128,833201119059836952),(1129,58035228545009892223819799),(1130,8523364151435908554902),(1132,1153060609204256956),(1133,1139544861244620988),(1134,837769048171552933),(1135,9113790554088039424148),(1136,106115355779241),(1137,77380144655277889508679840),(1138,30240126828564),(1139,139102650900639),(1140,3320765255823988736044),(1141,132507191689388),(1142,77380144655278989490192553),(1143,968384434159108228),(1144,9076626847213796114495),(1145,9445872513898734166197),(1146,9445602261634255151257),(1147,855785096552530070),(1148,1013416029701980302),(1149,824242854582960260),(1150,9445602263833815474336),(1151,1139543212782248119),(1152,77380587606836832189685934),(1153,105007722922016),(1154,833250047327371304),(1155,8560262140434176327816),(1156,105015844151461),(1157,9445872508950931939516),(1158,12819292332),(1159,6641553030194527731764),(1160,72846340790327503502999688),(1161,1153060607592603709),(1162,5839028244),(1163,1139534415481462938),(1164,9445872500154570506445),(1165,65300718874785048486959017633417150468),(1166,4563820564),(1167,9445746394416664535193),(1168,8560158544446727987336),(1169,77380587593332631719485609),(1170,140753999143102),(1171,118207768879236),(1172,7932928714643804045462),(1173,100615582834820),(1174,7969822186295728988181),(1175,45633759518740),(1176,711652310518341665),(1177,140754468913390),(1178,139104731644129),(1180,2140029502323630850052),(1181,139100905971886),(1182,32989040255012),(1183,3320765255824928448516),(1184,531458844581601318),(1185,6644334612),(1186,76473634987712128990462130),(1187,6174687285),(1188,6510231605),(1189,3837314623934776664072),(1190,508960090381426720),(1191,633898146676441616215547707565),(1192,6174728212),(1193,9445818464106941382829),(1194,508942496181854240),(1195,16845750444),(1196,50581091942420),(1197,77380550699847784445903020),(1198,554007629043908630),(1199,563017029805154357),(1200,83015275585556),(1201,563017029805252677),(1202,9002857885867559002276),(1203,1040433780048076967),(1204,4169401049959085973512),(1205,30240126828569),(1206,130300517498972),(1207,563000535318700052),(1208,563000535318700057),(1209,35667370430758767011749926),(1210,137455464202303),(1211,68726725246996),(1212,106115557138606),(1213,68725651431484),(1214,68725986852924),(1215,9002839869819446468756),(1216,29140413874201),(1217,900799097895395409),(1218,6510329888),(1219,247715573369208839),(1220,391848905400434719),(1221,1153060609338491070),(1222,238708374114467845),(1223,563000534983155732),(1224,9076653869361651695667),(1225,135255903658143),(1226,4026966066),(1227,8389042226),(1228,563017031214342189),(1229,106115154485398),(1230,68009493773195773224362132),(1231,76168156455403013445779486),(1232,1153045213624377377),(1233,9445818464106941358256),(1234,3837251556495415623705),(1235,4169292949822187552793),(1236,9445602261634590703761),(1237,9445602263833815285905),(1238,9334876759545986883717),(1239,8389279764),(1240,131407143190700),(1241,1040451924943102153),(1242,68009198656824039009681556),(1243,19608039989595360046114819516798246918),(1244,1126023616330735799),(1245,16979066934),(1246,74356280539203979342659716),(1247,77380550627779194218217676),(1248,35667149065317486306836487),(1249,604180027954741832651149353093),(1250,1085473625417883808),(1251,69823768090473733498855577),(1252,633899656173292975843179880608),(1253,9261364506677715837076),(1254,633897844407967109876635074720),(1255,508960090515644448),(1256,77378373745326616365760657),(1257,869295895434641574),(1258,846777897163235461),(1259,100617461948569),(1260,6308945942),(1261,9445859000898815402159),(1262,9445602261633180622909),(1263,16106987561),(1264,8855256897381701705751),(1265,9076874545743393079471),(1266,9445872480361213518005),(1267,9076622342514455814294),(1268,137455463809135),(1269,828762948898226326),(1270,132506654875825),(1271,8389320724),(1272,1153060608801169580),(1273,9445746393865902293151),(1274,139101174472878),(1275,8389279797),(1276,16107765865),(1277,92365956767769),(1278,1135007166018068534),(1279,1153056760711856300),(1280,1135033556780195901),(1281,1135017062092513341),(1282,824251651749724292),(1283,309519165997544756919897989124),(1284,131954817966121),(1285,1013428127148458119),(1287,1085494518219350166),(1288,1153056756215414943),(1289,68723839262751),(1290,77378373727311667630825632),(1291,106115690315806),(1292,373841655125557252),(1293,4169432588350818648072),(1294,131957301944485),(1295,68725986951200),(1296,77380587620358626188132533),(1297,37387422310420),(1298,31131979875570177766735876),(1299,140754468913342),(1300,9002880406064719110308),(1301,175375997321260),(1302,1837530776884428881),(1303,7932969250889076744342),(1304,22542136057861),(1305,436899747496984607),(1306,139104731275454),(1307,508942496047636512),(1308,53332421115935),(1309,139104395632813),(1310,19607857378574612615203997396513112068),(1311,1623493642813708484612),(1312,68725987065888),(1313,4575283472122610548780),(1314,59929558360084),(1315,1842002486311985160),(1316,68723839205408),(1317,1153060609338515663),(1319,531458844581371923),(1320,968380035039142047),(1321,15089576277628300705796),(1322,1841989291702673429),(1323,6510305348),(1324,824258248752439446),(1325,140754468659390),(1326,131957301944492),(1327,247715573772001300),(1328,17594266624019),(1329,137454927143102),(1330,1139544861982597308),(1331,35737349496864),(1332,3837386691973973729321),(1333,77380587633871627382005948),(1334,972895731106570441),(1335,4353679326865501896711),(1336,14831730708),(1337,1067415241476603984),(1338,1139543209829458101),(1339,139102650900510),(1340,139102649843742),(1341,2147688470),(1343,1139543211305771167),(1344,4132561614353581309996),(1345,62128917159968),(1346,2361467000100271521822),(1347,1787951594202193945),(1348,2361467001749538963486),(1349,8744265654877200973903),(1350,64986478234348858208944182),(1351,132505581109372),(1352,1139543212782264511),(1354,139104731668718),(1355,140754468397215),(1356,26297162090371741957390355),(1357,139104395911358),(1358,132504104657077),(1359,118209782145156),(1360,30239858483222),(1361,4353679326866038972454),(1362,68725651152941),(1363,4353900032388126400519),(1364,1135039613288546406),(1366,35667149065323536305479753),(1367,35667149065323536439697440),(1368,1153060607257665695),(1369,860252403705200678),(1370,14757679017633627095070),(1372,9445818460808339390640),(1373,200664764760108),(1374,141295566585920),(1375,140753663484094),(1376,1085494518957662409),(1377,1135012121739755550),(1379,3837283095438648746009),(1380,562985691508899871),(1381,247720521641435143),(1382,468396903785209861),(1383,391858252256043033),(1384,74357203016034098152145046),(1385,2147688456),(1386,1153058960070598828),(1387,139104395649205),(1388,6174761028),(1389,135256105033900),(1390,1085494517548261569),(1391,15435898921),(1392,9445840983750520176799),(1393,968375087236792479),(1394,14647106637931078631428),(1395,132504104681649),(1396,9261364504478491115668),(1397,1108003719927218247),(1398,1108003719926571031),(1399,74357498235999620187865238),(1400,981902929958609095),(1401,70125667467949770584162437),(1402,563012080190726176),(1403,1040450275608436886),(1404,224306882388046),(1405,8560262142083443769477),(1406,8560262142083645120710),(1407,9445859000902171279566),(1408,9445872508401847296206),(1409,1040450275608019076),(1410,65289669023569476798447748),(1411,968375087236817055),(1412,9445859000902237937823),(1413,8389279769),(1414,2988701341748555882518),(1415,132503634845865),(1416,33853944681730844303654916),(1417,277331515423079926740690706493),(1418,463906499438460975),(1419,4353895502396998729735),(1420,2089231806845254059076751080964100),(1421,436893149621911583),(1422,609123927916993239555825434662),(1423,1076486768202145926),(1424,6510329921),(1425,19608344260406572436115033634510094340),(1426,65289410679069454651039877),(1428,9076811512392851906713),(1429,9076770979996205768857),(1430,1139541563112169662),(1431,711647912471830561),(1432,9445602263833815384224),(1433,9445818460806728720560),(1434,51682885427231),(1435,7969822190145161560199),(1436,2804229396311381688324),(1439,510088726582195969156782882950),(1440,1080956276592681000),(1441,609136019573626447386241253544),(1442,1842020078028251140),(1443,633901773675085733208218075309),(1444,161084493905996),(1445,1153022671958982828),(1446,8117436686677362835496),(1447,77380144848956865694474416),(1448,4169459613797343305745),(1449,563000535318634528),(1450,35667370430758767548620841),(1451,9445818456958974894240),(1452,5839044630),(1453,34088551882774),(1454,6510116889),(1455,140753663148207),(1456,9445588745886496972950),(1457,53332488675359),(1458,9445818456959310553289),(1459,8892344074404803903640),(1460,140754267545831),(1461,140753663287486),(1462,65289115463598185789964436),(1463,64987179224159199817810068),(1464,1139545961829621919),(1465,9445746394416597434513),(1467,788217906391597198),(1468,55616823417926319323906193),(1469,436900847075991583),(1470,292768063391268881),(1471,1108004270019068039),(1472,436884901674221599),(1473,9076770979996205637767),(1474,67624126308374),(1475,292763115857453076),(1476,138003206561927),(1477,8855252391033294995486),(1478,534848433545727921417316532356),(1479,292766964819157017),(1480,77380144857966262831538351),(1482,120960977617050),(1483,140751515803838),(1484,8781695141207319584934),(1485,1108005919353659527),(1486,4169459613797343305769),(1487,1040449724912705683),(1488,70124486732196270763475077),(1489,128108541313065),(1490,74357424381469331744735432),(1491,1108005919353659542),(1492,1139534415212847287),(1493,72846340934460285912645768),(1494,70126220762173494038659208),(1495,65289410679057909309161607),(1498,8523224525002509721750),(1499,9445872506202152755387),(1500,98410317651988),(1502,824256599485046934),(1503,9002857885317668872340),(1504,950360137830490262),(1505,8523251547150365376678),(1506,391858251249369095),(1507,14832672917),(1508,1071984270166999238),(1509,1013428126611865759),(1510,224853684822022),(1511,71636529450430094686429326),(1512,119859586490514),(1513,139103322136766),(1514,123709689569481),(1515,131956831232073),(1516,77380587633871626241040558),(1517,29139138715670),(1518,120411020517574),(1519,65893504545896808691417230),(1520,1013428126947401881),(1522,563000534513369133),(1523,131957436235919),(1524,531458295094239270),(1525,35738289143839),(1526,184665178586120209),(1527,9002961468658854166676),(1528,5192923331761572848959509426045100),(1529,139103724642494),(1530,139104396042430),(1531,123615321494837635043082244),(1533,626473226744648405331644784657),(1534,1130538760830238870),(1535,9076870059187202670742),(1536,1130538760897486998),(1537,74356059178275094828253334),(1538,54710129053215347442876561),(1539,68725987008532),(1540,436899746289025041),(1541,13745237663752),(1542,9076653871010986516646),(1543,554661821920362761248994148500),(1545,9335160519309470974141),(1546,65289410611503914898604180),(1547,8560262138234817019975),(1548,65289115463598735545761925),(1550,9445818456958974501009),(1551,140753998692475),(1552,35667149065299893718212646),(1553,9335065894779699314712),(1554,9335151503865019818162),(1555,1139534415615705294),(1556,139103322218702),(1557,9445872511701321916641),(1558,6644531220),(1560,131957301846188),(1562,3542202753600092471326),(1563,120410953269398),(1564,309509795678681557276859351044),(1565,531472588476825619),(1566,68727664689229),(1568,554661821809682296806736838804),(1570,65289927187903518518485139),(1571,72240106916522971331068040),(1572,1134986277444886544),(1573,1126035162276544687),(1574,716156463525970052),(1575,86871083065377),(1576,1080973868241920017),(1577,309519165997490710974851874822),(1578,118211594469526),(1579,7121267464103569645718),(1580,508963937866604583),(1582,307043285955930541509908742220),(1583,414376250594353161),(1584,118761685573767),(1585,118761685328007),(1586,8301750990182512992398),(1587,30830486416546749686530052),(1588,391848903789715464),(1589,30829305680793252013326340),(1590,7896107245602079424593),(1591,609138438975003848568770707606),(1592,3320765255823652986886),(1593,21761550277852453192908804),(1594,4169459613798484222000),(1596,279803768650400364608279322628),(1597,35667370430758766541848598),(1598,118761685704851),(1599,8560118009301034123397),(1600,8781690621112601616550),(1601,71939646596761015184359593),(1602,7933050317332106633369),(1603,65289927286993155009855620),(1604,18135842874295424141901830),(1605,65289410719601851297374341),(1606,391848903789715476),(1607,8560329705974398263431),(1608,1783478785128718412),(1609,7010591510957923836054),(1610,8389099573),(1611,1126035162746249388),(1612,4362510386),(1613,27203708962205362278154244),(1614,4612100399076968308807),(1615,563003286044024863),(1616,391847256133115929),(1617,74356870835014338048475289),(1618,7969822190145161552008),(1619,4353895506245625225257),(1620,1108020212937572502),(1621,139625333820366856),(1622,29138736037896),(1623,309519165997544756920166334510),(1624,3837386668332997222408),(1625,1153058959534121150),(1626,4353823444801282973703),(1627,65289927187904618030112904),(1628,28715308994614063085436932),(1629,1842007985816510510),(1630,9076901570639759335590),(1631,9076622340864583655447),(1632,436884902143983641),(1633,161082346160172),(1634,8389492827),(1635,7932955736791659626649),(1636,972895730300870809),(1637,1035941177416278183),(1638,279808000370424894123485380652),(1639,563003284097769497),(1640,14160723988),(1641,247715573369307155),(1642,8389353540),(1643,212942009211234776664934236164),(1644,143617668984422448746939432964),(1645,508942496182009897),(1646,68726725271643),(1647,4169459613797343174701),(1648,508967238012370989),(1649,53331683287072),(1650,1842011282874712068),(1651,68727664730189),(1652,4538430527368699109414),(1654,6510092341),(1655,1787958190533656582),(1656,436899746759057433),(1658,508963938873499696),(1659,35738289045525),(1661,531472590289100822),(1662,139104731537598),(1663,1012670619247540833861540921348),(1664,563012082808234032),(1666,9445818432763611316278),(1669,68725651497020),(1670,8389353532),(1672,9334917245206341795870),(1675,184661330094096391),(1681,9335065921169186537502),(1683,7084108223439115304990),(1684,418877647708372998),(1685,16443154556),(1688,88255421988844984502124548),(1689,2804224892711754342406),(1691,55617340021349719260692510),(1692,6641386365669414961182),(1694,855784546461073558),(1696,824258249155092630),(1697,468400752277233669),(1698,76169005104757981714546742),(1704,139094663807006),(1705,9500652770468108066127486679072313332726499426308),(1707,1085491219885859022),(1708,869295345343078550),(1711,1783461190794838047),(1715,35737148137504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076022,get4 s2076022 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076022 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b6436e83c50c41 0x1eec55389690cee 0x1c8c355845100ca 0xf624d893f0ece) (w 0xf2066c19f0dc1 0x165c2cd80e5068e 0x7c2be825700ea 0xf6353851d071e)) (q (w 0x10c410b82d704c5 0xf400240d38672 0x7cc17880bc807b 0x27140518c73110a) (w 0x34c4252843f095e 0x1d24295849b055e 0x34a439189790e62 0x2b34069891b0e26))) (q (q (w 0x8041ff8c3b1382 0x217440d823706f6 0xf400d883f100a 0x14742ce859b0b2e) (w 0x54c04e80750d4e 0x1406f809f04ae 0x28e1c88840807b 0x70c06983a51a19)) (q (w 0x22f450b825702a6 0x2f411c8480817b 0x27403a86a7186a 0x39406f825702a6) (w 0x14742c4852b01ea 0x8e41ca853c817b 0x4663a5871708b6 0x6263fa8a9d1005)))) (q (q (q (w 0x1d42d28497017a 0x39407a81190f52 0x1a9c12b809d02a6 0x8243f740bd8a3a) (w 0x34a0dec8bd0ffa 0x193c30f83a5144a 0x169405e8cdd1a1a 0x1ea42c480df00ea)) (q (w 0x27407280f50232 0x285c0e1851d0d4e 0x2f612b8153037a 0x132c0c583430a79) (w 0x2f405140d3892a 0x14ac069803d000a 0x1d404e80f50b12 0x1474353825702a6))) (q (q (w 0x7540278be6817b 0x4cc20387070dee 0x20bc4048831121e 0x54c05e88370fe6) (w 0x142eb8257013a 0x2a7443b404f807a 0x27245a140bd908e 0x34e18f86b507f2)) (q (w 0x1c1c06985cf1099 0x1ca205ec0bd041e 0xb9c3a68719043e 0x1a9c28e8d01154a) (w 0x2f208cc257013a 0x2f642b81890386 0x243c41987030e15 0x2f441e88370fe6))))) (q (q (q (q (w 0x10fc25683b10232 0x274353804f072e 0x175c12b807502a6 0x3d4072803d000a) (w 0x13e28e85890a56 0x2f64da82b90ded 0x193c1a8863507d5 0x1784267867f035a)) (q (w 0x169208cc23716aa 0x46426584510f1e 0x1f043d4877b007a 0x162429580751236) (w 0x30ec12b809d159a 0x1a9c0278005046e 0x2d46a941198a3a 0x129425781b90382))) (q (q (w 0x9fc1a786ab0a7a 0x2b3403a851d0242 0x270412b809d02a6 0x46435382371876) (w 0x147402785890a56 0x1aac434404f800a 0x6140bd85550206 0x1c4c3a48d3100b6)) (q (w 0xdec61d8acd1382 0x21e43b988af046e 0x6c41f880510ba 0x37c002803d009e) (w 0x27403a86a70a3a 0x1604f825702a6 0x1c5405c403d93de 0x1d428e803d0036)))) (q (q (q (w 0x1412b8153013a 0x6e0fa85bc800b 0x2d4c05d403d894a 0x3940fa83bd0656) (w 0x15f403a85970b36 0xe3c00f8257000a 0x4240404f8a3a 0x343437084ad072e)) (q (w 0x3d42c483bd0a56 0x1d4353851d01ca 0x1412b8153013a 0x2d617786588003) (w 0xd2467b834d04c5 0x1c7c29e874904b6 0x16945e284cb0e26 0x1b7437087a90cf6))) (q (q (w 0x193c1de891b1a1a 0x39407a8a130b12 0x27403a86a70a3a 0x4027800504ae) (w 0xf7c3b4400193de 0x404f887e800b 0x13e01b82668003 0x14ba03aca9d0fe9)) (q (w 0x278c49d409d8bb6 0x1b1c4bf833d192e 0x1ad456a409f8d6a 0x1fd437f86c7118a) (w 0x2e63f987fd100a 0xc7c37f88c51695 0x1fc208cc3710177 0x25e20a9c00113f6)))))) (q (q (q (q (q (w 0x1a1c51441898c86 0x2d2c1188221079a 0x14f20c5c379063e 0xc4c5e241ad8896) (w 0x10ca0e0cbcd037b 0x25e459841898312 0x70e3b082f705fe 0x76e04886111755)) (q (w 0x8e62de8a8318f1 0x33600f8a070199 0x14b412dc0ed0ffd 0x70a15cc51d04ff) (w 0xbfc1f942e78e0e 0x1ffa1a1c4350876 0x441343478fba 0xd362ce88148697))) (q (q (w 0xdfc4e2820f10e5 0x21fc64e80cc8723 0x1a9c081853d0a56 0x8e40eb8c410a3a) (w 0x166c2cb852b003e 0x37c28e85330b52 0x1c1c10780bc819b 0x2f40668872817b)) (q (w 0xd32066c37f01be 0x1c14185839111ea 0x3361bf80cd10fa 0x243a11ccbe51911) (w 0x3dc41c439181ee 0xae41a580cd072b 0xe5e1fc8848819b 0x1bd2066c0cd12a1)))) (q (q (q (w 0x4cc20388cd0d32 0x24344ff43998d6a 0x752209c6b50763 0x101c4668b790df2) (w 0xc3e35a830f0266 0x2382066c0cd10ad 0xce419e87ad0642 0x2382228c6a3079e)) (q (w 0x80447a83430792 0xdfc380880908b7 0x120653a88ec88ef 0xf241f988e10871) (w 0x1256380834307a2 0x12061e787010901 0x248432585e704e1 0x1bc414182ff0442))) (q (q (w 0x12842408a210c5a 0x12fc10781730b1e 0x23042288a650686 0x1c0436386a3079e) (w 0x83c24a448186fe 0x114406f89508933 0x252423b44af86fe 0x14742ce834b095e)) (q (w 0x125223bc0cd0572 0x1204296837f0722 0x33428e84770696 0x1b2c5f840cd8572) (w 0xbdc3c188e11202 0x1a8c1e788b711c6 0x10d41f788e08723 0x238450a44778876))))) (q (q (q (q (w 0x12be23b83c913ea 0x2842066c0cd10ad 0x10245af44c59612 0x1a4c19e84cd9276) (w 0x1a8c3638a3b098a 0x1a8c4f28bbe898b 0x1a4c19087d48a6b 0x18b45b88a108a73)) (q (w 0x1a4c29c8221097e 0xcf419c88d90dce 0x156629a86a30d8e 0x4c40558bdf03a9) (w 0x157634288de8157 0x1a6419088eb0df5 0x20bc07987f48acf 0xd8c0e3814c8b2b))) (q (q (w 0x324c14483250746 0x3cc3ff414d8d6a 0x1fbc07988088b4b 0x20ec0718cfe8b5b) (w 0x16d6353851d0fe6 0x1c620e0c51d0381 0x38c0ac8161196a 0x16540e087f30b9f)) (q (w 0x48c55045d38d4e 0xf7c39f841d0e32 0x2d4c3b445db8d4e 0xe2431cc87f0bcf) (w 0x1a1c37d86430512 0x10343888567067a 0xc643b543898aba 0x106c38c828f178a)))) (q (q (q (w 0xe241ec873f083a 0x324424d87990bb6 0x16a435384a50b5e 0x147429585970b36) (w 0x157667887fe8713 0x40c29e8475127d 0xe2442489eb0acf 0xce4110855d094a)) (q (w 0x7c06f85970b36 0x254428e86a70a56 0x174c24d438982a6 0x166c25285af1922) (w 0x8e22e9c01f0b2e 0xedc0de80e70626 0x174c67888050fe6 0x14ac4a880010b2a))) (q (q (w 0xd1c4a842398a3a 0x106c1ed86388b2b 0x1e644a8801f0bb6 0x174e28e852b094a) (w 0xc7c252856706c9 0xf6420d45678d6a 0x32442e988490ace 0x15741d284a50b5e)) (q (w 0x165c2cd85950712 0x1474353852b003e 0x16c42f3438992a2 0x159c2e788048acf) (w 0x32443cc88490bb6 0x166c35384a50b5e 0x1474295801f0b2e 0x54c4a8836f0aba))))))) (q (q (q (q (q (q (w 0x159a1c4c3890b2a 0x159c43f45958bb6 0x173e00f88490bb6 0x1e642e789d70699) (w 0x166c25285af1922 0x147429589510b2e 0xd36066801b0712 0xcbc5f2874d0439)) (q (w 0x1b74256867b1922 0x106a2e9c3b70dc2 0x179e2b3841f0566 0x18e6417884f076e) (w 0x7042ed8567107d 0x1474295801f0c72 0x2c7441d41c192a2 0x232c1de822d0496))) (q (q (w 0x20fc4048133080e 0x70467685678d6a 0x16bc648849b0f32 0x165c2cd859d094a) (w 0x428e852b104e 0x176e1db86e08b5f 0x339c37084111709 0x16be2d7801a8c73)) (q (w 0xd360668389069a 0x70231dc37d104d 0x324424d879903ea 0x209c1bb85970b36) (w 0x70600080cd0c76 0x14ac1c4834d007a 0x14f21a6c0cd0a3a 0x5841c4c7230076)))) (q (q (q (w 0x14740fc80e3168a 0x7d42ca46558d4e 0x1e6432a88050fea 0x165c2cd8c910936) (w 0x165628e852b003e 0x25fa2aec4a50ab9 0x1fbc5a58407124a 0x165432a831f0d6a)) (q (w 0x166c2ce855d0936 0x14ac00f80df0b2e 0xd3406689510a3a 0x14742e7852a8abb) (w 0x32443cc81f512a2 0x173e06685970b36 0x147429584ad0c71 0x3104081884910fe))) (q (q (w 0x173c25285bd03ae 0x254406f85a90a66 0xd2c28e80cd0a56 0x275c40a45cf8aba) (w 0x16742ae85cf0c73 0x173e33d832e8abb 0x3342ae85af0471 0x16d44af88048b5f)) (q (w 0x33c440245b58caa 0x16d424d84a519ce 0x1a6435e83630496 0x7c2d684070dea) (w 0x1ad44a8851d0a56 0xe642e9881a8b6b 0x209c2d785b50ace 0x166c2ce80010aba))))) (q (q (q (q (w 0x1474295801f0b2e 0x15761a680cd12a2 0x431d803d0b29 0x3344a8851d0a56) (w 0x159c0e082388acf 0x1474295803d019a 0x54a01ec55d019a 0x1fca0e0c37106de)) (q (w 0x126a11cc80512be 0x7c6788655094a 0x159e4a8851d0a56 0x165601e81c10ab9) (w 0x101c1a686b5183d 0x25442ce85ad0472 0x3342cd85970ace 0x15721a6c595007a))) (q (q (w 0xf4413834d06ee 0xe24634403d8002 0x1a9c28e80e3021e 0x1cc4a58442869b) (w 0x1e3439385e703e2 0xef439187130e3e 0xef468640738246 0x1cfc672853c8713)) (q (w 0x126c1f081211312 0x252c434455d986a 0x80c0bd899d00b6 0x168c29e881b0206) (w 0x20b4353851d0996 0xef437045678002 0x14742958595895a 0x5543c685d88b5f)))) (q (q (q (w 0x132c263853d168a 0x2b3c06580728b6b 0x33400084cb0a7a 0x1474353852b003e) (w 0xe242ae407392a2 0x7c01e884900e6 0x1a9c4a8851d0a56 0x21fc06685af019a)) (q (w 0xe262aa8c1480e7 0xcbc644828d0831 0xe9c1d987688b5f 0x30d41a6849a8ba7) (w 0x3342dac5b5069b 0x1a9c295801f007a 0x21f22f3c9510a3a 0x325c38186310ca2))) (q (q (w 0xe9419c82211696 0x21cc37086bd0d6a 0x179c25284ad19ce 0x37c01e81530ffe) (w 0xc7c28e852b12a2 0x1c622f3c0730382 0x168c3ce812501ca 0x7c01e89d7102a)) (q (w 0x254428e86a70a56 0x14ac2ca85e700e6 0x2332092c51d019a 0x54c1128815027a) (w 0x70436e83a50672 0x18e418f895101be 0x1cc09285a10aca 0x1ff40798836824b)))))) (q (q (q (q (q (w 0xf42da87fe827b 0x1474353852b003e 0x20e22cac0cd12a2 0x14ac2ca84ad0bb6) (w 0x165609280cd0a3a 0x16542b287dd0471 0x8e609280cd12a2 0x20e22b2c5cf0db9)) (q (w 0x1e2c2ec4125824a 0x87429e8751006e 0x2f9419784cb098e 0x34344db867b0d8a) (w 0x176c1db84ad0dba 0x7c11c8151024a 0x1a9c28e89510a56 0xd1401e80cd0002))) (q (q (w 0x14b201ec87f00e6 0x114c29e407381da 0x1294091893f024b 0x7d407285bd0656) (w 0x2544295801f1092 0x1a9c28e859b0b2e 0x16842ae4239819a 0xbcc3f2432b8b46)) (q (w 0x204c43b8c0519ea 0x204c262887688a7 0x76e2aa81da8abb 0x1bdc2cacbe703a9) (w 0x284414486b10806 0x166e2048b608b2f 0x40c35886ab10f5 0x26742cd86f510c6)))) (q (q (q (w 0x222440a82030812 0x1bfc2ac83a51276 0xdf420686c710e6 0x14b406f851d0696) (w 0x33428e82391092 0x27a066c2b9007a 0xc7c351895101be 0xf601e80cd0382)) (q (w 0x27e40180f31079 0x40c0b88c170a79 0x1ac42048c4a819b 0xf41ca852c82e3) (w 0x18c437b403d8a3a 0x165e2cd85968473 0x22fa2d0c72d1031 0xf2266c6fd099a))) (q (q (w 0x147456745b58afe 0x3234078834c8b9f 0xd362d1803d0abe 0x29840788cb50e45) (w 0x484353889f02c2 0x1c64078888e8bb3 0x6e439f834f0086 0x48435385cf0bb2)) (q (w 0x132c0ec8c348bb3 0x3b42e7811502ba 0x16242c3884f100a 0x2a2a2f3c03d0abe) (w 0x30d4371884d098e 0x211c2c386ff099a 0x1a8c363855f1016 0x18e601e85710bce))))) (q (q (q (q (w 0x1bfc4018a730dc5 0x173c3fe87ef099a 0x30d426584c7099e 0x157c2b886390b0e) (w 0x179c35186c7007a 0x161c1a645cf8b6a 0x179c46087f51082 0x106a1a6c03d0ae2)) (q (w 0x17643ff45e7874a 0xd342c3879d0936 0xf42af85cf0b46 0x29cc5c5434d8b6a) (w 0x133426384cf0dc6 0x30d436386a30dfe 0x202c2c48587109e 0xf42af8571063a))) (q (q (w 0xc761a681510b6a 0x24ea2e7cc411049 0x3c0ff80a516ee 0x3ec07e87e50dd6) (w 0x194422982f30c36 0x21dc5ac810319ea 0x204c26686c70d46 0x44128879019e)) (q (w 0x33e26784c70996 0x2082229c2031029 0x2f442e45d9969a 0x20342cd893a817b) (w 0x1a8c46086ff0dce 0x14f408180bd0d8e 0x445986a70a3a 0x18e6173885c817b)))) (q (q (q (w 0x3c49d81310b35 0x230437f86e7101a 0x3f431c86c70d46 0x22cc2ec80bd01f6) (w 0x23142cb40bd8002 0x20b440384cd0dfe 0x24ec2cd880e8bb3 0x1bfc02d88db1296)) (q (w 0x26742b3817b0d46 0x14f408185d906fa 0x428e86a70996 0x128c3488b948acf) (w 0x24ec2cd81910faa 0x1b9c2e584b70796 0x1b1c35186ff0dc6 0x40c2b380fb10fe))) (q (q (w 0x114c05e840d0a7a 0x30d426184cb019e 0x147418e85890b0e 0xf42af85710d4e) (w 0x21ca05ec34d0b6a 0x162401e40cf8b6a 0x105c17487e6863b 0x1e4c11d88e90772)) (q (w 0xc6407a852f0d86 0x1cfc195853d0086 0x1ccc1f089890f8e 0x14740eb820d0b0e) (w 0x168c01e855f0d4e 0xb9c42b42e98242 0xee4444441786fa 0x1b0c3c9823b11d2)))))))) (q (q (q (q (q (q (q (w 0x10c18c80f50a5e 0x1f1c195873f0a7a 0x161c20b83e11312 0x2124090834b05d2) (w 0xd3405e85a3019e 0xf42af86a70a3a 0x24ac4f540bd8b6a 0x62a174c221044a)) (q (w 0x4640a9418b8e0e 0x2332195c001105a 0x323440d815d0206 0x75c0c5834d90ba) (w 0x7b41a6418b863e 0x2ec0c582e710ba 0xc7c1a280b901da 0x60205cc32b0382))) (q (q (w 0x21fa05dc0910aaa 0x33c18e80b90232 0x2f401e85710b6a 0x92c5f340b99072) (w 0x4663188c5c817b 0x62e3538115111d 0xc5414683e311d1 0x326419a841f0836)) (q (w 0xc760ee83b501ee 0x2012195c7490439 0x824405434d9846 0x1bfc6888231082f) (w 0x114e2d488af0d8e 0x28d437b86b117cd 0x21041ff86ff11f2 0x1bda2b3c80b109e)))) (q (q (q (w 0x1c1c62b88f9017a 0x2f640d885d080e 0x159c05e87471a21 0x2f62d4845316ce) (w 0x1f0c04c82df0f9d 0x1d040c681ab052e 0xcd401087190e5e 0x2f41da81ed0dd2)) (q (w 0x14f408181130212 0xd342978c350996 0x15c4353851d0a66 0x54c06785a90abe) (w 0x161c2c480b901ee 0x7640ae4099807a 0x2643ff810f017b 0x255a04cc0b901ee))) (q (q (w 0x8c421c83d705fe 0x63638383f908ee 0x1dda08fc11f0249 0x26dc29783310882) (w 0x126c353851d023e 0x37c5dc411f8b46 0x496099830f119a 0xf42c489bb10b9)) (q (w 0x6ae04c80cf041e 0x201c14bc5a30639 0x14ec2d042df8002 0x133c51385dd07b2) (w 0x90435a86ff0996 0x16a4405881b186a 0x24fa187c20303ae 0x8418785a3023e))))) (q (q (q (q (w 0x1f4464c83350cfe 0x1a9c28e81ab076a 0x2640a880cf0abe 0x161c2c480b901ee) (w 0x1254427411f807a 0x1d1c41041ab9082 0x2172187c82d103e 0xc3c0d589bb031a)) (q (w 0x33c1948001119e 0xf42c480b90132 0x141c16f418d823e 0xb7e000882d103e) (w 0x17740818bb5102d 0x30d426584cf0a7a 0x21241bb8125052e 0x3264188867f05be))) (q (q (w 0x161c08f818d076a 0x1a9c28e80990b12 0x16a405c803d0abe 0x2a6451f4099819e) (w 0x14bc010819d077e 0xc4c07b88e50662 0x147405c8099037a 0x210201ec03d0002)) (q (w 0x234a04cc1c106f2 0xdcc41840b99336 0x53204cc099105e 0xfe421982f705fe) (w 0x1ffc08a89d8819f 0x49626b86f0823f 0x2ca0a6c90d1925 0x190c335418d8042)))) (q (q (q (w 0x12d41e5893b161e 0x1b1c31286e30dca 0x11d459c42978d46 0x14ac065801f094a) (w 0x14dc02089510b66 0x15fc4ec851d0d4e 0x3b43fa42df807a 0xd3601e89d8863b)) (q (w 0x2e6081831f0171 0x20bc173810f082d 0x105e42387f51082 0xd1c076899b0fed) (w 0x266c05c87f6868f 0xd1c4a840b98206 0xb7c1a68103082e 0x34e21a3c1530132))) (q (q (w 0x2e42c487f3021e 0x2641a389d9082e 0x47c0a982df007a 0x83c1734099807a) (w 0x4459885710e6 0x20e416f80990696 0xc7c46688128133 0x40c3fe8847021e)) (q (w 0x43c40240b993b2 0x37c29642e79036 0x8cc0a1884a868f 0x14bc0b1893b0032) (w 0x15e407681ed0dce 0x1b1c35186ff0b0e 0x1042b887f5109e 0x50e28e86a70a6e)))))) (q (q (q (q (q (w 0x53446688c505cd 0x40c2c48143063e 0x15c405c815313b2 0x26416f803d0572) (w 0x30e433b8ce68173 0x4423984570bbe 0x3c3e9883b0c62 0x8b4124824b0df6)) (q (w 0x1a6419388cb080e 0x34e469b88090a6e 0x40c08781130212 0x1fcc41786b513b2) (w 0xf4353851d0172 0x212205cc15305be 0x2e605c88390382 0x2e20a1c4ad1671))) (q (q (w 0xd4205cc03d023e 0x158459c41538562 0x1b8436e84ad0d7e 0x14ac06580f5077a) (w 0x1a9c29b80410a5a 0x7062c489d90a3a 0xcea119c5551161 0xc7c4f582e907a6)) (q (w 0x157215cc6a306fa 0x299c3b242e787da 0xbcc29d83df07b6 0x1c640eb87e505ce) (w 0x37c00f85cf180a 0x48c409852d0a56 0xae442381210236 0x21e41be89d90206)))) (q (q (q (w 0x428e8533104a 0x27ac695897e8573 0x24140818849063e 0x276428e83470002) (w 0x1bfc381888485cf 0x15641e9859685d3 0xd361be86ff0406 0x21fc37f8815098a)) (q (w 0x14b406f882706fa 0x276408182e70242 0x1034000851d0572 0xb7c04c80b90382) (w 0x10f40ed42b9807a 0xae615c883885cf 0xfb628486110cd9 0x1bfc1a585351091))) (q (q (w 0x2640e0887310fe 0x2e4482803d05be 0x28146a244178002 0x112c29b4453909e) (w 0x91413882c500b2 0xcdc49d800f00f6 0x3f422986a311b6 0x2764081841701f6)) (q (w 0x1a9c28e89050696 0xae443985710002 0xb7c04c80b90382 0x13342cb42c5807a) (w 0x201c37f88c50406 0x1bfc262434b905a 0x158404e4417902a 0x203c2c38579089a))))) (q (q (q (q (w 0x147405d8417069a 0x15c4266409d86fa 0x203c2bc86c2869b 0x10f40ed834d082f) (w 0x1554618848a869b 0x80c2cb444d8122 0x10f41a6844d082e 0x1b8c04e80df0a5e)) (q (w 0x1b1c35186ff118a 0x14dc225834b10fe 0x40c090811b0246 0x147443982c513b2) (w 0x70420680010d4e 0xf416f80990172 0x26641c82b90ae2 0x2ca04ec2df10e5))) (q (q (w 0xcca059c0210d86 0x2d4205cc52f031a 0x14744fb41c189e2 0x1d5a162c0990573) (w 0x1ffc4ec810f0572 0x47c01e82df0132 0x3dc04c410f807a 0xfe417f8438823f)) (q (w 0x108441642b98e0e 0xb7e4678821103e 0x215a1a5c58d0b55 0x2764081814d0572) (w 0x233c16f87330356 0xa5451f414d8002 0x2394198852f0042 0xc4c0de89d90236)))) (q (q (q (w 0x147408f82c5029a 0x27404c803d0002 0x63419a4001821e 0xc5c0598334813b) (w 0x10464c83b50af2 0x14dc28e852f0a5a 0x47c01e89d90d4e 0x604c80010a3a)) (q (w 0x195a01ec0ed13dd 0xc7c5da40998c6a 0xf7c170841c8167 0x47e15b823e821f) (w 0x7520a6c70d0721 0x272c479418d87b2 0x5ea0d5c6a3079e 0x9c2098c07b0262))) (q (q (w 0x326a11fc24500f6 0x3c439142b98882 0x24411942c581c6 0x31fc11582728467) (w 0xb7e14a821c8457 0x122a1a6c0ed0ff9 0x1fba1c8c4ff088a 0x18fc2f7441781da)) (q (w 0x2b3c58685bc8843 0x2dea226c11503f2 0x62437b44538b3a 0xba0c4c7050616) (w 0x112222bc60f08ce 0xa5e37f81db052e 0xcf419c832111b9 0x11de2be852c88cf))))))) (q (q (q (q (q (q (w 0x131631a823b0bbd 0x31aa266c61d195d 0x132432944ff98b2 0x2b8450844c98cb2) (w 0xa60a780288a6b 0x53e32286b11269 0x190c13b82c90ded 0x15641e5893b161e)) (q (w 0x5d41a143cb86fa 0x256a1a1c3cf08a2 0x18c0af45378c86 0x156631885f28a77) (w 0x15760ea8be70df5 0x9522b0c0211445 0x15dc47445678582 0xadc54445878b0a))) (q (q (w 0x166e55d86208b2f 0x19ba2d0c7191abd 0xc4c3e345a38a02 0x16d611e89388b57) (w 0x22722acc44b0ab1 0x172e5e183251362 0x122e7ccc30439 0x274511400587b6)) (q (w 0x12bc36380ce813b 0x48440440cf86e6 0xd8c38d8b42895f 0x18e616683608bb3) (w 0x2fd2224c4490919 0x75c44f448d91fe 0x32841d283d9086a 0x10d607983130662)))) (q (q (q (w 0x18ee5fa8a9111b1 0x18f45fa8a910ccd 0x277c413463f93da 0x19c650488228cab) (w 0x18fa341c8e104ed 0x2cb2348c6550bee 0x6a443946ab8c8e 0xdfc24a820f0d87)) (q (w 0xdfc24c88768d8b 0x1b7e32385ee8d97 0x21d2362c6c50d21 0xdfc24a820f1292) (w 0x1ffc3628adf1052 0x20a2362c0010a3a 0x20e237cc69115be 0x1b143ff86f90902))) (q (q (w 0x67454c44818002 0x3dc29680b90662 0x1a0a0cec3130a3a 0x1c0424046c592ce) (w 0xdfc04886c48903 0x3dc10b88e48d8b 0x24441c884904f2 0x10cc4318a7507f2)) (q (w 0x209c43e837f0616 0x2af400085f70ffe 0x1b4c00086010bf2 0xfb4439471b8902) (w 0xfb60488683059a 0x2652393c37f104d 0xe9446887298626 0x120400086010e36))))) (q (q (q (q (w 0xfb424c88608e5b 0x17dc57388270352 0x27621f6c0010c02 0x2064121859d13c2) (w 0x24422d86cb0d06 0x27d41f688671056 0x17e430085f70792 0x1c6c39687ff0002)) (q (w 0x1c6c1e788390902 0x1b4c00085f9157a 0x17fc00043ed8902 0x1aaa1f6c48107da) (w 0x116e4fa83d107e6 0x412b869115bd 0x25ac16f86ec8903 0x33e067884885bf))) (q (q (w 0xc3c3a383830869 0x12040a886d3103a 0x1f740c5430f87da 0x54429980cf07da) (w 0xd1a067c30f07da 0xde446084510ae2 0x1204067851d104e 0xdcc121822a819f)) (q (w 0x1bb441c422b9092 0x20aa187c3a5079e 0x207c2fc89f10c86 0x238411543478df2) (w 0x17dc4fa830f068e 0xf241e884810002 0x33e1f680cf079e 0x21f4115c5f910f5)))) (q (q (q (w 0x215c38080ce861f 0xa244b386de819f 0x1fc22b43478d62 0xf2635c8c6e8707) (w 0x231a1f6c22d0ab1 0x1840b044038806 0x1b8c25b87c880c3 0x115e1898c98886b)) (q (w 0x174a240c06512d1 0x18cc666449985c2 0x4cc2ca86748ab3 0x8641974133880e) (w 0x174e03282668b2b 0x2ca341c54f1365 0x1bfc52540b386de 0x1aae3818c1c8d23))) (q (q (w 0x1142365c6af1875 0x1ae4127445186f2 0x1b7e3008cb0849f 0x2bba37cc6b5192d) (w 0x1ab4653471b8d6e 0x1cbe3568b548e5b 0x5320e1c3790385 0x1ab4262414d86f2)) (q (w 0x18fe382863e898b 0x1dd2362c60f0d89 0xde40c447318e0e 0x14e618f85388313) (w 0x34a055c00d0155 0x8ec61040d386da 0xd0e1bf83428e67 0x30e2066c16d0199)))))) (q (q (q (q (q (w 0xec699416d9432 0x1cfe1e18c948e6f 0x2aa3a0c551138d 0x1ab439940ab8942) (w 0xd0e38083428e67 0x1b923a1c06d02c5 0x1a641b54745939a 0x29ac46c468f8d1e)) (q (w 0x1d3e0f6815c8e97 0xa614b802903b5 0x122a0edc21b0665 0xdf40144297978e) (w 0x1d5e040817c8053 0x20023acc0ed0ff1 0xb843b5475b81da 0x24ec233475d85d6))) (q (q (w 0x1d7e56f882688cf 0x19c23b0c7b9104d 0x2da2338ca091682 0x1d7c3b1c6c70dfa) (w 0x1dbe00086550002 0xd1e587894f068d 0x672361c6c31071 0x21ec6a885ff037a)) (q (w 0x1b0c2d4851d0362 0x67600087631072 0x218c28489230761 0x17dc35a887b0bfe) (w 0xec600086fd0ede 0xec440a85ab1091 0x33c3b18839033a 0x80c385419d8d86)))) (q (q (q (w 0x119e35184668763 0x5842de803b0a45 0x7e408a8acf089a 0x14b4295801f01c6) (w 0x2341e5444d8a3a 0x13742de81fb0fce 0x119c17c86430cda 0x37c22687ff06fa)) (q (w 0x21cc424857f0a5a 0x17dc28e8ad70dfa 0x1dbc067840d0002 0x1b4c68241fb833a) (w 0x7ec38485a9033a 0x17fc43d43cb868a 0x7b444f444d90c6 0x1ffc1e58849019e))) (q (q (w 0xa2291c7ff01da 0xa638485550762 0x148c01487630899 0x1dbc00085330796) (w 0x2ce2014c1fb033a 0x58c08981090032 0x14bc29684ab02ba 0x44fc84730a3a)) (q (w 0x1ffc06780ed03f2 0x32346a841098052 0x33c3ff83450212 0x1a5434486e68213) (w 0x4240c58848833b 0x2f0a084c25b0ffe 0x20e448683330622 0x2eb413b829d042e))))) (q (q (q (q (w 0x92c4fc80910bee 0x4241bb8029061e 0x24aa0fdc76f0002 0x1dbc0fd80b3135a) (w 0x4240008029061e 0x123c08d81ac83f7 0x24540de843d0172 0x42fb86a70a3a)) (q (w 0x21cc2aa831308e6 0x27e404888390352 0x7ec42481090ede 0x205205cc0010052) (w 0x27e408181210466 0x2d6421e8c168243 0x48400085f7122a 0xdf40dd88730aaa))) (q (q (w 0x2440fd88490172 0xa400089f90212 0x6a61ca80b98ede 0x107c08181d71881) (w 0x2d620d6c53316b2 0x21241d281ad0242 0x32042258bc3067a 0xb5c48482c71906)) (q (w 0xa1c123827504ee 0x1a8c1be84670506 0x24405c80df0352 0x33c4fc830f0212) (w 0xa43b780010bee 0x219c2fc88648053 0x33e54b88148173 0x2642084c07102c5)))) (q (q (q (w 0x126420e412187b2 0x1ac3ec41a98836 0x6b61408ab480d7 0x106a0fdc2c30511) (w 0x2ee40f6874f197e 0xee43b44233876a 0xc54198425b8752 0xcd4146841e8503)) (q (w 0x44c03042878766 0x12cc26984a280c3 0x48e0918a6e851b 0x18ea098c37f0261) (w 0x8dc1aa42c388b6 0xdfc21942c78626 0x13bc43243958616 0xfcc60943b18fd2))) (q (q (w 0x13cc3f343cb87a2 0xa0c142840a88cf 0x1b1c2048bd88933 0x12ce1ff8b6a8813) (w 0x171205ccbd70171 0x83c385452389ee 0x17fe0f788008b57 0x107c20d82eb0009)) (q (w 0xc4408188f68c77 0x68c0d087ca8d87 0x18ec087825a8343 0x46c572470b8f32) (w 0x96e12d863a8237 0x18ee40587471019 0x200a3b1c3b50835 0x8ca3b7c8010bf2))))))))) (q (q (q (q (q (q (q (q (w 0x10245e9423381d6 0xed45f544098dfe 0x13e428084a28ee3 0x14060f6876289f3) (w 0xd5e07083570e3d 0x17ac3b9c4d70c95 0x1a5c347854d059a 0x1dd635a86f50dee)) (q (w 0x150a3bbc13b11a9 0x253c14447818a9e 0x1b34367824f0bda 0x18f44f68cb30d2a) (w 0x1e02127c3f90e0a 0x1e0e35d89b90d2e 0x3a3c5c68b0a85 0x156c2a2478f95f6))) (q (q (w 0x1e5e497852c8f23 0x33622dcc59f0b71 0x181c63a479b845e 0x1e7e25686208c0f) (w 0x6423d0c6ff1601 0x1e8e0e380db073e 0xab415380d70065 0x1214243800f050a)) (q (w 0x1a142a18b7f0c5a 0x71c3d186e70a7e 0x142421a403381b6 0x35e364858b0b8a) (w 0x1adc66582d50511 0x21b42508ba70a8a 0x35c28a86630cba 0x63c0e381cb0392)))) (q (q (q (w 0x81c014849f0942 0x1b9c15585c50b92 0x35e364858b0dc6 0x1b2406b84090add) (w 0x151c43640d78b16 0x1a14345856f038e 0x1724364802901ae 0xcc5d340d78b16)) (q (w 0x1a14345856f10da 0x1b24014849f0f92 0x162c2e485c50a12 0x63e014886c8067) (w 0x64429f82850c59 0x11ba0e3c0db0f46 0x1e8c0c88545001a 0x2dfc23741c9873e))) (q (q (w 0x1b9c3428ba48397 0x245c5b481c98392 0x83428a80d70a4a 0x1b2425085c50b92) (w 0x21b4019849f0b16 0x84c2e442078052 0x1714287820701ae 0xd6c2f742ad8b16)) (q (w 0x198c330865d0866 0x6440ce853f07de 0x2dfc06d87a30296 0x245c0e486b7174e) (w 0x171436484a10a4a 0x21b42c585c901ae 0xcc1038029055a 0x14041438d5e81b7))))) (q (q (q (q (w 0x20d435187c88323 0x1a403187190322 0x217c076816314c2 0xa442988110ff6) (w 0x1adc0e38ba68323 0x64429289170392 0x81c06d85150422 0x1b2424f84a10066)) (q (w 0x162c2e481d70b8a 0x414529403381ae 0xc4c66b40d78936 0x58c198803700d2) (w 0x40c0af40db82ba 0x1a0418b809c8323 0x15e02b836a813b 0x150a0cec6851979))) (q (q (w 0x208a0e3c54f08be 0x7260b187db01d2 0x17d2103cba9031d 0xab635b85430d36) (w 0x134c16ac6b31269 0x83c38684a30b9a 0x17242c5858d0aa2 0xd6e3868551041e)) (q (w 0x1e021cfc6850f15 0x11a45e444098d66 0xf0c37644358c8a 0x121e30f8c88890b) (w 0x127e0b0801502b9 0x14565a985b10ec9 0x1baa2b7c6b319f9 0xfdc2b4462d8d8e)))) (q (q (q (w 0x16561e085948ad3 0x14b401b80191431 0x19860ae81630a62 0x24e2331caa10839) (w 0x127c0b083190072 0x293c3318353069e 0x1a7c2a146638d52 0xa442246c98d26)) (q (w 0x1e2e00088528f03 0x188e3b587bf0c45 0x13323d1c32515cd 0xcba3d4c6c10d7e) (w 0x2e0c3c747ab876e 0x118c35b8b9f0aa6 0x1eb61db84188f1f 0x106a3d7c5510b99))) (q (q (w 0x3e451e47b383d2 0x2ffa3dac31301ce 0x75435984d909b6 0x1f060738cee8f6f) (w 0x1ab411e84550bc5 0x1f26290852c8f8f 0x15140e984d903a1 0x16cc0dc85bc83a3)) (q (w 0x74e4bd852c8373 0x1eba3e7c59f0b65 0x187444847af8e0e 0x17942a647d1887e) (w 0x1b5419845e58df6 0x51c5de46d58cf6 0x51c1fb836a8fa7 0x1544664436b8d76)))))) (q (q (q (q (q (w 0x1f462c287d08fb7 0x22623eec0711959 0x15f42d947f183ca 0x201e30280008fe7) (w 0x230a404c5f70001 0xd1c5e4481d841e 0x183434a86cd0d9e 0xd1e3818b690c7a)) (q (w 0x87240fc6ff0065 0xc54197833101f2 0x3dc48e432f874e 0xd5c12d48219932) (w 0x135405f4357820e 0xbbc3d64823818e 0x131626284cc8f5b 0x1512392c7251805))) (q (q (w 0x18c4c3482589ae 0x20ae1d7879a9053 0x20b61e2861f0dc1 0x13d23d5c3130f55) (w 0x13d62de85b7098e 0x20be0f985831811 0x20c61de81f1083d 0x2ae2419c1e716f9)) (q (w 0x357c20e48358e06 0x15f428c85bc906f 0x168e31485a29077 0x1732169c2d3015d) (w 0x4fc007483d839a 0x1b7a09fcb03028a 0xc643cd406f80de 0x1e8e3d18432828b)))) (q (q (q (w 0x185e337863d0c2d 0x22265ee8b9b08dd 0x223e0a386bb0a99 0x1c62169c4db05a5) (w 0x2caa26dc06900c6 0x22be2a9889f8d76 0x1a04290879b06a9 0x22ce3828b689163)) (q (w 0x134c26888a11129 0x22de5538b1689a3 0xd7634f835d0a99 0x19f42a1844b0bb9) (w 0x1acc54a48bb8a36 0x14ba320c641117b 0x22fe10f8441003a 0x2b6a461c7050cdd))) (q (q (w 0x5041b348c58d66 0x93a463c6bb064e 0x1b3457f424f8d72 0x233e3828abe919b) (w 0x1bd45ec82d11265 0x137c58d48d18d8e 0xb3e16780ae91a7 0x23561bf8201181d)) (q (w 0x7ea45ac1351169 0x52a0fdc39d053e 0x1acc2a185450a4e 0x3bc00b88e491af) (w 0x42c2d048dd931a 0x42c38c45a1820a 0x182423f4105820a 0x14944a2447f80e2))))) (q (q (q (q (w 0xc7c4bf87cc91bf 0x23ae01487fa91c7 0x204a476c3c310b9 0x1e7a0f3c7e503ce) (w 0x265c43447e58f7e 0x23e6192890891e7 0x1b8415984a911d1 0x2d4c2d8841f0836)) (q (w 0x24061088b7291ff 0xd52484c0eb1815 0x152208fc353023e 0x1c14259454988de) (w 0x4c610081308967 0x1eba2d5c70f0b55 0x1b3411847af841e 0x148e2a785228463))) (q (q (w 0xb0a2b4c1470ad1 0x1abc09142c38e02 0x1abe3568c7a8247 0x22ea45bc6ad116d) (w 0x5440e448bb8ce6 0x243e28488348393 0xa443f89f71071 0x1954000491b8a3a)) (q (w 0xc3c1c1800e923b 0x2474048899d194a 0x83c48d837b1916 0x21fa1c1c0010aaa) (w 0x147401487ff1616 0x17e444143838706 0x57c39b8b589237 0x245428e852d0956)))) (q (q (q (w 0xc265893e9247 0xe5ac892313b2 0x20fe40280f3107d 0x33248dc91b1109) (w 0x14ac4ce8389087a 0x14744f7858901be 0x247435380010bee 0x2412066c02910fe)) (q (w 0x40c05d837d095e 0x10f4247844b0a7a 0x27bc2c480df0a56 0x42fb851d0e7e) (w 0x2442aa82570d4e 0x21fc0668203123a 0xa443f40bb8052 0x2740898002819b))) (q (q (w 0x343419889150956 0x1ffc1db80f312e2 0x2ec066847310ae 0x2cc42440038706) (w 0x2761878103022a 0x15dc0af803b0f25 0x147448a852d0956 0xc3c2eb80cd08e6)) (q (w 0x2745ac89d90996 0x2ec3ff80031072 0x30d2059c001123a 0x10f429585850aee) (w 0x1f9c047850b1126 0xec634816103ee 0x2cc07880e318ce 0x2d644ec844b0996))))))) (q (q (q (q (q (q (w 0xc3c41c85d7013a 0x42d488570ffe 0x2ec06684730a3a 0xe0018383123a) (w 0x34346628b1315b1 0x23e28e84970aee 0x27638186cd16d1 0x3032059c3bb0cc5)) (q (w 0xb9c3ff40bb921a 0x21fc2c4803d0a56 0x147401480010ebe 0x27b441a403d8006) (w 0x255c16085ee8227 0x2da408ac6b10d2a 0x17dc31e8703106a 0xf400185090002))) (q (q (w 0x18f4381895283ef 0xc284803d03ee 0x2001c0010bee 0xd1c3b0403d889a) (w 0x27e40018001089a 0x1b72001c0030002 0xa0c1ea41f78afa 0x1afc2af86dc8583)) (q (w 0xd1e2738ce285cf 0x18c39182c519a5 0xd8a034ca4700d2 0x25a1c1c36d07ea) (w 0x214a005c00b001a 0x2a8c13143898006 0x12be07e8c1887ab 0xd4a285c139001d)))) (q (q (q (w 0x7121c6c38d0716 0x1acc5bf455581fa 0x1afe0f88b7c8d4f 0x1d8603380f102bd) (w 0x21ba3c9c6230ca1 0xedc20f47e78052 0xadc15f85e290a7 0xd4c4ee83309127)) (q (w 0x13442e649058626 0x172425a85cc922b 0x72e0e5839e8b93 0x2bf248ec64712ad) (w 0x225a244c4890976 0x248e3528601046e 0x4d4492c55315ed 0x24be0458ba09257))) (q (q (w 0x2bea49bc6cd0de9 0xf843d9494597aa 0x3f407d89bc8f67 0x167c3cc494b863e) (w 0x25463438ae8929f 0xae24adc68b17dd 0x14c4296851f0a42 0x4e42a98bae92bf)) (q (w 0x24a618f892892cf 0x3a4c3c59f0f39 0x322c4b3c967188a 0x22924c4c55306f6) (w 0x1544097898d8a4e 0x20ce1f088329323 0xb4a1e8c3d1168d 0x11e06180c7008e))))) (q (q (q (q (w 0x20c2061c9e90cad 0x7e450f42d385e6 0x20c6543883685e7 0x72a41bc9e31685) (w 0x22c57941cb8d16 0x1f963b587e48117 0x1efc24d86211989 0x265e3048ac6932b)) (q (w 0x1c6a38cc05d0e31 0x78c481471b88c6 0x1c1c118499d8ade 0x15342f586fa8463) (w 0x26c63638710935b 0x136c0b18a5502c1 0x26ce530849b0f3a 0xac415a8ce90db1))) (q (q (w 0x23a41f1841d0c42 0x1ef43528ac916a6 0x234c4d947bd8f32 0x16f24d9ca39068e) (w 0xad42f148ff91fe 0x224c20e82b58562 0x321445745e38d4a 0xd5457685e0936f)) (q (w 0x2706340851b0cfa 0x110a4e3c3df0e39 0x9a24e4c563003e 0x26ca4e5c0190042) (w 0xac00749b383ca 0x4d41ff87b68057 0x4340f180b2939b 0x44429d40b3971e)))) (q (q (q (w 0x32aa4ecc95f0a77 0x128446649dd80da 0x24e60728938919b 0x1442028c4d900a1) (w 0x31405f84b90156 0xf52055c0a500f2 0xdec4e243d5845e 0xf0c3e544b99072)) (q (w 0x25e441c44d981ee 0x142430581128a23 0x25e61e788388227 0x2c62255c4ab12c5) (w 0xc1421b4963820e 0x1c2448c4305879a 0x1a2c1b888e29233 0x2786001886c938b))) (q (q (w 0x27a647482e11501 0x301a0a2c31b0289 0x1e7c29849ef81e6 0x27d6164825493e3) (w 0x1b844fbc4ad1621 0x19e407c852b17ca 0xc4c2be81f7131e 0x14c40108b1093f7)) (q (w 0x16d2502c8e512ee 0x1aa44518355056e 0x1acc5d345b58626 0x259e59289669413) (w 0x2cd2506c0d51149 0x4c4626459d8b3a 0x28460e2822511aa 0xdec2a9820112cd)))))) (q (q (q (q (q (w 0x12940888cb886f7 0x58c290851f0032 0x2d744c2815d0b7a 0x7bc2bf80ed0e2a) (w 0x285641d84f4930b 0xa241f989570745 0x3ec0978b6e8747 0x230450e83389433)) (q (w 0x19821e7c3cf14ca 0x15f4520883b0b3e 0x20e2460c1e501e6 0x153c4c6436d86da) (w 0x2634505800e931b 0x24bc317498d953e 0xc2c3088b4f0116 0x1424387820706e6))) (q (q (w 0x17663d185d88117 0x18be305846315f5 0x20da291c5930a45 0xfe44dc86f70d32) (w 0x18bc045870f0d76 0x148a045c5090a9e 0x1ffa291c49d0942 0x75c452810314f6)) (q (w 0xdd44dc8b570d2e 0x22e387854f0116 0x2782317c3070b45 0x3cc4ac408b8116) (w 0x22e045887c8e1f 0x20e23d1c00310dd 0x26344f04837953a 0x126a045c8630116)))) (q (q (q (w 0x89c2aa492f8b32 0x1556000886a844f 0x256641c8a9d10f9 0x2ce24c6c02910d5) (w 0x333c3fa40e381c6 0x1ba61d386e89417 0x2876198867b0db5 0x20e21e8c3f907a1)) (q (w 0x288666780138026 0x1242512c51911d1 0xa3624785f3051a 0xd4c1a8803f0f69) (w 0x106c0f485f38626 0x26ae10589aa9453 0x5161a98145069d 0x20aa285c50b1605))) (q (q (w 0x4bc581482b8782 0x3e4415450b8a16 0x15c4039482b81ce 0x124029828c80e7) (w 0x28f63228932851b 0x69a51fcc510fd5 0x291e1a981450c3e 0x22c2525c10d17b5)) (q (w 0x20f44124a4d8ce6 0x20f63d082d509a2 0x1a1c1cf81250395 0x127426989be824b) (w 0x72e4668aff0de2 0x194c32c84a70ab1 0x128424e89be894f 0xe3e28e838e937f))))) (q (q (q (q (w 0x23324e3c3db138d 0xb5c63a4a4f8d66 0x225426b893294a7 0x1c643ce48958d66) (w 0x28e4530859f0f4a 0x7945208a1f1366 0x1af44b6449f893e 0x127a38cc6f10cd6)) (q (w 0x79408681611076 0x25b6638895e893f 0x6de0dc81b71145 0x2772016c02d1071) (w 0x117c66449dd821a 0x29563058b98943f 0x25e0628023012d 0x243a533c0f30cc1))) (q (q (w 0xa5c2e2490f8c16 0x2e6c2328c6317aa 0x2ce1f080b2852f 0x29ae3218b910de5) (w 0x22223abc1ff0ead 0xc8c41c48898942 0x7b407582868647 0x1ebc38384d094df)) (q (w 0x36606c8a0c94e7 0x20e2110c2211071 0xcfc41c433b8676 0xda61b48838867f) (w 0x20e219ec33d1071 0xf3441c43c7878e 0xd061a08838879b 0x20e219cc3391071)))) (q (q (q (w 0x3f441c40fb81f6 0x1a8e351883881fb 0x20e21bcc3791071 0x89441c437d86fa) (w 0xdbe1b78838844b 0x20e21b8c3711071 0xc8441c431f863e 0xe1e19483868643)) (q (w 0x20e21c0c3290701 0xf4c41c4337866e 0x2486490883887a7 0x20e24b2c9651071) (w 0x275441c499b9336 0x275e4eb883893ab 0x20e24bfc97f1071 0x279441c493b9276))) (q (q (w 0x27ae4f5883893cb 0xf5a4e1c9c31071 0x2a3441c43d78652 0x28be5178838941b) (w 0x20e253acad71071 0x29fc41c4a3b9476 0x2946528883894f7 0x20e24dac9b51071)) (q (w 0x2c1c41c465f8cbe 0x37606e883894fb 0x40253fcc451071 0x322c41c41018652) (w 0x279e4f388389517 0x20e2546cd411071 0x296441c47318e62 0x28e051883894b3)))))))) (q (q (q (q (q (q (q (w 0x20e209ec3290279 0xca42d641898312 0x14e629c88388b5b 0x20e203ac0751071) (w 0xca404f40d381a6 0x70e0e18838813f 0x20e20a6c14d1071 0x114441c41ab8356)) (q (w 0xd0e1a1883888a3 0x20fa0e2c1c51071 0x238c41c43298652 0xe0e1c18838907f) (w 0x20e2257c4af1071 0x254441c48e39252 0x25464ad88389253 0x20e24a5c94b1071))) (q (q (w 0x262441c495b9422 0x259e4b388389313 0x20e21bdc37b1071 0xc1441c48a99152) (w 0x27164e28838860b 0x20e2113c2271071 0xf3c41c4a119432 0x20e64d48838879f)) (q (w 0x5c29786811301 0x1544444452f8032 0x73e0e782ce9303 0x345a080c101166d) (w 0xf9c3b442cf8222 0x1c7c39d812707ca 0x158419a49a9800e 0x3b405e456181f2)))) (q (q (q (w 0x28662c481d2817b 0x422484c06d1211 0x3bc0ed4a9183b2 0x1bec4d886f683b7) (w 0xd6445649b18d62 0x2c121acc56f0f42 0x20f446b800918c6 0x1e8426b84f7093a)) (q (w 0x15bc16a86ff0a9e 0x1b3c19086a089ef 0x22b64f1864a907b 0x2d5c5ea8683149d) (w 0xd7c37d49e38b9a 0x1184322860f055a 0x150c34d86970a8a 0x1c7a156c4630d6e))) (q (q (w 0xd221afc79b0ba6 0x1b721a4c61f1986 0xdc41b44461877a 0x162c2c68af086d3) (w 0xd4433f8a688c3f 0x2a4e10584b88c8b 0x1bc635986cd0de1 0x271254ac31306a9)) (q (w 0xcfa4e2c89f0276 0x281254cc6850d26 0x1602502c977148a 0x22dc4d441f383e6) (w 0x1a04290835506a2 0x8dc35686448b03 0xf6411c872e8c8b 0x1c041e842398c8a))))) (q (q (q (q (w 0x8d408e835487a3 0x1ebc25a881c948b 0x1b6c25886208f5f 0x3312258c3b70dba) (w 0x10ca24bc4971622 0x1e6217ec70505fa 0x16f42db84e70b32 0x18864e3832a89cf)) (q (w 0x1b6e07c8a29127a 0x7ee4c581fb0ccd 0x25022c0c67d0b01 0xaee35482bb057e) (w 0x1b745f286c10b9d 0xb7415d8656857f 0x31b42de45cf8c0a 0xc8e191833c903b))) (q (q (w 0xe561ba83950bb1 0x15a04cc2dd0131 0x2a7c517405580aa 0x17665a4821c80af) (w 0x1c8a4c5c70316d5 0x2f542e247238076 0x11862c484609453 0x2a7647485871a15)) (q (w 0x26523f9c4ed0fe5 0x13843284aa3898e 0x227e2a8889e9557 0x33d22f9c0f30be5) (w 0x178255ac4c719be 0x17401c87a50bf2 0x14ac0b0867d0076 0x3c4162893f020a)))) (q (q (q (w 0x1a9424d879d0cc2 0x1760f487bc8077 0x10fc5a442c59172 0x14c4010821d0a3e) (w 0x1e96079870f0a5a 0xfe4a0803f1145 0x1aa41898be50db5 0x17236dc3b712de)) (q (w 0x257a02ec5990b3e 0x129433047bd8f82 0x37c1a044a58a62 0x17543688c269147) (w 0x14e431e87d511a2 0xb5453a8a7b0d46 0x28a2348c6b30d22 0x1b462a786ff103e))) (q (q (w 0x58c52f80711085 0x130c251481f83b2 0x15c42c6858b12be 0x174e30485d29453) (w 0x7260e481eb0fc5 0x13da485c58d1215 0xd2e36882d50696 0x128a55bc1d914bd)) (q (w 0xd2c28486411232 0x1c341ad854f0066 0x63a1a5c345031e 0x11a42a6491986b6) (w 0x24643ff4ab98d6e 0x2adc53b818e9577 0x1f6253bcabb01e6 0x1d0e52f880f0e86)))))) (q (q (q (q (q (w 0x1ffa55bca770521 0x2afe06f8abb8e86 0x2b161bc82250671 0x5840b1810d082d) (w 0x17340eb80e90ffe 0x24641a5882709a2 0x163401984a31202 0x105e473870d156e)) (q (w 0x75c3ff80ed0e85 0x24044738417029a 0xcc55b858d0946 0xd2c48c8a770e1a) (w 0x170455f81aa882f 0xde40eb82110412 0x246453b870d029a 0x31920a6c4170696))) (q (q (w 0x25c0058049032e 0xfc405482fb018a 0x1ffc07689d88017 0x1fe43ac81c8812f) (w 0x162c2b8800b012e 0x130c20b85bf0b82 0x2e1a5814d1232 0x8d44af8ab90eb5)) (q (w 0xd4c1a88103046e 0x130c13f86810a36 0x1d6440f880e812f 0xf6400580970ff2) (w 0x1aa42b88827068a 0x2e1a5814d1232 0x15ba04bc35f0ed1 0x16342c584a30016)))) (q (q (q (w 0x2e0c78a770522 0x25e1ef83db012d 0x1b9a054c1ff0155 0x1fe2055c6e514ba) (w 0x14a414040c58fe6 0x139a0a6c3ab0b62 0x54391419791a6 0x30a0d5c48308fa)) (q (w 0x15f44bb41c992ae 0x41c088871284ff 0x32b401c811e820f 0x1d243aa8107152a) (w 0x244201cc6a905be 0x13cc0fe411f86fe 0x211c001884483fb 0xd4e23184088697))) (q (q (w 0x163a1bfc3130071 0xf3a1f8c49d0942 0x209a1e7c6a30cbe 0x26d437a441784f2) (w 0x9c4948a990e0e 0x21cc1078551030a 0x11f6436856b01fa 0x15ac1078a7f001d)) (q (w 0x21b423e88730aa2 0xa4425f8a6488fb 0xe8a241c6a312f2 0x318c0c141938326) (w 0x4e4439820f0aa2 0x83e436856b08fa 0x1fa21d1c57f0b79 0x1da438c87330c7a))))) (q (q (q (q (w 0x1c140cb8aa50c9e 0x13bc3f587d91892 0x1b4c1d184dd1306 0x24ba23ec6b305ae) (w 0x7cc2de85b709ca 0x160c327876b0b06 0x203c3f182e505b6 0x75c100820b08fa)) (q (w 0x4bc293854c83e7 0xb6e4b4800f0896 0xcec0bb868b1149 0x19ec36e83a50672) (w 0xd4408182170622 0xac41598aa104ca 0x1db2172c05b0ad6 0x1e404082db0c9e))) (q (q (w 0x1acc02d840d0162 0x20bc3b640b1954a 0xb6e552840d0c9e 0x1f4421883a51539) (w 0x132c627864f07fe 0x260c4b485bd0b66 0x2a9417280b105b6 0x218c16b805b0ad6)) (q (w 0x209c2bf86a903e6 0x3c29385468163 0x224359898902ce 0x21b4058807d0aa6) (w 0x65406e40b1841e 0x28240e283c7001e 0xdec4c4816702e6 0x59e044855300fa)))) (q (q (q (w 0xa643cd8d4303a5 0x15f436e86e10d82 0x32407d81c5074a 0x12a454e40c9842e) (w 0x16f43608299098e 0x313c36e86e10b6e 0x275404083a50afa 0x32400741738ad6)) (q (w 0x99c11781730193 0x5ce413805b04d2 0x318c2a6817712a1 0x4e42de83b10d6e) (w 0x15f4627804d00f2 0x59c2b5817300f2 0x209c13482170dbe 0x5c42ae417380b6))) (q (q (w 0xf3428883fb0972 0x3f44ea8a991252 0x7ce09a82010ad6 0x15ac54c89510a99) (w 0x5dc66442db826a 0x7cc04a804d05b6 0x13403c80c8809b 0x85c0b3817303e6)) (q (w 0x21b4058826904ce 0x136413805b041e 0x1f43af8b9f001d 0x13441387b90112) (w 0xfe4517404d90da 0x212404ac13b00f3 0x89a026c86d009a 0x119c2de40b1879a))))))) (q (q (q (q (q (w 0x2c446240c990fa 0x75c10580c902cf 0x21b42a9857d1516 0x3264368927041e) (w 0x3ec0b9c8ef0a89 0x154c064818101fa 0x326026886d0ad6 0x12a43f984df1501)) (q (w 0x4e403c41f38b66 0x1e6454886d1092 0x112c2368a6910c9 0x22c2113c6b30a9a) (w 0x167c39d8127071a 0x11040f9895f000e 0x54401a8139044e 0x147c33e851b0a62))) (q (q (w 0x3c14d852d0a42 0x19e436e86a910da 0x1ee410789770a5a 0x3ec07e80df00f2) (w 0x324413820f0afa 0x21f40ef894c800f 0x218c2be84b9102a 0x1e62b5817b026a)) (q (w 0x185a093c983147d 0xc1c19c8719054e 0x1acc4628705079a 0x82c2de84dd024e) (w 0x15f42b5807903ae 0x21b402680c9000e 0x5d42854007841e 0xfcc1e787450162)))) (q (q (q (w 0xfc425188cd14b6 0x1c0414886c70906 0x1a8c4bc86b30cbe 0x21b42b5800710fe) (w 0x128a003c20f0b52 0x120c0b283f1174e 0x114424a83430522 0x1bea026c6b30ad6)) (q (w 0x24a4288842d188e 0x8940438ac507e6 0x4bc09c800f0162 0x1e60e186b30ad6) (w 0x1534323864908dd 0x128a064c6b30df6 0x3242b68195139a 0x109404d862b0982))) (q (q (w 0x145c1e683c70a22 0x3c06e85270b52 0xfcc218409b9312 0x26c19c822104da) (w 0x1ec043808d088e 0x16442b5807902f6 0x16a44c481c3009a 0x20f42f485d480f3)) (q (w 0x26e36783210d66 0x15046478be700b1 0x1acc37d809b0d36 0xcec135826f0d9e) (w 0x11b432540598642 0x164345854d08d6 0x238417b86cf0df6 0x184a02cc6b30862))))) (q (q (q (w 0x8844908271049a 0x8fa04dc3f30852 0x1642888337085a 0x4e403d8b8d0136) (w 0x1e407e80fb001e 0x1662b589890386 0x75c03cc1270b79 0x3260b281728137)) (q (w 0x108c11080b1038a 0x26c2a98a1107e6 0x21fc2be80590416 0x2c62b585a9009a) (w 0x15ac50880fd0191 0x311c37940c98aa6 0x24a4288842f0856 0x4e40078225158a))) (q (q (w 0x24405880c916de 0x164105809b1422 0x15ac026887f0afa 0x2312026c6b30b52) (w 0x318202cc04d0442 0x108c4fa833902ea 0x9c430684b90312 0x2542b58059023e)) (q (w 0x1c436804d0616 0x5e42a34059841e 0x3c09785270972 0x134359805900f6) (w 0x59c4368007041e 0x83c003886d009a 0x13607d8322800f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,852055),(1,1843287),(2,1819489987813892140),(3,106113140441140),(5,139103321989175),(9,436896446344929305),(13,53332488618049),(17,7674638256168252850309),(20,2072663),(21,81923415318662),(22,9002857885867223064628),(23,8560262138234951344264),(24,108312969494662),(25,1153060607929049304),(28,30829637780739422731575300),(29,17115676650268018514565553425794457625),(30,15436677207),(31,531458844581601287),(35,72240992360230262313984140),(38,9002857885865545457716),(39,3837138962656239214599),(40,126457260597391),(42,9076694405056833142919),(43,7932969250889076342836),(46,20771459321537581091519884136179834911),(48,391835709717291015),(52,1842012383460196377),(53,5829819668180561502217),(55,3800358072196757004305),(57,14831730713),(58,8892199921822594400280),(60,8855337954477406388256),(66,7969916788280344584325),(69,1013416031312281672),(71,563011532180086856),(75,17281444722056220637806851161548013572),(76,4169432591649823121449),(78,132506655138011),(79,1080947480969256981),(81,7083837984370923388952),(84,594278926082371301625044279431),(85,77380587633871627583193260),(89,562985691240456217),(90,4169450606598088564777),(92,131956832010345),(93,9076640358562769764518),(94,2080579606),(97,75566940379744647105871920),(98,60451899353941948777611288),(102,1015895),(103,140754468397086),(105,77379738826905518246985780),(107,27203708975695270909239300),(108,118761685426323),(109,212947751867141371484684099604),(110,968358592548855860),(112,222652782518278),(113,22972247214586688088096772),(116,900803498021822473),(125,84122639949876),(126,84122639835188),(127,10201768071),(128,7969822190145161453621),(130,1787946096174227460),(131,1751930493294796804),(132,328785314934104084),(135,508942495712141344),(137,1085494518890438849),(138,9261337509272361509036),(140,591772819648252409409195065420),(141,1787976884513071108),(144,9076626847211916353587),(145,391843407506776071),(146,77380329356928899320832200),(147,1080973871396167761),(148,25993897505195122300600324),(152,7121204408210355814535),(153,75566719198998234351788185),(158,1008889885857587221),(159,1040450275608092804),(161,4021714505176212094980),(162,35665599322618872151064580),(166,562987890935029813),(167,139103724904655),(169,4353710854812276760623),(172,1787959290313760772),(182,37781809897345815706386436),(184,137454457053343),(195,2662693),(197,47832447000596),(198,720663361621180479),(199,2072790),(200,83014805782536),(201,539800194735999713831216726162),(203,14942299599451025834015),(204,906206264896267624863316426793),(205,30240126869509),(206,1103486374659940518),(208,51130982113313),(211,68726725247027),(212,14905478154053499658272),(213,123616502338691271628070930),(214,2324550991755692310558),(215,7932964725840985636894),(219,2393564522313901250874321855062047),(220,436899746759041055),(221,6510272532),(222,391858251249393671),(224,4169459613796873543697),(225,1153027618821636148),(227,9076811512392852299977),(228,609123929725080409052386295856),(229,633901471665230476706299257048),(231,927846536733384838),(232,534855082637762825674833395846),(233,68725651243028),(237,238718270792998917),(243,8264852992934283845665),(251,68727664812092),(253,633901773749088908676670750909),(254,62128917282833),(258,1085473625686139025),(259,139103321989303),(272,95119098552372),(274,92919806599220),(277,15435964521),(280,123709756547255),(281,9076622334260735811609),(284,9445201396730083860521),(288,1013398437112299536),(295,1085495069048840375),(301,14905478154053029838880),(319,68726725287956),(320,32989308690452),(323,292763115857379348),(326,574474001738252496559116836999),(331,633899657354028729342396375175),(342,1040450275608486089),(346,4353900032386247565359),(348,3320765254175459262470),(349,61026586763311),(351,2535528999559530187260511503294468),(352,138551351550127),(353,1139544862318452929),(354,1393949038690597800359779457853711963394768961),(355,4353895502397200211990),(357,113260906135695),(359,247720521171632135),(361,68727060570129),(362,139104194666711),(367,10773146266165626216452),(371,68725852823612),(372,141302344679536),(377,563003285104500761),(378,6510231620),(381,106115355779217),(382,8892199942722308997295),(386,77378373754327766762922036),(391,16108011625),(398,100065759117333),(399,12282388532),(404,1134990677303009301),(405,1747420847360221188),(407,10773191305461307375656),(412,846777896022474804),(414,9002857885867223187508),(415,9002839868169239298100),(416,9002857882567748780084),(419,53331481927712),(420,309519165997400627436425879556),(421,117659958771766),(422,123155503644693),(423,34088551759894),(425,1040455223410835657),(427,2292093044105448341195183530106886),(428,626470203914094998882981716151),(429,1139534415212847257),(430,9076766467048917590183),(431,67294276837966923028887300281303449604),(432,855785096552431766),(436,9076653868809882615860),(437,7932969247040450379935),(438,106115288719412),(439,101717107875892),(440,101717107744820),(444,106115288604724),(446,101716168220724),(447,3763383518155996602372),(448,864792845495894069),(449,74356059173768746019110964),(451,864792844556238901),(452,123709420994624),(455,68725987008580),(456,68010047270111171421732997),(457,29140078370836),(458,5192905997880423038980255173238937),(459,12953575478),(460,1153022671958827161),(461,4501284810151336255514),(463,134704671678662),(465,6510215200),(483,106115557187636),(484,71939646596753318401589398),(485,1139545961829769405),(486,106115557072948),(488,9335151485721333129389),(489,139100905906228),(490,35667148849124362691092516),(491,138551150108725),(502,1044962114592628775),(505,12953575596),(506,106115691372716),(513,12819202207),(516,1013428127752855750),(521,140753663090860),(523,8560118009300698333224),(528,74357830281905344559308966),(538,1044962122311327951),(548,70125372302027993497272452),(550,15436677225),(553,436899747228819487),(555,4362526773),(557,139103724642493),(560,8389607489),(571,68725986967572),(575,328801260268757017),(576,4169401049959085973511),(578,68723168157721),(579,2535581007850779731441294495596550),(580,8560284664480096919750),(582,1139543212782575799),(587,37783064343496825789317124),(588,864796144030818462),(589,224306412503116),(591,4612190474915658588185),(594,3394565744015475679252),(595,2292179711696996158189207577559084),(597,68727664648261),(599,65289115463598735545638964),(600,110016861820450413839032364),(601,132505044263071),(604,1085473623807041588),(610,20771479616326887588873453073735303223),(612,508966138500735024),(614,37783101318059662709833774),(616,1153040266292764879),(620,8389058613),(621,1787969185918369801),(634,831929559901807477600748306448),(635,626470203914094998882981691544),(636,132505782591689),(638,123709689569425),(639,2292169807571370176393482675994628),(640,35738289086489),(643,139103321907359),(645,1040450275608043652),(648,106115557081140),(650,14610384306913283522592),(652,8389271629),(657,9445867996554876018889),(663,238704525488234501),(666,1153056760711708831),(667,77380550699844482152915116),(668,9445872482010145210420),(669,328793011045695495),(671,1153060608667254972),(674,118761685827734),(676,4990042280206309504228332823298182),(677,972895730502197383),(682,123159664459872),(684,34156250045217882449068076),(686,619044377436069524903029891222),(688,4026966021),(689,6376087572),(690,563000534983155748),(691,1035927981732978822),(692,7932969247590541836447),(693,106115288473652),(695,139103322169534),(704,19608222563467931959372534216841691140),(707,4612104896077579534380),(714,562979093835259945),(715,2361467001749404704798),(717,4132561606655657492524),(718,53332152868895),(720,19647369056666439204921348),(721,77380144830927622167199917),(722,10200981525),(723,9298285040065083605182),(725,1085491218744877209),(726,711652307565264917),(727,160950945671151469604966121478),(728,68725651284027),(730,255033179546553311831286497284),(732,3579082725451138072607),(740,1153045214162165920),(741,70126220789195642498285734),(743,4169324478868675223593),(745,328789163828887559),(748,27203708975702418741567492),(749,563009333223759925),(753,3837386676580475330592),(754,5071211537840108051451793386946694),(755,103908211408928),(761,35666484797865655720460309),(765,4353940564784773193801),(767,1035911484024823841),(771,4169459609948582707241),(783,9335065932723656401095),(784,19647369106213182938324996),(785,4575283464424686731308),(790,1139544861982818492),(791,77380144830927622167339181),(796,8818399452329718177942),(797,1139497571438739486),(799,1139543212447031489),(800,139104395911375),(802,3837386676580274069545),(807,8389361723),(810,16107503721),(816,3394552232117081939988),(817,19647332212725034982252566),(824,131954818482281),(826,137454926880927),(833,1040455223679312073),(839,1130507972356915350),(840,77380587593328783898705972),(849,16980549684),(851,118761685926023),(853,1085491219684073617),(855,4058752127205888016406),(863,35738288988177),(865,855785096551489559),(866,69822882543159460287029401),(868,118761685827763),(869,47832447107091),(872,1139534415548571849),(874,563017579627978772),(877,2535541388632547150648101807915032),(879,463901001410486280),(884,35738087759897),(886,32989040255001),(888,140753462059223),(891,17181819070),(892,137454926880940),(901,34155475169369098644021280),(903,50581091942425),(905,213856219611140),(906,6510231572),(907,216055242866692),(908,633899657944423615042935562332),(909,8560329699926144762006),(910,213858904293420),(911,222652312633348),(912,1639378441399410732),(914,74356059178275094559817878),(915,106115288473640),(916,4026982453),(917,3318025),(918,463904850171043881),(919,4058752127206894788649),(920,8301904131261742612532),(921,468430989786751023),(922,3318031),(923,342312608973602825),(924,869295344537772182),(926,1153060608666992819),(927,1024053),(928,8523409190179820527769),(929,60452120800407336012423188),(931,16980123831),(933,9445872513900344877244),(934,3252517),(935,35735805804564),(937,3350821),(939,65287861012938631364616325),(940,109961363914773),(941,126454038577173),(942,1842034374364053553),(944,22541666271237),(945,35738289086496),(946,217707194990636),(947,213861052039244),(948,222105241501740),(949,224854020571180),(950,33852284393686771224117264),(951,1080990364607520792),(952,35738289086495),(953,1080995317645107374),(954,9445813947860111515798),(955,8523364151435908800665),(956,3187007),(960,139102583701558),(961,8302003217603390611639),(963,3219781),(964,3252549),(965,117660629925952),(967,574474001627545014367587459225),(968,8265109728906215358614),(969,2515298598550982951010975776882732),(970,3285319),(971,50581561843732),(972,222657145061452),(973,17531453724441157293981700),(974,217709342736460),(975,1639371844329447468),(976,9335133491666540486862),(977,126458938441830),(978,27808171872003882517594137),(979,3318097),(980,4612240023311276949550),(981,562985691240636452),(982,4612194960923569856553),(983,8302007728900069138585),(984,1153058959735447742),(985,436884902009823263),(986,2393537277658033780015193095577606),(987,7933032301282316247190),(988,13422633001),(990,14647129168576954933254),(992,218256615055366),(993,18135842856281024290144260),(995,4058752127207096115207),(996,6174179347),(997,32989040254996),(998,828762948696899734),(999,436899746759172127),(1000,68727060668489),(1001,968374537145335967),(1002,77380587615828638147461278),(1005,1013428126947205273),(1006,328791912607850518),(1010,4132561602807366795308),(1011,139103657705574),(1016,436878302993653782),(1017,563012082338611273),(1027,7584014377),(1028,1908823),(1038,64684910555972235048960032),(1040,4563935285),(1041,7637744768020833730696),(1042,1076479072627450006),(1044,328793011515498503),(1045,37781182613461273590161429),(1046,68727060791341),(1048,19646815654349725946339353),(1049,292764215100563473),(1050,8892375605650248040624),(1051,132504104656948),(1052,9445602261633181294644),(1053,68725986926624),(1055,9002839870917078843444),(1065,562985691106377760),(1091,292766964819165215),(1092,9076834032590415126728),(1093,463924093772251215),(1094,1080990366620786742),(1095,968389381894627487),(1096,68726725247044),(1097,4353900032386247680047),(1098,9445872495206701088975),(1099,35667149065308140458000406),(1100,29139205824534),(1101,113260906021007),(1102,1071984270166614182),(1103,1013428127752708249),(1104,17181819091),(1105,9002857882567747993621),(1106,118761685926038),(1107,972895731106177177),(1109,689133764974657566),(1110,609139043696163581410359566514),(1111,968389382095954073),(1113,137455128600769),(1114,65289927228437564365152392),(1115,3837386691972967055367),(1116,3505286745255513260062),(1117,74356907868073936775077971),(1118,139104396099799),(1119,10773267874351486959653),(1120,563003283292282905),(1121,8892393620597372362928),(1122,132505581133996),(1123,968375087236694163),(1124,977365238222078024),(1125,828762947891486870),(1127,132506654875838),(1128,1153060609338540252),(1129,436892599463444511),(1130,554661822252404154026010263700),(1131,65289927250954462923260038),(1132,1153060609204256956),(1133,1139544861244620988),(1134,247727118711201797),(1135,76473634987712128990503090),(1137,7932928714642998607924),(1138,30240126828564),(1139,139102650900639),(1140,3320765255823988736044),(1141,139102583455768),(1142,1135012663509098549),(1143,968384434159108228),(1144,9076626847213796114495),(1145,1135017062092415026),(1146,9445602261634255151257),(1147,855785096552530070),(1148,860288146155643045),(1149,824242854582960260),(1150,9445602263833815474336),(1151,309514329667076999896604573728),(1153,105007722922016),(1154,5192774759006482977148132640604180),(1155,8560262140434176327816),(1156,40135731388433),(1157,9445872508951267483836),(1158,12819292332),(1159,1085494518890438832),(1161,1153060607592603709),(1162,9445746394417134690464),(1163,1139534415481462938),(1165,1135039062928752745),(1166,138004750196908),(1167,9445746394416664535193),(1169,463909248217456662),(1170,1040449724912705686),(1173,1040449724912754841),(1174,7969822186295728988181),(1176,711652310518341665),(1177,140754468913390),(1178,139104731644129),(1179,140753998930110),(1180,2140029502323832176644),(1181,139100905914420),(1182,32989040255012),(1183,3320765255824928448516),(1184,531458844581601318),(1185,6644334612),(1186,70125999554385140944257157),(1187,6174687285),(1188,6510231605),(1189,74356280539203977664962612),(1190,508960090381426720),(1191,14942299601101434486815),(1192,950360687451996212),(1193,9445818464106941382829),(1194,508942496181854240),(1195,16845750444),(1196,106115153920052),(1197,4543789647892395851095172053106740),(1198,554007629043908630),(1199,414374051570679814),(1200,83015275585556),(1201,2089231806845254059076751081005060),(1202,9002857885867558862900),(1203,65289927264466361451225140),(1204,4169401049959085973512),(1205,30240126828569),(1206,27808614616392296013668358),(1207,563000535318700052),(1208,563000535318700057),(1209,35667370430758767011749926),(1210,137455464202303),(1211,68726725246996),(1212,139101174472756),(1213,68725651431484),(1214,68725986852924),(1215,9002839868169843277876),(1216,74357424422003927749820569),(1218,6510010393),(1219,14610258207774662557727),(1221,132506252337342),(1222,139103255052384),(1223,563000534983155732),(1224,123709487784083),(1225,135255903658143),(1226,15053106175678301700140),(1227,360328107062009881),(1228,563017031214342189),(1229,106115154231348),(1230,76472860093768121832431641),(1231,76168156455403013445779486),(1232,1153045213624377377),(1233,9445818464106941358256),(1234,3837251556495415623705),(1235,4169292949822187552793),(1236,1744443222983347055652775141621764),(1237,9445602263833815228561),(1238,619044377103960588578977013910),(1239,8389279764),(1240,8855509139100525920446),(1241,53331213148185),(1243,7933005281335832928409),(1244,1126023616330735799),(1245,16979066934),(1246,74356280539203979342659716),(1247,9445867996554943135951),(1248,609131483445111413955629604902),(1249,604180027954728311956192665652),(1250,7969961814377993764916),(1251,1751935993403334700),(1252,11953918051761269571653),(1253,468412297619251205),(1255,508960090515644448),(1256,77378373745326616365760657),(1257,869295895434641574),(1258,846777894210412596),(1259,100615985504308),(1261,9445859000898815402159),(1262,328793011448389649),(1263,16106987561),(1264,1843414),(1265,9445746394417134641312),(1266,9445872480361213517876),(1267,9076622339214444511284),(1268,269898132273188613892830797868),(1269,828762948294066228),(1270,132506654875825),(1271,563003285574164505),(1272,13429734148748377161748),(1273,9445746393865902293151),(1274,1035932929870848134),(1275,4132561604457372418052),(1276,16107765865),(1277,37783064370518422949650485),(1278,1135007166018068534),(1279,1153056760711856300),(1280,1135033556780195901),(1281,1135017062092513341),(1282,309518863138819477317527896084),(1283,309519165997544756919897989124),(1284,120411020517526),(1285,55011733165667319250599989),(1286,64986477977637079157751860),(1287,1085494518219350166),(1289,68723839262751),(1290,831933489464146074151082524688),(1291,106115690315806),(1292,8389099540),(1293,4169432588350818648072),(1294,4612172442925298786324),(1295,7969961827575354613913),(1296,4612122914874605248537),(1297,37387422310420),(1298,37782252641724884092043308),(1299,140754468913342),(1300,9335065932714125459462),(1301,175375997321260),(1302,1837530776884428881),(1304,22542136057861),(1305,436899747496984607),(1306,139104731275454),(1307,508942496047636512),(1308,53332421115935),(1309,139104395567156),(1310,1153060609338433743),(1312,68725987065888),(1313,4575283472122610548780),(1314,4353679326865501970439),(1315,2535593388461279037014535565393924),(1316,68723839205408),(1317,30240126787609),(1318,25087350827038277195972612),(1319,1153053461439013079),(1320,968380035038961716),(1321,6530656369331193782345),(1322,8892402627247341117606),(1323,6510305348),(1324,824250001542791220),(1327,247715573772001300),(1328,17594266624019),(1329,137454927143102),(1331,3394552232118491283481),(1332,3837386691973973729321),(1333,77380476935391137280688303),(1334,972895731106570441),(1335,35737685041177),(1336,14831730708),(1337,8302007728900203356313),(1338,139104395649076),(1340,139102649843742),(1341,1139543211305590836),(1342,968375087236636724),(1344,4132561614353581309996),(1345,62128917159968),(1346,2361467000100271521822),(1347,1787951594202193945),(1348,2361467001749538963486),(1350,824253300077674548),(1351,132505581109372),(1352,328785314866995220),(1353,1085473623337214004),(1354,531454996156563478),(1355,140754468397215),(1357,139104395911358),(1359,118209782145156),(1361,123315045791165993712189484),(1362,68725651152941),(1363,4353900032388126400519),(1364,1135039613288546406),(1365,4169459615997977288777),(1366,35667149065323536305479753),(1367,35667149065323536439697440),(1368,1153060607257665695),(1369,860252403705200678),(1370,4169459613798350053421),(1373,60452120836485062842384404),(1374,141295566585920),(1376,1085494518957662409),(1377,1135012121739755550),(1379,3837283095438648746009),(1381,247720521641435143),(1384,74357203016034098152145046),(1385,2147688456),(1390,1085494517548261569),(1391,15435898921),(1393,968375087236792479),(1395,132504104681649),(1397,1108003719927218247),(1400,981902929958609095),(1402,563012080190726176),(1404,224306882388046),(1406,8560262142083645120710),(1408,9445872508401847296206),(1413,8389279769),(1418,463906499438460975),(1421,436893149621911583),(1422,609123927916993239555825434662),(1423,1076486768202145926),(1424,6510329921),(1425,19608344260406572436115033634510094340),(1428,9076811512392851906713),(1430,1139541563112169662),(1431,711647912471830561),(1433,9445818460806728720560),(1436,2804229396311381688324),(1439,510088726582195969156782882950),(1445,1153022671958982828),(1447,77380144848956865694474416),(1449,563000535318634528),(1453,34088551882774),(1454,6510116889),(1457,53332488675359),(1458,9445818456959310553289),(1460,140754267545831),(1462,65289115463598185789964436),(1472,436884901674221599),(1475,292763115857453076),(1476,138003206561927),(1483,140751515803838),(1486,4169459613797343305769),(1487,1040449724912705683),(1489,128108541313065),(1491,1108005919353659542),(1493,72846340934460285912645768),(1499,9445872506202152755387),(1504,950360137830490262),(1505,8523251547150365376678),(1506,391858251249369095),(1509,1013428126611865759),(1510,224853684822022),(1511,71636529450430094686429326),(1512,119859586490514),(1514,123709689569481),(1518,120411020517574),(1520,1013428126947401881),(1522,563000534513369133),(1523,131957436235919),(1524,531458295094239270),(1526,184665178586120209),(1529,139103724642494),(1530,139104396042430),(1531,123615321494837635043082244),(1533,626473226744648405331644784657),(1534,1130538760830238870),(1535,9076870059187202670742),(1536,1130538760897486998),(1541,13745237663752),(1551,140753998692475),(1554,9335151503865019818162),(1556,139103322218702),(1557,9445872511701321916641),(1558,6644531220),(1563,120410953269398),(1566,68727664689229),(1574,716156463525970052),(1575,86871083065377),(1577,309519165997490710974851874822),(1578,118211594469526),(1583,414376250594353161),(1593,21761550277852453192908804),(1594,4169459613798484222000),(1598,118761685704851),(1602,7933050317332106633369),(1603,65289927286993155009855620),(1612,4362510386),(1615,563003286044024863),(1617,74356870835014338048475289),(1618,7969822190145161552008),(1620,1108020212937572502),(1622,29138736037896),(1627,65289927187904618030112904),(1629,1842007985816510510),(1632,436884902143983641),(1634,8389492827),(1635,7932955736791659626649),(1636,972895730300870809),(1637,1035941177416278183),(1639,563003284097769497),(1640,14160723988),(1642,8389353540),(1645,508942496182009897),(1648,508967238012370989),(1651,68727664730189),(1654,6510092341),(1658,508963938873499696),(1659,35738289045525),(1661,531472590289100822),(1670,8389353532),(1681,9335065921169186537502),(1683,7084108223439115304990),(1694,855784546461073558),(1697,468400752277233669),(1707,1085491219885859022),(1708,869295345343078550),(1711,1783461190794838047),(1715,35737148137504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076022 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c04489510a91 0x16607e80090302 0x33200ec01d04c1 0x193c49c4095871e) (w 0x14cc4ad409b905a 0x1a6419e40b1800e 0x2d8c40a40c98d0e 0x59e439857f023f)) (q (w 0x21f425c8201023d 0x47e43980070afe 0x59c00080b10ca9 0x1cc4003811f0c9a) (w 0xa244ed84328163 0x277c000411f87e6 0x5d6001800682e7 0x42fb853713f1))) (q (q (w 0x2c41e68979000e 0x2c40e1842b0a22 0x19b45cb85128313 0x2a4c57386431346) (w 0xfcc28885f70ce2 0xf3400381890002 0x6260ba80b1078e 0x1c362830f0001)) (q (w 0x209a0e2c3c7079a 0x1c43e81c5100e 0x7ce29b8510838b 0x2b9c1e685f712f2) (w 0x1c0c481c50002 0x1aba0c4c0b1078e 0x59c00341c5846e 0x12bc626416782ea)))) (q (q (q (w 0x2c40c4842f16da 0x9e2105c1670262 0x4ac0b7800f044a 0x10b42b5820b1012) (w 0x235409880b10312 0x5d4003853302ce 0x62438289de8163 0x1c00080b1104e)) (q (w 0x1c1c0e180d28163 0x4ae2fc800081a7 0x147405880df135d 0x209a003c007019a) (w 0xf5c218407b80f6 0x31c26a81cf015e 0x9d441340af817e 0x31e1ba8cc68163))) (q (q (w 0x2a32098c9070945 0x154453941678276 0x29bc15987c282df 0x57420f80370836) (w 0x5d607583b502c6 0x20520c4c0ed1431 0x20520e1c7ff13ae 0x73e3ff89d703ba)) (q (w 0x73a105c9370945 0x7743f741cf83da 0x78c3fe420f83da 0x51c113c9311026) (w 0x7b43fe423f8276 0x2043ec424d83ea 0x7c60ee800f03e2 0x25920f3cb2f03cd))))) (q (q (q (q (w 0x24344f288d9054e 0x9ae35186ff0ade 0x9b651d890d1535 0x1d2a137c7091215) (w 0xf8442442758d8e 0x23a45168b1a84f3 0xa460f483b31976 0x13a41ee8a3911d1)) (q (w 0x7a42de841b09c6 0x1f7216dc2eb05c2 0x17ec3d2895f154e 0x1c3c3cb8c2d052a) (w 0xb96352860301e6 0x257c26d8aa702bd 0x17ec290843f0f3a 0x30b429685310ac6))) (q (q (w 0x1e4a188c6a50c06 0xe9c67a84cf05c2 0x16ec14380db1172 0x3cc00084ed03f2) (w 0xcba06dc6031366 0x15ec57c88e90ea6 0x184441343218ae6 0x1acc09a854c8647)) (q (w 0xcde00387fe865f 0xd7219dc553143d 0x27bc06643438d26 0xdee3588a3c86bb) (w 0x278a1c6c6b31111 0x15443d7438f8a9e 0xec63548a94874f 0x33217ec3fd05f9)))) (q (q (q (w 0x339c06643c79482 0x1d60038074879f 0x252a1c1c31f0705 0x154c4b343d786e2) (w 0xfee381841287e3 0x14d2209c6b31301 0x1aa401f44238d66 0x2662fe8098807f)) (q (w 0x225a047c08f0199 0x1aa44a044258d5a 0x49634281248853 0x26b2215c3b71439) (w 0x153c14b442d8d62 0x7ee37e81fa852f 0x27a2217c6ff0d21 0x3c429742938526))) (q (q (w 0x111e07987b4887f 0x209a228c6731381 0xc0441342ff85fe 0xc0e18188268603) (w 0x209a111c223104d 0xbdc41342218442 0xc26184882685ef 0x209a185c30b104d)) (q (w 0x183c41344678c1a 0xdce1b9882688d7 0x209a1bcc379104d 0xbe4413430d861a) (w 0x236046882685f3 0x209a048c091104d 0x20c4134087810e 0x1fe03f88268107)))))) (q (q (q (q (q (w 0x209a112c225104d 0xdbc413437786ee 0x90e121882686df 0x209a122c245104d) (w 0x92c4134247848e 0x92612488268497 0x209a1bec37d104d 0x9c4413427384e6)) (q (w 0x9de13b882684e3 0x94a128c25704a1 0x95c114425384ae 0xe1612b83848453) (w 0x1852236c2570c31 0x95c1c3447d84ae 0x95e12b8380870f 0x107420d828f0cc5))) (q (q (w 0xe0610b88a2851f 0x9da241c5751465 0x92c2f844958616 0x12be124800e8943) (w 0x123e0488323091d 0x16f21cac3f90729 0x1ae425044b98ae2 0x131c17388fe8943)) (q (w 0x12fe2db82e78b7a 0x3bc0af80170665 0xcce1b9849481df 0x12561bb80910161) (w 0x130635d83771945 0x1c4c0ae81a30f91 0x302a265c53b020e 0x5c19a44d581da)))) (q (q (q (w 0x3ac1da817502c6 0x4a4068871482eb 0x58c0ae803700ce 0x19e29980eb03de) (w 0x1ce46ac86990859 0x19c40240d1990a 0x1c1c43c80d100cf 0xd1452888cf0eea)) (q (w 0x119a075c1b1080e 0x1a542f685f504a2 0x1c7a128cb690c7a 0x10ca070c0e10f92) (w 0xbe414444e786f2 0x15f42ed44ef8606 0x145e27185b88a27 0x124604883230921))) (q (q (w 0x1486125837313a5 0x2aaa052c0a504a5 0x247437a452f8c66 0x23ec0c145358dee) (w 0x1ec0074537994a 0x5241b045378a6e 0x81c3fa45418492 0x23dc20282528a93)) (q (w 0x3c5cf8327118e 0x604044809100fa 0x2f74098407d8276 0x92c2604131855a) (w 0x15b634b855c8ad7 0x298a2b9c3d90b4d 0x29a4318867f1566 0x15d611b86ad0e5e))))) (q (q (q (q (w 0x124c16584bd0181 0x1274191830d04ee 0xc3420b40c18a06 0x15e1fc8056861b) (w 0x5f40c1825701f9 0x3f4112833884af 0x12f629388ee8927 0x2c620b85670161)) (q (w 0xd841b388f904ed 0xd84121828886cf 0x140e3e6890d064a 0x1e722b3c303082d) (w 0x119c13b45838a5e 0xc9c6ac458b8496 0x8400f88e48b1b 0xa061d782808b1f))) (q (q (w 0x2ea2c6c12d0b19 0x20c18640bb8d6a 0xc3635983ca8107 0x2ec392805304a5) (w 0xbf41858ae7060e 0xe0a05dc3f90866 0xe0e1e685110486 0x1b8c49d84b514d5)) (q (w 0x1a8c363862504ea 0x14e42ea86a084eb 0xf2e13a84a30a4a 0x297a05dc3730175) (w 0x1e4225ac1e501e6 0x11bc61b459188de 0x11be29288af0276 0x16e643d872d1375)))) (q (q (q (w 0x11222ddc22107e5 0x23bc2518c370092 0x197432d800d0012 0x112637884a2801b) (w 0x15061fc83730a81 0x1fc19182490665 0xa2411084168667 0xce2025c2450096)) (q (w 0x9161bc84e70b76 0x3a0b5c16b0a05 0x1ec043817918fa 0x119c123842082f3) (w 0x10860f28a5e848f 0x102c24c839d0155 0x102e11b8972873b 0x26ea24cc3d71389))) (q (q (w 0x2a9a2dfc8570016 0x12dc5db45c18cfa 0xcc2e284a30faa 0x15441ad8b29113e) (w 0x30a4468868b0ade 0xe72019c6b306f6 0xb44363816f17c2 0x7341cf82d51852)) (q (w 0x1b4430f854f0a8a 0x13ba1adc38f0ade 0xdee332866b1746 0x12de29685c112bd) (w 0x2c227dc4fb137d 0x164c2378ba702d2 0x23bc5d58031088a 0xc8c248809108ca))))))) (q (q (q (q (q (q (w 0x2644284854f0d66 0x1116076810882d3 0x254c08a446583ae 0x11be31e8835022b) (w 0x128a049c0250125 0x20e22e0ca4f074e 0xbfc21945db8422 0x1b3c32382890a22)) (q (w 0x17a61bc86f50dee 0x1702182c2110609 0x104c25145c182de 0x82a0b7c3a702de) (w 0x17b635983a79316 0x121644184851001 0x31522f8c31d1521 0x112c31881031142))) (q (q (w 0x8dc11c840b069e 0x12e02582728bfb 0x9442fa805318a9 0x1a5431e88a10d62) (w 0x18a4335405396d2 0x14c23484a30a0a 0x40c44c87fe80a7 0x16241e1879684a3)) (q (w 0x230a1e1c8050b4a 0x14141fd86291746 0x8c41fc898b0946 0x206c4ee87ec8463) (w 0x29605380a48c1b 0xaac154804706f5 0x10e41f783f507ee 0x1fb4108850f13a2)))) (q (q (q (w 0x11e18583731212 0x1bdc23186991159 0xfe43c183731372 0x109c13940a78d66) (w 0xa9c00685ed04aa 0x2d3c08988c50c5e 0xc2c33686431666 0x1aa006c3230a12)) (q (w 0x1f7a035c16314be 0x44e3fa831d17da 0x1a7c37a842712fd 0xa5c3538b890d16) (w 0xa5e1c7854f0d66 0xe9419881210835 0x79c2de85710dd6 0x25d40d44121824e))) (q (q (w 0xd1c51c88d30f32 0x13b400d42a983d2 0x2134155c57f0037 0xdee42388411086) (w 0x8b42a6844b0bc1 0x1a7434d85d10982 0xfbe09d86a50d66 0xc9e19385271849)) (q (w 0xfd603d8087001d 0xa8615082a7082d 0xfd40bd80df0242 0x140c36386b3064e) (w 0xc82090c3770276 0x112c66585e30986 0x1a2c346854d0982 0x1acc0f385bd0242))))) (q (q (q (q (w 0x140c14586c70266 0x49c05c83770276 0xb2c05f412190ae 0x105c13b82a51046) (w 0x21ca05fc08d0602 0x1b1c09980bf0242 0x184c1bb813b0a06 0x212438880b907de)) (q (w 0x167c08c82a88243 0x16f44e7855f0af6 0x205c27681e90233 0x21d442c888110ca) (w 0x1b4c05c81330242 0x212435987110d8e 0xd9c11184ae8243 0x1bac09384b88267))) (q (q (w 0x4cc20b829f0602 0xa8435986c7064e 0xaa440a41278a06 0xd94377887d10c6) (w 0x1acc36381270d1a 0x2b8a150c3770276 0x215c15081270d1a 0x4ec38880b907de)) (q (w 0x75c309887306ee 0x13b41d1412782f2 0x21d4440886502f3 0x212409081d7024e) (w 0x2592090c711031e 0x27ac49d81278442 0x1a8c359813b13ce 0x3ec41f42a186fa)))) (q (q (q (w 0x270c29b42a5825a 0x12ba153c31f06fa 0xa9441f8a5901fa 0x89419f42a986fa) (w 0xaa409b8165001e 0xa842ab82a5054e 0x1a8c1be8849063e 0x106a090c7110242)) (q (w 0x7942de413791e2 0x1ad4203855c82cb 0xa9638f81a88543 0x13b408c42a78b42) (w 0x22643fc88030fde 0x26cc40b41199262 0x462154c8651002 0x1fc440641198172))) (q (q (w 0x46608c82cb8fee 0x1ff409e822702b9 0x40c0a3811910aa 0x158c06d43218d6a) (w 0x26cc40c89cf01b7 0x1ffc43180f3068e 0x2032193c9310da6 0xd9642887f71366)) (q (w 0x10fc1534327864e 0x5740b182870216 0x4f411382a794c2 0x215443b87fd1026) (w 0x1b4c19082a1064e 0x1642190c7110d8e 0x151434f84d700aa 0x1ad420385470cea)))))) (q (q (q (q (q (w 0x204c09e82a686cf 0xc9c42a88770ffa 0xa9e2ad86c706ce 0x4643fe813d02b9) (w 0x75c1538103028e 0x1c4436386d30642 0x46609088490d6a 0x273c54180f301b5)) (q (w 0xa40fc887110be 0x26343c588eb0da6 0x48438880b90232 0x9240a488e281b7) (w 0xf4c093411986de 0x3a090c6a306de 0x924016833d01aa 0x24341b182431276))) (q (q (w 0xc7c35181210a06 0x212435a80db06de 0x135c65440d58e22 0x15c44998b0111a2) (w 0x216c27686b30b7a 0x33b440681df10a2 0xdec09d8a27080e 0x204a06dc0d50d66)) (q (w 0x289c1ec84070ee2 0x1acc06d8855108e 0x6a206dc18f01aa 0x206c1ec88d30f32) (w 0x16f42be855f0eea 0x5261a384ed139e 0x34342be88d311fd 0x5244428819076e)))) (q (q (q (w 0x15f416d841e8293 0x21a4433880f076e 0x184c05f41498292 0x140c0a481d703ce) (w 0xe6442b83770276 0x36c06a884906ee 0x443640bf90e6 0x2fc0f3c0b901b7)) (q (w 0x279409080aa817f 0x1b1c35188490493 0xa9e05f837d01aa 0x21c249829f082d) (w 0x184c0ca80dd001e 0x59c08c82850442 0x212406ec37d13ae 0x65605f80d5149e))) (q (q (w 0x21c2142c0011089 0xa7e000857d103a 0x1e2c14281cf10e6 0x2fc153887f032a) (w 0x2ac419340bf8172 0x24c41288148832b 0x101c0a387748293 0x6540a4836484a3)) (q (w 0x357c152414984a2 0xa1c26d810b087e 0x78c530815d02c6 0x215443b87fd027a) (w 0x9440a4881310c2 0x79c05f884901aa 0x1b1c35182488217 0xe94093414986de))))) (q (q (q (q (w 0x16dc1738b4b024a 0xdbc18f887f0afa 0x1d7424d4127839e 0x49e0a48126832b) (w 0x20342be84ed02c9 0x2174428885b0fee 0xdbc53e8149024e 0x2124085855b10e6)) (q (w 0xa7a05fc0d5017e 0x1e2c0e785550172 0x42c0a480bf10fe 0x2fe05c80d51092) (w 0x35607385290355 0x215a085c1df02f1 0x15f436d412799da 0x1aa40db85bc82cb))) (q (q (w 0x49c22b88548357 0x184c13b41b7817e 0x1a0415c82f483cf 0x8b41a78351022e) (w 0x3c01a807b03ce 0xb5c1d28493009a 0x1ecc1f08a3911a6 0xdf435481e91702)) (q (w 0x179a01ac87f0d46 0x186c311862d07b6 0x22e42678ab50ca2 0x43c2de855f0ae2) (w 0x13b40008347139e 0x2e4124c1f500f7 0xa7e01a887f0d46 0x7fc03cc57f00f1)))) (q (q (q (w 0xa9609a86b30aba 0x13400780a900f1 0x10741e982d70926 0xdf415283d90806) (w 0x20640fa86a30d8e 0xd643f8035053e 0xd443e857d0035 0x6e05c800110da)) (q (w 0x2fa433f8aaf11d1 0x106c0f3822d06a2 0x28e408782d705d6 0x7a45c083e11506) (w 0x3a01ac0b90d52 0x3f407d83010152 0x7fc2ae817b0806 0x23401a880f026a))) (q (q (w 0x1b1c3518bfb0fc6 0x1acc433886506fa 0xd605c800110be 0x1362db83bd05cd) (w 0x21fc03cc57d03ea 0x6dc05f801b006a 0x1d2200dc87310ae 0x5e201ac2df0996)) (q (w 0x200a046c01b049a 0x2fc00d808d130a 0x1bd435e81f6811b 0xa3a054c3d90822) (w 0x1fe207dc3e1021a 0x6c0468179930a 0x1d3a046c857017e 0x5ee3fe834d06ae)))))))) (q (q (q (q (q (q (q (w 0x1a5c5c48b1f0a85 0x6de35986f50dee 0x21dc414810f02f5 0x93443088550ffa) (w 0x2fc00d808d10aa 0x1bf453d83ca8037 0x1acc36386410d46 0x1304665854c811b)) (q (w 0xe94372873d0d16 0x189c54d83d90836 0x1b1c1bb813b0a06 0x212432086b30dfa) (w 0x12fa05fc00110da 0x21fc0bdc3b70afa 0x1e0205fc0bf03cf 0x132126c08d14ea))) (q (q (w 0x93443f828f8afa 0x11340fa801b017e 0x115c046886c817f 0x1ccc43d424d8002) (w 0x26543b583df083a 0x16f42db85b1098e 0x21fc2be883b16a6 0x2fc00d864d049a)) (q (w 0x128a05fc44d03ea 0x1acc320838d04ea 0x33b40c7824d8dfa 0xa7e05f855b0036) (w 0x89c11f8c0106cd 0x258a0f3c1e70d66 0x226446e8b15050e 0x201444183290dd2)))) (q (q (q (w 0x201211fc31302f6 0x411f81f902ca 0x21240f380da847f 0xa7c05f855b047e) (w 0x8fe1b78a7c83cf 0x29f4154805d1029 0x20ec326884906de 0x1fd202ec57d0b6e)) (q (w 0x21fc02e81f9039e 0x1ffc034899480bb 0x131c5a9883b0c9a 0x1a62be85bd0b6e) (w 0x335466280f113ed 0x21943fc82c50cc2 0x16f42db84c700d2 0x4326883b16a6))) (q (q (w 0x7e43ff40698afa 0x17443f806901e3 0x414f81e710da 0x215c22680bf0036) (w 0x17633b88b68037 0x16ca034c4df0f9d 0x6c43940bf8356 0x75c1ec87628037)) (q (w 0x4ec34f818311ee 0x1544427889f06ee 0xe720f3c99107ea 0x1924412891f0276) (w 0x15bc16a812509a2 0x79c37f86c70f42 0x63c43f42878aa2 0xa9600d8287053f))))) (q (q (q (q (w 0x192448a82030739 0x1e842b782d5024a 0xa9e2a886ff0d8e 0xa9414f834510fe) (w 0x146c4a342a58036 0x49446888950ae2 0x1acc2a886ff0f42 0x6c152838910ba)) (q (w 0xaa61bb8cb6854b 0x1d8a152c73f0549 0x15bc28383d9041e 0x6c152884910fe) (w 0x7b40ba42c588ae 0x6c00182c50ff6 0x17ec2584175854a 0x1d243a987670f7e))) (q (q (w 0x161414c867f043a 0x10ac36a8331066a 0x15843ff80f312e2 0xb1635283b71a1a) (w 0x138417086370cad 0x8743a487670e3a 0x1ba421583350532 0x220440087d101e6)) (q (w 0x158416283b71a1a 0x2e41528175076e 0x26642fd85d882eb 0xcc419a867b0cfe) (w 0xb163e885611a1a 0x30b216dca2b07d1 0x1a942fd852f0dae 0x11d44a185de85bf)))) (q (q (q (w 0x129c32882b1056a 0x15dc36b85870ab2 0xb141e082df0f4a 0x16fc42e87d10502) (w 0x216c3fb86a501e6 0x6c152817510b2 0x115c14341758172 0xa1e001885f10a2)) (q (w 0x214414385010ff1 0x217c434856f07b2 0x11642ee42878006 0x5d439f8286854b) (w 0x37415341758036 0x1b92143c41310fe 0xb5c3eb80ab179e 0x10640e0893b03ae))) (q (q (w 0x2f9c16884d30836 0xb5435183d90c62 0x1bfc36387a10ade 0x7b420d40ab900a) (w 0x21fc0e0c56f07b2 0x200a055c0b90156 0x2ae05588850382 0x186c0f684a50ca1)) (q (w 0x18c43728571063a 0x1a8c46d81490986 0x1bfc36387a105aa 0x3b451441c190fe) (w 0x1a8c46d86310f8e 0x78c07d42a785aa 0x704153887e81f7 0xa1c05583a50ffe)))))) (q (q (q (q (q (w 0xa9c42641c18172 0x70417488850292 0xa1c05583a50ffe 0x6c14f887b0172) (w 0x21c45540ab82ea 0x90406f818502fe 0xc1698a131432 0x21f41de837d0aa2)) (q (w 0x5d420980dd1092 0x315206ec01b0156 0x15740ea869700a2 0x22dc04d41498d66) (w 0x3d433d8677162a 0x5fe0c487fe82eb 0x314c4af8cc5094d 0x5fa0e0c53b05be))) (q (q (w 0x2ac06e817f877a 0x2ae00d800310da 0x3b429d82df12bd 0x2ac42b40dd8b12) (w 0x75c09b40ab90c6 0x4ec44f82a90d3e 0x26441fa855106ee 0x1dc43f741378d66)) (q (w 0x20142b7850707b2 0x18c5538cac850f 0xc5c10e87490e26 0x3cc19883350cfe) (w 0x15843528137050e 0x18e43d83fb0516 0x2ac03184571091 0xa7c22688630036)))) (q (q (q (w 0x189c614853e80c7 0x245a143c7030c82 0x190c25182890742 0xb54320826f050e) (w 0xe9443f826f8ade 0x6c0558063050f 0xe9a031c73f053e 0x10bc42742a78e06)) (q (w 0xac653a887e8553 0x2ac00d842f10fd 0xef420d406380c6 0xf6425185c903ae) (w 0x154420981b709f6 0x1b4c00d80ab0e06 0x18a055c7ff00c6 0x18c1de80ab0312))) (q (q (w 0x234200dc01b13c2 0x1c0c61540639852 0x6c42b40ab8d66 0x2134085880a8037) (w 0xad64738747108e 0xbfc34c85e5082d 0xfd428188f70446 0x163409d8c85001e)) (q (w 0xad442783f90a82 0x88e00d87270d66 0x88c43487471085 0x8b413942238036) (w 0xfcc309842905fe 0x1c9c3598a3507b2 0x3dc4728217000e 0x88e00d8223000e))))) (q (q (q (q (w 0x15740288697065d 0xffc100813503aa 0x2214434810b1036 0x6c359822310f2) (w 0x13b40d587f280a3 0x8f421241ab8afa 0x160a08ec455023a 0x1f2c07387c1090e)) (q (w 0x7da111c3131a1a 0x176189822300ba 0xb5c17f82f70391 0x1cfc02841c98862) (w 0x2012028c01b000e 0x1fba111c9b30e8e 0x206a15ac80511ce 0x1a641b342c58e8e))) (q (q (w 0xb12168c569028e 0x1d1c43442238446 0xdcc43982d10446 0x1442ad801b1092) (w 0x42c4d988028447 0xb1608680bc8217 0x2182085c10b0ffa 0x42e085817982f2)) (q (w 0xb4e43c88e71025 0x88c08582b5130a 0x1ffa085c0510036 0xbfc0c942239182) (w 0x27541218613082e 0x15c4e98141044a 0x1acc18f83831336 0xc443f9414186e6)))) (q (q (q (w 0x5020c9c5ad0afa 0x21241b982d10e7e 0x1442ad838d0036 0x26cc3ff42b58216) (w 0x28e401d42d190e6 0x79428b85bd1076 0x218443e87f90afa 0xb7c26242d185a2)) (q (w 0x15f413f8c2d0ac6 0x2a2415d87c685c3 0x3e42f985b51352 0x1741d782e101ce) (w 0x2f9440180c50fa2 0x17635483130afa 0x30b426f8aad0b65 0x2f9402e80f30f4a))) (q (q (w 0x17618986a90afa 0x257c0e087330b0d 0xa0429d82df0782 0x21dc3fe813d0dda) (w 0x22dc59c405d80ba 0x14b430e858f0cfa 0x3cc4bb87c90a62 0x218443e87f90afa)) (q (w 0x26a02ec31300ba 0x2c7415780f5047a 0x7241d2851103a6 0x13b41ff85bd03ae) (w 0xde435988030fde 0x622062c9850afa 0x21dc3fe80dd81ba 0x1740bc82d1018a))))))) (q (q (q (q (q (q (w 0x176299840d05a2 0x21942be85ff1299 0xad402e88751102 0x6c05c80510216) (w 0x1c141ca884880a3 0x174186887e80bb 0x17600d80510d66 0x234c07b857f12bd)) (q (w 0x316382843b03ae 0x2052085c3a50e51 0x10cc1ec803f018a 0x21cc43187050216) (w 0x1c9c47a800700ba 0x6c02887050616 0x140c099841680bb 0x6c39f8006818b))) (q (q (w 0xc3405d405d80ba 0x1c1435988050fea 0x1c1450b81b68217 0x4f6126887e8267) (w 0x4ce08589b30265 0x20520bcc3ff036d 0x1ffc0e0c0f30842 0x1c140bc813d0393)) (q (w 0x297c42141338266 0x93407981e50176 0x21a43fc880f061a 0x1c140bc86b30266) (w 0x1c141cb81b68267 0x93624f8814827b 0x1c140bc864d0ffe 0x1742ad8133027a)))) (q (q (q (w 0x146439801b00a2 0x213a02ec5491009 0x4f620681338b7e 0xfe43ba81030179) (w 0x1c1c2e0805d027a 0x206c128884e817b 0x5e63838a170ade 0x4ca05ec73f017a)) (q (w 0x10340bc81b10282 0x12da099c707149e 0x16240f5815b05be 0x1f7c18e806d0312) (w 0x502036c6a5109a 0x1fd20a0ca4f04a2 0x4cc0a0884b00da 0x2e405e83790bb6))) (q (q (w 0x1bb2036c7070b82 0x6842984035806a 0xca401a88dd0b1e 0x27cc3064035900a) (w 0x201401a83790bb6 0xd600587070b82 0xf3436e83f3183d 0x17043ff40bd874a)) (q (w 0x4ce00d80510e0e 0x374228823b0b35 0x6241e2864f1616 0x3b42988977095a) (w 0x7ac3f4415b8b12 0x2f2c076874302b6 0x13641bc85db0266 0x2e4359806d006a))))) (q (q (q (q (w 0xd600d80510e0e 0x81c036c73f10d1 0x2c18988f28173 0x1d0a05cc0b91086) (w 0x1d6442187e303d6 0xde40a085db1796 0x170401a87f90172 0xd6028801b0e0e)) (q (w 0x213a05cc73f0215 0xc341374047808e 0x2e439f80468217 0x5bc01a810b0e0e) (w 0x21fa023c01b00a2 0xd4085804709b2 0x9c2023c01b00a2 0x91407f89f50126))) (q (q (w 0xf3411085db0866 0x1c1c0038379106e 0x1b2049c01b0616 0x23140858093008e) (w 0x6e00d8051006a 0x255c01ac63114c5 0xb5c17f82f718ea 0x5447240478862)) (q (w 0x1462c78a1b002e 0x21b2036c6970a85 0x22ba00dc01b007a 0x281201ec9490a36) (w 0x215a049c31317ca 0x138c58d40b988ae 0xa440ca841e81ff 0x1e640d483e307ba)))) (q (q (q (w 0x4ce51c8a8301fe 0x9443fa8ccf109d 0x10fc08241418e22 0x3fc54181630f3a) (w 0xb2c40681e51472 0x21ca082c7f701e6 0x41c1954127824e 0xa54079815d11ba)) (q (w 0xd6a083c6ed12d6 0x4dc424415b8dfe 0x4de0ad81e7076e 0xc8c5d5843d1041) (w 0x115c048854f026e 0x117c30f8168826f 0x1c0c5b285cd0922 0x4dc093416f8a12))) (q (q (w 0x169466841378036 0x1e8436881c70ae2 0x61c10e41958d66 0x288c2c282990886) (w 0x25c42158561066a 0x1ffc43f80f3076e 0x6860ca818788e6 0x61c0d4c6411851)) (q (w 0x4dc0d0870316ca 0x217209bc01b024e 0x5bc0ad81878e7e 0x4dc00d81270a9e) (w 0x6560ca818682df 0x15c40d488ed0f2d 0x3cc0ca870316ca 0x6c09b816f0fee)))))) (q (q (q (q (q (w 0x26fc0b44137824e 0x6a42a785090b9a 0x1ffc0b4c70316ca 0x4ce0f4813282df) (w 0xb9a0cac30f01b5 0x68606683c70afa 0x144c44584ad127d 0x33428e808f012a)) (q (w 0xedc14f408f90da 0x1934239808e8353 0x21cc43d81a90ac2 0x278409b801b032a) (w 0x24ea047c857026e 0x2a7c1b1802d0486 0xdbc09087cd121a 0xb635186b3063e))) (q (q (w 0x21fc04781219092 0x71e0e7828e826f 0x21ca0c4c3bd0311 0x23c09b8849038e) (w 0x7ae29c88de826f 0x4bc0588225001d 0xba058c37d0272 0x2442a9807d07ae)) (q (w 0x159a017c36f0d66 0x4dc42b407d8442 0x28e407f870a825f 0xfc40eb81379506) (w 0x40c11e80448273 0x60438f80770896 0x37c07280f50916 0x295c2b180a1087a)))) (q (q (q (w 0x22e4395873509ba 0x2c8412d85bd098e 0x423981390afe 0x43c2a9809102a2) (w 0xdf41f881d71506 0x12f2022c6a317f6 0x4d466488a700b2 0x1662a986b30676)) (q (w 0x116363804510e5 0x11443a8137102d 0xdf41f881d700b2 0x4bc047801b10fe) (w 0x1de4c287fe808b 0x116439812f008a 0xdf41f881d70099 0x272466a404d8afa))) (q (q (w 0x1454263878911d2 0x2a0c2db8af50b7a 0x2862be85b1021e 0x21cc026847301e2) (w 0x4bc047801b008a 0x21fc046887c808b 0x131c2b18a80809b 0x16dc2de8b5304fe)) (q (w 0x6040eb80df1076 0x154c1be80b10306 0x1ffc2be83450122 0x125a078c87d0646) (w 0x22e42528cd5003e 0x290441d8b53098e 0x7e407d813785e6 0x15f4000847301e2))))) (q (q (q (q (w 0xdf4058818281e3 0x13209cc0910aa6 0x6c022887301e2 0x36c42b812f011e) (w 0x56c01684f6808b 0x12645f0402d8036 0x1acc3ff8849009b 0x5d450c40f18a9e)) (q (w 0x4be2c48461077a 0x2124026c6b30099 0x164509881482eb 0x6c07887ff06fa) (w 0x114326802d10fe 0x289432c40f1811e 0x28620c0ccc50992 0x21fa10ec31d13fa))) (q (q (w 0x193401680f10312 0x1562078c08f008a 0x22ec327882d0956 0x162429886790a3e) (w 0x215a112c0ed1616 0x23401640f181e2 0x134401423b811e 0x20c109423d909a)) (q (w 0x14241918489137a 0xfec1b78c7d0442 0x1fd41c7831f047e 0x8f40b4870316ca) (w 0x206211ec54f0d66 0x200c1be80591426 0x8ec11e887f02de 0x1fda0b7c01b011e)))) (q (q (q (w 0x6c0b7885b02d2 0x216c0c4888482df 0x884041800e847b 0xfec1b78c7d0426) (w 0xaa2041c119047e 0x151a08cc841043a 0x1cc28d80ed12c2 0x1c0c5b2838f03ae)) (q (w 0x3c411d816f047a 0x11400d86b30a9e 0x1ce187804581b6 0x1242078c22b0089) (w 0x85428680c115e2 0xbc09c80b11412 0x2442a9837d00b2 0x1cc02285f70ffe))) (q (q (w 0x21ca017c08f0036 0x15f409b4059849a 0x1640d8887303f2 0x21fc424853308e6) (w 0x167c01d40598036 0x20ec51c8c9f05e6 0x21cc43f887b0afa 0x16411f81cf102a)) (q (w 0x3c41878473011a 0xbc00d808f008a 0x21e44c2884e805f 0x15f44bd84768077) (w 0xbe017885680b3 0x164c15381cd174d 0x205421183030b46 0x1ffc43f88490166))))))))) (q (q (q (q (q (q (q (q (w 0x1c0c5b2838f0106 0x17dc047830f02d2 0x6c2a786b3008a 0xbe42b802f0476) (w 0xa43f385f910e1 0x21fc03c8872808b 0x278442b802f031e 0xac057402f805e)) (q (w 0x6140c18ca50612 0xae0eb8c4f0202 0x146c3808a6d1601 0x211c39f8949109e) (w 0x147c2ac88ba80e7 0x1ca44a483ad077e 0x37c48240839506 0x75c0c181850206))) (q (q (w 0x1a9435987010106 0x2340158082811b 0x2442a988b50d66 0x21cc01787270036) (w 0x154c187887d00e6 0x21b443d801b005e 0x21b2015c30f0002 0xac38380030b82)) (q (w 0x794402402b805e 0x28e406b40739036 0x20e0f2889901fe 0xac3ff81ef020d) (w 0x1cfc52582d2811b 0xbc424808d0ffa 0x2234142408d8056 0x44c287fa811f)))) (q (q (q (w 0x23e046808f0056 0x246c3b789ef10dd 0x21f404785f9008a 0x21aa022c08d0056) (w 0x23402288750256 0x5741e1404590fa 0x72c34b88a50206 0x153c1c781d70b4a)) (q (w 0xc43686b309ee 0x6c01580450e0e 0x18cc152402b805e 0x187450386771672) (w 0x25f468686e10dba 0x1cfc43f40458afa 0xac0178747011b 0x1a94354884a8057))) (q (q (w 0xcdc4c28848811f 0x21cc017802b015f 0x2a0c49f8b5c8163 0x20540ec80ff1472) (w 0xbc00d8473066e 0x294402b801110e6 0xbc015887d0162 0x32405e887e80af)) (q (w 0x22942b8814b01b2 0x1a5c5c480a70b8a 0x293c0e5852317aa 0x1c1c2a7802d1796) (w 0x1c00d86b300ae 0x654017802b06f2 0xcc4361815c8057 0x23944968354805b))))) (q (q (q (q (w 0x105c13b8217045a 0x1ffc18980910aa6 0x15e047830b0646 0x15c047c7270ffd) (w 0xbc015801b1092 0x21b439f80cc80af 0x1fc12a405780ae 0xc8c17e841704e6)) (q (w 0x168c251407f8616 0x2ccc1ff8423126e 0x204a053c6b30e0a 0x212405381c1058a) (w 0xac185801b0646 0xd2a053c057005e 0x29c436835d0316 0x31202bc05701e6))) (q (q (w 0x1ad4048858d0276 0xc2c19187ff06e6 0xa8c0b5848e814f 0x2442c684170062) (w 0xfe421c83330646 0x1ffc1b9830b0e0a 0xc8c59980a708e2 0x1ad405d801b0666)) (q (w 0x15c015830b0e0a 0x3cc0164031805e 0x10e41d281d70062 0x1ad41fc83730176) (w 0xac382830b00ae 0x341c7402d805e 0x11cc01689e10116 0xac382864d0036)))) (q (q (q (w 0x16ec03f400d805e 0xde4382830b09ce 0x7ca016c64d12b2 0xb41e689790e0a) (w 0xac00683230616 0x2052006c01b005e 0x1a6c197401b8266 0xb605c88488057)) (q (w 0xae21a84690055 0x4fc08682271019 0x54400888dd01de 0x36a017c37f0626) (w 0x6c43e403193f2 0x1ffc09d83771196 0x215c439800d0496 0xc5c64c401b805a))) (q (q (w 0xd1429981330252 0x58c0ae8037087e 0x21cc43e80f303f2 0x6bc5e0854680af) (w 0x214442a89b3101a 0x6c0a8855b00ae 0xb412583450d62 0x333c14f401b801a)) (q (w 0x6e00d803080af 0x1ffc0f386ff0065 0x8ca018c73f068a 0x3412580310d62) (w 0x21b442b801b005a 0x4c200dc01b0006 0x118c23580910aa6 0xdfa018c7ff005b)))))) (q (q (q (q (q (w 0x21cc0fc8163087e 0x175c01880f31092 0x3cc4b0871a8063 0x1a743e982270ffe) (w 0x11ac018824b0942 0x6c42b802d08c6 0x3e40a14031801a 0x25428981bd01ce)) (q (w 0x21b4066851d0376 0x6c23988731092 0x24342e540338062 0xddc24a8277053a) (w 0x1ffc125846b0122 0xce006801b0066 0xc4019805710e5 0xa34007403190ae))) (q (q (w 0xd4c2a289450a4e 0xce2a7868308c6 0x3400d846b10da 0x130200dc0310006) (w 0x21fa018c24b113a 0x3402bc63d117a 0x2460b2887280ff 0x24442480310ffd)) (q (w 0x6c233863d00fe 0x2362018c533001a 0x1ac437e848d03f6 0x1a2443f807f8c7a) (w 0x1ac4424824b0bde 0x175c01784670c7a 0xbc6678872805f 0x6c01881510ab6)))) (q (q (q (w 0x213a017c857001a 0x40c5074031917a 0x92c11680310762 0x6c31e802f14aa) (w 0x2f7427c4031801a 0x295423385530f1e 0x2b0434d84630c7a 0x2c65058846814f)) (q (w 0x2c44fd86ed0ff9 0x11cc3268031076e 0x29c31e8a550496 0x215c006801b005e) (w 0xfd4277858a805f 0xf245e1812d0802 0x119c125889d06ee 0x25bc42485a50c7a))) (q (q (w 0xc614f800d0afa 0x2f142d78be50c41 0x1eac07380f90a3a 0xc44b780910626) (w 0xedc4398ccf0afa 0x215c017801b053e 0x11bc21a8d56805f 0x2743818b690d2a)) (q (w 0x119c01789e10063 0x47a00dc00d0036 0x1ac4380845b07a2 0x2014194815c805f) (w 0x40c0a3802f00e6 0xd840ce8699064a 0xdcc1258521018e 0x6c006884907f2))))) (q (q (q (q (w 0x294a017c73f10e6 0x116c59684330c62 0x45c40a40918e02 0x14427684fe8163) (w 0xfc5ad80b10167 0x26ac3f140b18852 0x2c205cc57f03fa 0x108440c40b187b2)) (q (w 0x2214401809f11ce 0x239c0588090813f 0x3443f86030bae 0x21f400d8727005e) (w 0x239c0588bf28123 0x180c00d800d0bae 0x24404f802f10fe 0x2e2048c02f0036))) (q (q (w 0x203c25a87f90e4e 0x21a438088e708b6 0x6c006809110ce 0xacc0614091805e) (w 0x24f435e85f3057e 0x11c1d281f700b2 0x1440d583130a66 0x1aa427685bd03ae)) (q (w 0x2ca023c57d0c06 0x10a401f84470f92 0x11a01fc6030d52 0xdfc01f83d9011e) (w 0x175c30181ab00a2 0x14cc00d800d0d62 0x244017887d0afa 0x1282017c87310c6)))) (q (q (q (w 0x118c42485210d3a 0x6c017803f88d6 0x239c0e44047801a 0xb400d804710fe) (w 0x6a023c00d005e 0xe201fc00d007e 0x6fc2db40398b1e 0xe4298408f836a)) (q (w 0x1ffc189857d01e6 0xb42eb8047007e 0xa7c439800d005e 0x3cc13f402f8e7e) (w 0x1b6435e88b28073 0x18fc30d887f0afa 0x18f423388730cce 0x34017830b0e0a))) (q (q (w 0x1a644dc402f8036 0x10344dd403f8a42 0x278401f8848808f 0xfe006801b005e) (w 0x232019c46b0065 0x6c017803f0016 0x6c090887e8037 0xfe18f856a805f)) (q (w 0x71c42b408d9092 0x2440c488548123 0x3404688490ffe 0x1122017c02f0036) (w 0x23632086fd04ea 0x24643182ab10f9 0x21cc42b800d005a 0xb6439802f00ee))))))) (q (q (q (q (q (q (w 0x21fa03bc1351029 0x1ac404fc63d011a 0x1da40d381528163 0x234c41d8b530526) (w 0xf8451c8b81032e 0x16c4431881503d2 0x5c2059c57d0d52 0x2e635882470d2a)) (q (w 0x16dc19c83a505cd 0x21c64381f502ee 0xa24110807d0096 0xac4c980b909de) (w 0x119c1be80b3026a 0xae358863d0afa 0xbe466089570ae5 0x186c33482d70606))) (q (q (w 0x137426388b9198a 0xbcc24f85b71076 0x119c31e864d03f2 0xac3ff404b8afa) (w 0xac05387fe8057 0x18f404685330096 0x6c42b80b10d62 0x21cc006802d005e)) (q (w 0x682016c29f0057 0xac43681f5077a 0xae4398857005a 0x2bc016c31f0a41) (w 0x21cc006801b0056 0x1a8c0a780628057 0x21fc017c6b10dfe 0x12e006801b0056)))) (q (q (q (w 0x1ffc031c18910ad 0x6c424803f00fb 0x205201fc04b001a 0xe940eb8857110e) (w 0x3f40438493030a 0xdf42a887410a16 0x34025803f00fa 0xc436802b0036)) (q (w 0xc4436403f8056 0x75c55d88488097 0xf34122843b01be 0xcc2f483f305fe) (w 0x1c1c4f08bcb0bb6 0xfc0038379005a 0x34358801b0056 0x101431c86f8801b))) (q (q (w 0x1dcc1a1401b8506 0xae1b088f714c6 0xaa016cced10e5 0x43c3b2401b8036) (w 0x22645188159170e 0xae07986e903f2 0x40c2258bfd0de9 0x1cb4163823907b2)) (q (w 0x35419840338d66 0x1c8418a838b0f7e 0x338404c81b905b6 0x214431884ed0ca2) (w 0x1b1c3698a350df6 0xfe35983d90c0a 0x3203ec4550901 0x34016803f0b72))))) (q (q (q (q (w 0x7945188082807f 0x21243a381048107 0x41401e8840810f 0xf6016803f008e) (w 0x20343808a17144d 0xf6359802d007a 0xb401e88e710ad 0x212c3a38858807b)) (q (w 0xca01ec02d007a 0x21b438086a90c0a 0x2bf201fc87b0052 0x11f424e845f09a6) (w 0x1c043598b011266 0xf401f8126808f 0x21f4006802910da 0x1a42cc896c8053))) (q (q (w 0x15f43f987d100fa 0xa40168186807b 0x3401e887e807f 0x26da01ec02910c6) (w 0xf401f884907f2 0x20145418082807b 0xf0a039c1b100e6 0xa401e80731182)) (q (w 0x1cfc427403d801a 0x356434c801a8107 0x285c041813b06ea 0x203c0c987ee8037) (w 0x1a5c45240839036 0x156c041814706ce 0xfc014801b1092 0x15b4453401b807a)))) (q (q (q (w 0x26dc4058201026a 0x20e2a98a170d66 0x75434780a51135 0x2360a382a10f6e) (w 0x34041873f00cd 0xfc014803d0036 0xf6403886c8037 0x6e00d803f801a)) (q (w 0x6c033c73f1105 0x864472401b8052 0x16dc57c88e9179a 0x6fc07f8a831472) (w 0xb1c1f283e7036a 0x1aa41898a450e5a 0x1acc22889488107 0x15d204cc605046e))) (q (q (w 0x151c2a286970896 0x26400640a58d66 0x19e01480670036 0x26a204cc0e70f91) (w 0xb1c396807d00a2 0x1602028c6a90c0a 0x1aa447284770436 0x1f611b83130b2a)) (q (w 0x11402088931511 0x14403e80f91352 0x1cb41898595100e 0x26404186a9058e) (w 0x2ce2020c6050afa 0x76c08885310c3a 0x104079803905ca 0x21bc2be82c70132)))))) (q (q (q (q (q (w 0x1aa4189806710fe 0xb400688070036 0x6e439887d0052 0x29c2014c1e117d9) (w 0x18c446888bb01ee 0x1bfc49a815b024a 0x232016c5510d66 0xb443f4039880e)) (q (w 0xb600d800d0c02 0x1bec69e82cd04a5 0x1cfc016404180aa 0xf64107841c805b) (w 0x2e1c41840458ade 0x114402832903c6 0x1460d8800d05de 0x6c02885bf10b9))) (q (q (w 0x2a5c0224051805a 0x34177887f0dfe 0x16a442480511a4e 0x11639f802d0036) (w 0x8a028c13d0035 0x13f417d8a9f17ce 0x1b3c3ba86f70422 0x81c4dc83f90fda)) (q (w 0x5e4079802900a2 0x1c1c527800d00ba 0xb4022873f0036 0x201407d881a8047) (w 0x170c0a4873f10ba 0x1c1c05285510a9e 0xcc1ec81030dfe 0x6c011872d058e)))) (q (q (q (w 0x8e00686010d4a 0x21f2014c1030149 0x6a011c87b0046 0x1e8200dc02313c2) (w 0xe6a011c6ff122a 0xb7426687a9075e 0x1944b4804304ce 0x1e743e287bd0332)) (q (w 0x6e42cc81b30f32 0x16f43f987d100d2 0x290a016c60509da 0x3dc1c987970af2) (w 0x2e7432984a909c2 0x336c1ec89b10c62 0x181400d83b505de 0x10e00688490e8e))) (q (q (w 0x215c0218ced10c1 0x4ec49288490e8e 0x342021c01b1092 0x10c43f404587f2) (w 0x1c441ec87748087 0x146369840d0f5a 0x112016c57d0059 0xb442a40458276)) (q (w 0x1c444288251101a 0x175c4928051008a 0x212402186d30276 0x115c016c00d0036) (w 0x86c2768b388087 0x14c404c80bf1506 0x3dc2bf81df11ca 0x343548313148a))))) (q (q (q (q (w 0x10c53c4045805a 0x5b2022c04510fe 0x6ac05f84e309d2 0x66c18986a9148a) (w 0x7da028c57d0132 0x1761d780558d82 0x2a144d482dd009d 0x1743cd84290762)) (q (w 0x16542be809900a2 0x5443028533008a 0xb40cd80430626 0x1ca016c873001a) (w 0x340d88133010e 0x1a7c2164043805a 0x6bc2038ae31196 0x18ec4738841070e))) (q (q (w 0x51c07540458d8e 0x114427885d1036 0x3400d804319da 0x5043f74043805a) (w 0x116369840d199e 0x13e420871104a1 0x1a7c37d85eb06d5 0x51c2a285470d2e)) (q (w 0x146358855b1092 0x223c28d85a508ed 0x285c02884631092 0x88c0228815009e) (w 0xb400d80430da6 0x138415c404390e6 0x1163028ac708fe 0x10c01684b50ffd)))) (q (q (q (w 0x3401587fe809f 0x13c53c8043005a 0xac01d88048057 0xae0168043068a) (w 0x10340bd87110151 0x55c533402d8da6 0x13a4279803718e6 0x173c303826709c6)) (q (w 0xb454282bb05ba 0x2643cd84290762 0xac2be805d0b2a 0x181400d86b1009e) (w 0x34021819b0626 0x194a015c87d10e6 0xb61778cdb1226 0x215c4dc800b1091))) (q (q (w 0x30a431883d9005a 0x1b1c0a782d50ade 0x1814015801b0dfe 0x21f439f887f001a) (w 0x21c2015c03f0037 0x6c015802d82e6 0x9e420e401b801a 0x23da015c2ef03d2)) (q (w 0xdc40e7813b1206 0x77420e403b863e 0x203a01fc2ef07c2 0x181401f86a30492) (w 0x75c1ec855c8087 0x1f8a027ca3719b6 0x10442ae807b03fe 0x317a028c6c707b2)))))))) (q (q (q (q (q (q (w 0x1b7c11b857508a2 0x7d420e40678d66 0x4d4027805100d3 0x212401f86b30086) (w 0x18145fd82ef0076 0x21fc36386a3001a 0x3f43ab40438036 0x294293800f0fd2)) (q (w 0x205409a88a70a96 0x1b1c5fd80430aa6 0x212401f887f0d46 0x6c30282ef0076) (w 0x186c3164043801a 0x11e403380b50ae2 0x13c05283a51192 0x204c36f81350aea))) (q (q (w 0x212401f804310ea 0x1a8c36386b30a66 0x1814177803b10fe 0x212201fc01b001a) (w 0x6c00682ef0076 0xac35182488087 0x21fc30282ef0076 0x128c042850a80a3)) (q (w 0x118c2a982ad17ba 0x2fec3ec8051101e 0xec01586c70d46 0xae43f860505de) (w 0xac09a89250121 0x6c006803f0086 0x11043cd83508057 0x14b429887c90d02)))) (q (q (q (w 0x33dc1d483b90346 0xee35482ef19b6 0xd2015c02b10e5 0x8dc1a781c507b2) (w 0x1c0158856806b 0x4c3ff402b8036 0x14cc0098872807f 0x34015801b0ffe)) (q (w 0xfe299803e8057 0x10e51c83e30999 0xadc13183810ac5 0x28402188b9035a) (w 0x1a1c34c86bd0db2 0xf6426384ed0dea 0x10742db85bd074a 0x14cc57a883b146e))) (q (q (w 0x18142d882ef0d66 0x602021c1f50afa 0x1c4402140518692 0x6c01586d3081a) (w 0x1c42b402b801a 0x1fda015c02b0036 0xac01f40438026 0x142015c00d0036)) (q (w 0x28dc08783bb0756 0x21ca01fc2ef0c0a 0x1b5c070402b8056 0xeec1d580050302) (w 0xbbc0878a37083a 0x163028a311596 0x5141f283e70ec9 0xac2a8817480a3))))) (q (q (q (q (w 0xbc01140678036 0x216403788508047 0x1022037c83305e2 0x248c01a844b0d2e) (w 0x1ee419885680e7 0x18d404d407d8fc2 0x40c29681c501ea 0x8dc052858908a2)) (q (w 0x284c42c8851023a 0x992041c6050d66 0x26c10f879b00ca 0xf9c4d7874d01ca) (w 0x40c5238a4d00a2 0x1ec3f0808102fa 0x21442c4864f105a 0x142c00880fd1426))) (q (q (w 0x181435480070106 0x294081807280cb 0x1ee509885880e7 0xab404483910945) (w 0x20e28584630d06 0x1c032807300f6 0x8c43f86050aa2 0xac2a8801b001a)) (q (w 0x102c3f4406580ce 0x56c037863107b2 0x1c01782d50ade 0x181403386a90036) (w 0xac032820d001a 0x834509807c80df 0x34032806f10fe 0x19c015801b000e)))) (q (q (q (w 0x1be09a80a480cb 0x280440b8697009d 0x13e35980a5114a 0x13c09a812f102d) (w 0x203203dc6050aa2 0x1ec037c85900de 0x7c203dc6050aa2 0xfc66d80ad031a)) (q (w 0xd0413483a50582 0x11a402d8081004e 0x151412b868b0d3e 0x1344c88007114a) (w 0x2443f86050aa2 0xfe17780fd0022 0x286452380e5012d 0x203c2c483bd105a))) (q (q (w 0x1aa401f8103026a 0xbbc008887f0c0a 0x8c43f807b0a16 0x34003806700ca) (w 0x4600d802b0aa2 0x14945e88171167d 0x1d5c0e884690d2e 0x20343ed8b29026a)) (q (w 0x142c00480fd0022 0x1c359800d00f6 0x21fc03280671322 0x6c01585510046) (w 0x1bc03b804e8013 0x20c3028551000e 0x6c00680230012 0x194033802b0aa2)))))) (q (q (q (q (q (w 0x267c1ec856e8013 0x80c120880d0d7e 0x19400481d7041a 0x34015801b000e) (w 0x10741dd8d5e8013 0xbbc0f18a87146e 0x213a01fc7ff0023 0x14d2027c85d01a6)) (q (w 0x267443f406587e6 0x3b4548406785de 0x19c03bc85100df 0x24015800d0ffe) (w 0x73c1778a4880cf 0x1f63fa807b8fee 0x19c03e801100ed 0x19e00680090036))) (q (q (w 0x1fd403bc5f11085 0x6c006806701a6 0x201203ec0090056 0x57203dc7f500f6) (w 0x28c46b3841d0b42 0x13c17781e301da 0x89442c404f801a 0x1ec02780110103)) (q (w 0x153c1c780230e0e 0x1814359801b00fa 0x8e004802b001a 0x23f2027c06f10d1) (w 0x1941e6807706da 0x13c01f88570e0e 0x2400686b30ffe 0x6c0158023005e)))) (q (q (q (w 0xd041d2841e807f 0x1240078027004a 0xbbc10784bb0916 0x2f5425188570b8e) (w 0x1b242a2839f0a4e 0xd4c34182ad0e0e 0xfc2a7838f08c6 0x3400d81b10046)) (q (w 0x213a011c0090056 0x52201fc81b0072 0x7b40818841142e 0x202c038810902be) (w 0x1be3fa8843063a 0xe600680391029 0x153c27b8225007d 0xe43fa884b00de))) (q (q (w 0xac00686050d66 0x1f4a01cc0230012 0x280c40a89a5045a 0xc7c17781cf146e) (w 0x215c5288814807f 0x18143ff8849007e 0xbc0118009001a 0x8e00d802b0072)) (q (w 0xe141d281cf146d 0x94013833f0682 0x12ec2458049001e 0x2f5425188570b8e) (w 0x1b242a2839f0a4e 0xd4c34182ad0e0e 0x8c2a7838f08c6 0xac00d800d0072))))) (w 0x238012 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,852055),(1,1843287),(2,37783101119882035168804889),(3,12953264180),(4,131955824992369),(5,139103321989175),(6,40),(8,4612194960922160390169),(9,436896446344929305),(13,1966133),(14,1771072099552969424901),(17,1080982118807248950),(20,65289926827572660328013847),(21,131956429480049),(22,131955757547561),(23,139103724904500),(24,1085495069049102551),(25,633890284230819019451733024809),(26,75565796294297008313016342),(29,34154847921516100110852129),(30,14362222633),(31,343040352915627731725870047719202333376537),(32,5071211536932823300849123598712873),(33,58034047588597055239913513),(34,279801652402977180560809672710),(35,626470203914054466486335447081),(37,1085495069049102422),(38,8302007728898592415796),(39,9298059801247560753177),(40,980484176455039838314484121604),(41,348489191548199489154535333897286492471469),(42,68725986787387),(43,132506655055996),(44,68725986787348),(46,68725986779189),(48,391835709717291015),(49,12885925913),(50,1153056760040792236),(51,72543482177654931763675167),(52,53330676531248),(53,47757882784791602393194516),(54,1130538760897487046),(57,557138307605685546081766006825),(58,1085473616692674584),(59,60453006280151121938079769),(60,8389402689),(63,9335151512112833814711),(64,40878426359450086794190876433254449177),(69,1013416031312281672),(71,436899745617928215),(73,37783064348000424477237268),(74,6510272580),(76,6174449683),(78,132506655138011),(79,9076883578783318114356),(81,7083837984370923388952),(82,65289927034738796164210729),(85,1139544862318403799),(94,77380329122719172601282612),(102,1015895),(103,140754468397086),(109,1753192),(110,37783101295548811062992921),(113,22972247214586688088096772),(116,900803498021822473),(132,328785314934104084),(133,1139543211977138369),(137,6715299469142098518048),(138,633901169101698146527235145905),(140,5111763975229166818192989100621876),(141,1787976884513071108),(145,391843407506776071),(151,4612194982366798159927),(162,35665599322618872151064580),(164,594280740024611149214049886358),(166,562987890935029813),(179,968374536742576180),(191,10201571393),(196,8389140505),(200,83014805782536),(205,30240126869509),(211,68726725247027),(212,117652106747957),(214,2324550991755692310558),(219,9445768912415271485630),(220,436899746759041055),(221,6510272532),(225,100608803848216),(229,633901471665230476706299257048),(231,100609676443681),(233,68725651243028),(245,42540427923887283947857400059070234676),(258,1085473625686139025),(261,1153056758363160766),(276,94569074032681),(280,596756620472116792888850251817),(284,9445201396730083860521),(295,1085495069048840375),(297,1035923583015108649),(309,9335065929423040995380),(310,1139543211305787444),(314,9445872511701120294964),(319,68726725287956),(323,1085491219683835965),(331,633893310124473304974120509492),(335,1753212),(342,1040450275608486089),(344,132503433084980),(353,1139544862318452929),(354,3691241497),(359,247720521171632135),(362,139104194666711),(365,2361467000100808409132),(386,77379554359468629777588276),(399,12282388532),(411,12952436760),(414,9002857885867223187508),(419,53331481927712),(423,34088551759894),(425,1040455223410835657),(428,626470203914094998882981716151),(431,67294276837966923028887300281303449604),(436,9076653868809882615860),(438,106115288719412),(450,864792845495762985),(455,1153045214095024288),(456,68010047270111171421732997),(459,12953575478),(463,134704671678662),(472,30240126844950),(481,138548666081304),(486,106115557072948),(487,8187994189),(490,35667148849124362691092516),(502,1044962114592628775),(505,12953575596),(517,35667370430758767011749929),(529,1153054010187808927),(532,34088551882790),(546,40134926139417),(552,74356870474682381017473062),(553,436899747228819487),(560,8389607489),(562,88515585318937),(566,131957033336873),(577,563003285842427935),(578,9298194924633638494261),(601,132505044263071),(618,1677860872),(620,8389058613),(634,831929559901807477600748306448),(635,626470203914094998882981691544),(649,563009333559304245),(652,8389271629),(674,118761685827734),(690,563000534983155748),(695,139103322169534),(707,4612104896077579534380),(714,562979093835259945),(715,2361467001749404704798),(717,4132561606655657492524),(718,53332152868895),(722,10200981525),(723,9298285040065083605182),(725,1085491218744877209),(728,68725651284027),(732,9335088364399861604393),(745,328789163828887559),(766,633890284230819019452202803241),(800,139104395911375),(802,3837386676580274069545),(807,8389361723),(833,1040455223679312073),(849,16980549684),(853,1085491219684073617),(868,118761685827763),(869,47832447107091),(879,463901001410486280),(891,17181819070),(905,213856219611140),(907,216055242866692),(908,633899657944423615042935562332),(910,213858904293420),(918,463904850171043881),(921,468430989786751023),(923,342312608973602825),(927,1024053),(935,35735805804564),(937,3350821),(941,126454038577173),(944,22541666271237),(948,222105241501740),(949,224854020571180),(950,33852284393686771224117264),(952,35738289086495),(955,8523364151435908800665),(956,3187007),(961,8302003217603390611639),(963,3219781),(964,3252549),(970,3285319),(972,222657145061452),(973,17531453724441157293981700),(975,1639371844329447468),(977,126458938441830),(979,3318097),(984,1153058959735447742),(988,13422633001),(996,6174179347),(1010,4132561602807366795308),(1045,37781182613461273590161429),(1051,132504104656948),(1053,68725986926624),(1065,562985691106377760),(1096,68726725247044),(1103,1013428127752708249),(1104,17181819091),(1106,118761685926038),(1116,3505286745255513260062),(1118,139104396099799),(1119,10773267874351486959653),(1122,132505581133996),(1127,132506654875838),(1129,436892599463444511),(1131,65289927250954462923260038),(1138,30240126828564),(1159,1085494518890438832),(1173,1040449724912754841),(1177,140754468913390),(1182,32989040255012),(1183,3320765255824928448516),(1184,531458844581601318),(1191,14942299601101434486815),(1192,950360687451996212),(1194,508942496181854240),(1195,16845750444),(1196,106115153920052),(1198,554007629043908630),(1207,563000535318700052),(1211,68726725246996),(1213,68725651431484),(1214,68725986852924),(1215,9002839868169843277876),(1218,6510010393),(1219,14610258207774662557727),(1221,132506252337342),(1223,563000534983155732),(1226,15053106175678301700140),(1227,360328107062009881),(1232,1153045213624377377),(1235,4169292949822187552793),(1236,1744443222983347055652775141621764),(1239,8389279764),(1251,1751935993403334700),(1253,468412297619251205),(1257,869295895434641574),(1259,100615985504308),(1264,1843414),(1270,132506654875825),(1272,13429734148748377161748),(1275,4132561604457372418052),(1277,37783064370518422949650485),(1278,1135007166018068534),(1279,1153056760711856300),(1281,1135017062092513341),(1286,64986477977637079157751860),(1287,1085494518219350166),(1290,831933489464146074151082524688),(1291,106115690315806),(1296,4612122914874605248537),(1304,22542136057861),(1307,508942496047636512),(1308,53332421115935),(1309,139104395567156),(1312,68725987065888),(1314,4353679326865501970439),(1318,25087350827038277195972612),(1323,6510305348),(1341,1139543211305590836),(1346,2361467000100271521822),(1347,1787951594202193945),(1348,2361467001749538963486),(1351,132505581109372),(1357,139104395911358),(1359,118209782145156),(1361,123315045791165993712189484),(1362,68725651152941),(1364,1135039613288546406),(1374,141295566585920),(1376,1085494518957662409),(1377,1135012121739755550),(1384,74357203016034098152145046),(1385,2147688456),(1390,1085494517548261569),(1391,15435898921),(1397,1108003719927218247),(1413,8389279769),(1422,609123927916993239555825434662),(1425,19608344260406572436115033634510094340),(1436,2804229396311381688324),(1445,1153022671958982828),(1447,77380144848956865694474416),(1449,563000535318634528),(1458,9445818456959310553289),(1460,140754267545831),(1476,138003206561927),(1489,128108541313065),(1514,123709689569481),(1530,139104396042430),(1531,123615321494837635043082244),(1535,9076870059187202670742),(1566,68727664689229),(1615,563003286044024863),(1634,8389492827),(1654,6510092341),(1661,531472590289100822),(1670,8389353532),(1681,9335065921169186537502),(1697,468400752277233669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076022 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1b7a01cc0090ffd 0x1be441886900e2 0x17f203dc2c50ffd 0x21fc37f856f07b2) (w 0x1aa440087f7025e 0xec4aa407d8c0a 0xf642fe886510b2 0x181435486ff0ade)) (q (w 0xbbc0c4806e8077 0x216406e885080df 0x1f401d806f10ba 0x6440a4403b8c0a) (w 0xffc076807100df 0x2c2a03ec81b10d2 0x20e359823708a2 0x1d6c03883ff00dd))) (q (q (w 0x1f40418865102e 0x1ec01d800b0ffe 0xac30280230012 0x40c4ae400b801a) (w 0x201411b80a508c2 0x2162037c8010fee 0x1bc03988830312 0x153c1c784f70e0e)) (q (w 0x1aa41a280090016 0x3401586050046 0x195c23683ec8017 0xbc427889a7132e) (w 0x7b4084406f8c0a 0x18c03dc85d01da 0xac00587ff005e 0x18e00680090036)))) (q (q (q (w 0x1f6434818910a1 0x2c3ff802f00c6 0x18e00d802b0012 0x1fb440d83ff0609) (w 0x112027c707009e 0x146c28f810315d6 0x2c2c167815f0f92 0x1bc02780ed0b12)) (q (w 0x19443186b300e2 0x1acc3ff80630e0e 0xbc00680230012 0x11600d802b0016) (w 0x3c012802712a1 0x171c25d848b0092 0x149c5ea84a3070a 0x1a0c15687070a8a))) (q (q (w 0x153c1c7846306a6 0x8c1a2800b008a 0x24015801b001a 0x15bc1de88048017) (w 0xbbc51b841d07b2 0x1f2007c1d70fee 0xec03384451a46 0x24005800f03ae)) (q (w 0xfa011c00d0056 0x280c4fe807b0022 0x463028857146e 0x1194434800510a1) (w 0x3c011802f0022 0x2400581d70036 0xcda007c00d0056 0x3c10880e915a6))))) (q (q (q (q (w 0x24006802b0036 0x102007c00b03ae 0x1acc45285450d2e 0x8e1ac826a8023) (w 0xc7c3a781030021 0xf642b7884f01da 0x2102008c2ef083a 0x75c008885d0046)) (q (w 0x2c00780390a9e 0x46006801b0056 0x1acc00881890101 0x181401c800f0a9e) (w 0xe12008c00d0056 0x16c19e8391153e 0x40c0ae816101be 0x1b241cf84a3074a))) (q (q (w 0x1a0c1568a370a8a 0x6c008885708c6 0x153c00581d70012 0x340158039001e) (w 0x216400288828023 0x2c0eb800909ee 0xe4007854f00e6 0xd1400686050056)) (q (w 0xe4411440058022 0x37c02d895112fe 0x128c081815d02c2 0xab42a286c9073e) (w 0x1423183530d06 0xe40088345070a 0x75c004800d0036 0xac007854f0016)))) (q (q (q (w 0x4614b88d6800b 0x274c5a5828304a5 0x44c34c8b8906da 0x3435980470396) (w 0x42011c7070a9e 0x1acc23180650f06 0x1d6a008c7070a9e 0x44011806b00e6)) (q (w 0x1410482110072 0x2c0eb800f0a9e 0x34302802b0012 0xd2002c87d0036) (w 0x1b2004c6010052 0x1acc11c80090896 0x154402640098c02 0x18042a780728017))) (q (q (w 0x34002803c801f 0x160068005005a 0x28e41a388d30f31 0x2b7c5fa887e8023) (w 0x21e200dc00d000a 0x2a6c436402384da 0xf6443f80cd000a 0x1ffc51d8166804b)) (q (w 0x334436801310fe 0x2834011800d000a 0x1432680cd10da 0x9e0f488528047) (w 0x1c4a014c02510e6 0x6b43dd82b70ba6 0x144c10c879f13ee 0x25ec2958565029a)))))) (q (q (q (q (q (w 0x15f44c780f901ce 0xa4002864d076e 0xa64398025001a 0x20ec64f8483129d) (w 0x7a420f83bb0ed2 0x2b0434d87768057 0x2b7c016c7b90ffe 0xaa017c00d000a)) (q (w 0x27da015c3dd07c6 0x295c662801708f6 0xadc45c826304ce 0x20ec2db81ad098e) (w 0x21240e785bd16a6 0x34002864d0b62 0xa401585330afa 0x28840174017804a))) (q (q (w 0x3429980171092 0x114c4364017804a 0x275c3fd402b8afa 0x21240008a211022) (w 0x38a017c00d0056 0x18404a81bb1076 0x18240e180131462 0xac42481cf005e)) (q (w 0xa40068025002e 0x93c42b401790e6 0xae00387f48053 0x290441d8483130d) (w 0x2102017c1e5150e 0x20dc002402b8056 0x1fdc09d8368806b 0x34017802b006a)))) (q (q (q (w 0x233c42b40398d66 0x7bc10281128077 0xac3828007017a 0x1400688411016) (w 0x256442b403d8d66 0x14326873f1092 0x1200bc017004a 0x1061ec803f951e)) (q (w 0x144c4be85950fc9 0x1b82022c3b70626 0x11e2be897d0f3e 0x20ec2db8aa30b79) (w 0x1dac3dd80470822 0x15f41ef83db138e 0x1240fa8b528093 0x5c02080498afa))) (q (q (w 0x12414f80050c9a 0x106002864d002e 0x26a407980710125 0x165404c819b006e) (w 0xcb404940498626 0x99c130860913f6 0x16543cd83b10092 0x66c189805d0132)) (q (w 0x22fc1ea40498afa 0x1efc4fb871d0ea6 0x350c33d86c10f76 0x25f402386e112f6) (w 0x1aa42be81d30dba 0x14ac0088442809b 0x293428c878503be 0x23c0dc871d0ed2))))) (q (q (q (q (w 0x461c5857d07ce 0x13e2be89f104fd 0xd7c41d805f09e9 0x13c072819f0e26) (w 0x1d443a987a70f7e 0x98c133821f0e92 0xe2c2be80110b2e 0x350c2984011809a)) (q (w 0x32c1aa404d9396 0x124008405b8636 0x2fda008c57d009a 0x110c49f878d09ca) (w 0x15f401781b908f6 0x1dec0728716805f 0x9a411a802f07d6 0x1b84256829904c6))) (q (q (w 0x1340e9897d1a1a 0xf1413d827d0afa 0x7c4fb40118022 0x15f402c897d0dc2) (w 0x14ac41d8442805f 0x144526878903be 0xe2c354857d011e 0x67c05b8a1480a3)) (q (w 0x1e9c3df804f034a 0x97c10f87510ea6 0x14c202fc6090afa 0x1862be827f13ee) (w 0xde01b81551351 0xd5429589f7034d 0x18402d8037149a 0x2a1415e805f04c2)))) (q (q (q (w 0x1242be80510b2e 0x44304802f0716 0x3d402740378d52 0x982024c71d0f76) (w 0x7200cc0210032 0x8bc00c8531002a 0xbc1c580370092 0x5600886090afa)) (q (w 0xfac52280e50e25 0x12b422187850ef2 0x1644be86e10cf6 0x1824354857d0dba) (w 0x9ec13e83c5001a 0x16400f897c8033 0x9fc00f8890803b 0x5400c801d0536))) (q (q (w 0x1432685330022 0x15f40208017001a 0x67c41d4011804a 0x1b2c0d381231672) (w 0x1934017859713ee 0x18242ce857d000a 0x6ec04a801f0002 0x19ec0914015801a)) (q (w 0x33ec29e83cf08ba 0x1e1c3ca811b0886 0xfac3bd877f0efa 0x7c00a827d04f6) (w 0x6ec04a86010c12 0x21b4000851d0b3a 0x3402080250022 0x4643980170d52))))))) (q (q (q (q (q (q (w 0x441ec856f10fd 0x5e008800310da 0xef420f89a10db9 0x141435e80170033) (w 0x1acc37a86cd0946 0x441ec898b0e06 0x27840084017800a 0x243c3058114803b)) (q (w 0x1424381863d0f62 0x5e00b801c8043 0x22c18384730461 0x1934006884f10ba) (w 0x162436e401d800a 0x1fdc1e18074804b 0x22c42b4037800a 0x227c01b80710083))) (q (q (w 0xb6c15b82671092 0x1af434b80250716 0x1bdc31e801d0dea 0x15bc38186b313fe) (w 0x14326886d07b2 0x3400880170006 0x21fc2828018802f 0x1bd435e86cd0946)) (q (w 0x262c38186b30ade 0x661ec886d000a 0x19bc5d1800f10f5 0x18f40068857060e) (w 0x128c31485050dee 0x27fc4c586f50d9a 0x1c0c001886d0d66 0x5c00c8025800a)))) (q (q (q (w 0x5e1ec80110006 0x3400cc03115bd 0x217a024c5f7000a 0x182402487a30042) (w 0x86002800d0c02 0x12638186b313fd 0x8400b828b10da 0x141ec80110006)) (q (w 0x4403488728023 0xf2010c857002f 0x15f439f80350072 0x5c01f802110e6) (w 0x10641de803e8043 0x40c5ff404f8022 0x19141a786310896 0x14635982370816))) (q (q (w 0x2a6c0288aa90ded 0x34002864d157a 0x2643cd40598d52 0x16e2be842900ba) (w 0x216400380131001 0x16c01d805f801a 0x144439857d009a 0x1aa40068001000a)) (q (w 0x44010804f00b2 0x66c02d88728043 0x1c08688008077 0x2122027c859102e) (w 0x1437e8051819e 0x164561884e80b3 0x21cc008841d03d2 0x2da42dc40598042))))) (q (q (q (q (w 0x193455e800d0d8e 0x2172011c023000a 0x8c030c84f07f2 0x8400880590047) (w 0x18e1de841880b3 0x215a032c39710ad 0x18c032406787f2 0x166010801100b2)) (q (w 0x2da4318840b10f5 0x1b1c00686a9117a 0x220a031c0050dfa 0x1a6006872d0b72) (w 0x1a431e893310fd 0x143268abd0d66 0x22f4318840a80d3 0x4c19b887f10b2))) (q (q (w 0x27c00286a9001a 0x1acc000800500d2 0x30f439b852a80d3 0x11444d780e50cf6) (w 0x1b7c11b864506a2 0x2162036c57d0d52 0x2b42027c04f07fe 0x1acc38280071142)) (q (w 0x13c31e8a0f10ae 0x1a4359800500da 0x514081800d0022 0x1a42be803b009a) (w 0x1aa400680210022 0x21b4439801700b2 0x18c40540218002 0x1437e81e90846)))) (q (q (q (w 0x21cc0e7887f10da 0x107420c83bb0766 0x8414580010022 0x21b4011803e8077) (w 0xf042b240598002 0x3410c80590afa 0x59c01a804280c7 0x15f40068039007a)) (q (w 0x21cc008805900c6 0xa2c01d800110da 0xfcc42b403d8042 0x84145803d0087) (w 0x1a4436403d8076 0xc4c2ca40598002 0x1b7414d86d880c7 0x23142d3805e80d3))) (q (q (w 0x10c369800510da 0x19ec35e8351046e 0x1642be806300d2 0xec010828b0022) (w 0xf4354800d0002 0x73c20e402190e6 0x4414384188077 0x10641de8021000a)) (q (w 0x7201ec0db0022 0x2a6c02486f70c7a 0x215a00ec0050e06 0x18400e40438216) (w 0x1cfc00ec0050086 0x544005802a80bf 0x1f2433e8b2280c3 0x2c2c32780ed009a)))))) (q (q (q (q (q (w 0x7442c86a50b12 0xdc31880490516 0x1bdc31e805f00c2 0x443680430e06) (w 0x8401e800d000a 0x10dc0eb8112806f 0x20dc18383cd060a 0x3402f8061006e)) (q (w 0xf443687030092 0xde00280210002 0xde01b803d00c9 0x12603080750fed) (w 0x17f437b863d10f5 0x34354800110da 0x220a026c0050e06 0x1d84400406389b2))) (q (q (w 0x18c0278007028a 0x10c42c83f30516 0x10e354800d000a 0x14a031c03d10ad) (w 0x18c1f989ed07fa 0x134021863d013a 0xdc1a286a90bfa 0x84381803d10da)) (q (w 0x44002800d0002 0xde0068adf0043 0x1ee42d2892b1029 0x9e2be802712de) (w 0x21fc560868900fd 0x342fb80050f72 0x9c009802c807b 0x212401b8873007a)))) (q (q (q (w 0x3401080050a66 0x440d48418804f 0xb401d8848805b 0x6a013c011004e) (w 0x21641fc89590e7e 0x1432688490052 0x9c00686010bee 0x30f42cd401b8042)) (q (w 0xb0c43f4027834e 0x239442b86891056 0x8b412c85ef127a 0x842fb80111282) (w 0x5c00d86a9001a 0x1401b863d0d62 0x215c00983368023 0xb600685330053))) (q (q (w 0x1c141ff84b30415 0x1ee442b881515ba 0x44016886d0b3a 0x21cc00b80370d62) (w 0x3401080050036 0xc02580368023 0x1401085f70022 0x13d426f89948023)) (q (w 0x11c20a883b0b7a 0x1c743b587a70f76 0x5e2be85b10ed2 0x29ec13a81eb0945) (w 0x21fc37e86410d46 0x144398ced0037 0x8620685d50d66 0xb8c16c82ed002d))))) (q (q (q (q (w 0x340108873002f 0x8600880050c9a 0x8e01f83d90045 0xac01c80350145) (w 0x1cfc009802b00ce 0x8c4398001001a 0x2b7c000886d0042 0xcc43d4013801a)) (q (w 0x21fa010c00d0d52 0x8600280210dfa 0x1435985d50036 0x4009886d081a) (w 0x1641ec8a8e8037 0x1400d886d0026 0x2a1200dc8730002 0xacc1d88045011e))) (q (q (w 0x17404c805b0f36 0x8e2be8aa50336 0x1dac27584e51329 0x2a941f281b90eda) (w 0xc64013402b8afa 0x152013c67b0d02 0xd440158a851512 0x2a9411b8733004e)) (q (w 0x2002013c6a90afa 0x9c42c8007130a 0x14326802300f2 0x6c439800d0022) (w 0x69c1a840078026 0x25400a801f13ee 0x1a009c86d0376 0x12003c00d15be)))) (q (q (q (w 0x5614f800700ae 0x212442b83f9119d 0x4400a8017000e 0x1e002864d001a) (w 0x1c01180170051 0x44002864d001a 0x643980150002 0xec4159808f1511)) (q (w 0x4a00dc6a91282 0x5c017801b005a 0x15f400386a9154a 0x1824002864d002a) (w 0x34008800104ba 0xf643b8400190e6 0x1c0c43f856f00a2 0x12003c0050002))) (q (q (w 0x1e42480070562 0x4e31e82d510fd 0x4001800710d9 0xc00e886c800f) (w 0x1a8a003c0070002 0x400280ab0042 0x4009887f000e 0x17dc00c4007800a)) (q (w 0x340008005000e 0x2740294007853e 0x4e14187030c7a 0x46200ac73f000d) (w 0x5e36987df0d56 0x5400b800b02fd 0xbb42068007000a 0x2e000800d0022)))))))) (q (q (q (q (q (w 0x1aac2a880090fd1 0x5600680050e06 0x103c22785871639 0x17f411c83d907b6) (w 0xb8c16c8801046e 0x1c0c0c486a90d66 0x2c00a8007000a 0x4008800d05da)) (q (w 0x200400787f8802f 0x5400b81890033 0x2c00882ed000e 0x1c6200ac00d0002) (w 0x11a425185050b12 0x1a544ab82c90bea 0x2745b480130dee 0x1c0c16b80150c7a))) (q (q (w 0x1acc0088007000a 0x2e00583450002 0x1d6c2b8861b12ed 0x21943558b65169e) (w 0x180430480310fd2 0x1c0c16b800b0bee 0xbb40038001000a 0x44f08011001a)) (q (w 0x17c26a80488017 0x4005800310da 0x20dc42b4015800a 0x1240388014802f) (w 0xc436800d00be 0x5600280010016 0x6e3f088370fbd 0x23141828077142d)))) (q (q (q (w 0x12403087031082 0x17c00a801b08e6 0x4001886d001a 0x17c00b80050016) (w 0x4005800310da 0x8440894015800a 0x2104421838f03ae 0x2c436800d0e06)) (q (w 0x1040008003000a 0x21b402f8061002a 0xc002864d0016 0xf6402140158002) (w 0x343818009036e 0xc002800b10da 0xf6401240178002 0x1c0c400801b8bfa))) (q (q (w 0x11cc00b85510d52 0x2c436800d002a 0x760008003000a 0x2c43687030035) (w 0x340008003000a 0x13c012401f8d52 0x7c3ad848502be 0x5c2a8801d00e2)) (q (w 0x21b400386d308e6 0x3400080030016 0x16ac42c4007802a 0x1c0c2a88009002e) (w 0x14005886d001a 0x2192004c0010006 0x2c43687030036 0x340008003000a))))) (q (q (w 0x5e00380150d52 0x75c108820900d5 0x3c1c7875b10b2 0x1c0048019002e) (w 0x21b40068703002a 0x400180050016 0xfe400988c4800f 0x215c381863d0dee)) (q (w 0x2c436801105ae 0x60008003000a 0x340008adf000d 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h28 h44 h50 h63 h64 h106 h111 h114 h124 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u17 := (R (R Z4001 u50 50) u114 114)
  have u81 := (R (R Z4002 u50 50) u114 114)
  have u33 := (R (R Z4087 u50 50) u114 114)
  have u97 := (R (R Z4088 u50 50) u114 114)
  have u42 := (R (R (R Z4116 u50 50) u106 106) u114 114)
  have u53 := (R (R Z4142 u50 50) u114 114)
  have u117 := (R (R Z4143 u50 50) u114 114)
  have u60 := (R (R (R Z4145 u50 50) u114 114) u124 124)
  have u127 := (R (R (R Z4147 u50 50) u63 63) u114 114)
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2076022 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3933,(R u1 Z3 1),(R u1 Z3 1)⟩,Z809,(R u127 Z1592 127),(R u60 Z2656 60)⟩,⟨⟨Z178,Z4150,Z178,Z178⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z1843 u44 44) u164 164),(R u57 Z2928 57)⟩,⟨(R (R Z510 u78 78) u106 106),Z1220,Z2049,(R u127 Z3294 127)⟩,⟨Z615,(R Z1442 u124 124),Z2343,Z3612⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4019,(R u1 Z45 1),(R u1 Z45 1)⟩,Z920,Z1634,(R (R Z2776 u50 50) u53 53)⟩,⟨(R Z324 u5 5),(R u85 Z1106 85),(R u101 Z1895 101),(R u121 Z2945 121)⟩,⟨Z531,(R u121 Z1268 121),(R u57 (R u42 Z2074 42) 57),Z3326⟩,⟨(R u14 Z684 14),(R u85 Z1487 85),Z2395,Z3668⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4050,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z962 u17 17),(R u42 Z1727 42),(R u127 Z2840 127)⟩,⟨Z402,(R u85 Z1156 85),Z1957,(R u57 Z3112 57)⟩,⟨Z554,Z1339,Z2198,Z3445⟩,⟨Z744,Z1518,Z2474,Z3820⟩⟩,⟨⟨⟨Z149,Z4105,Z149,Z149⟩,(R (R Z1010 u28 28) u148 148),Z1797,Z2897⟩,⟨(R u14 Z460 14),Z1191,Z2017,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1388,(R u37 Z2284 37),Z3517⟩,⟨Z782,Z1559,(R Z2618 u179 179),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3964,(R u65 Z19 65),(R u65 Z19 65)⟩,Z813,(R u127 Z1599 127),(R u60 Z2667 60)⟩,⟨Z182,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1865,(R u121 Z2932 121)⟩,⟨Z516,Z1225,Z2054,Z3304⟩,⟨(R u14 Z621 14),Z1447,(R u42 (R u14 Z2348 14) 42),Z3635⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4027,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z932 u81 81) u114 114),Z1641,Z2795⟩,⟨Z335,(R u85 Z1110 85),(R u37 Z1908 37),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z538,Z1288,(R u42 Z2135 42),Z3352⟩,⟨(R u14 Z690 14),(R u14 Z1503 14),Z2435,Z3752⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4057 u50 50) u114 114),(R u65 Z116 65),(R u65 Z116 65)⟩,Z970,(R (R (R Z1763 u97 97) u106 106) u114 114),(R u127 Z2852 127)⟩,⟨Z406,(R u85 Z1166 85),(R u37 Z1961 37),(R u121 Z3137 121)⟩,⟨Z558,Z1353,Z2220,Z3488⟩,⟨Z752,Z1530,(R Z2484 u111 111),Z3865⟩⟩,⟨⟨⟨Z156,Z4112,Z156,Z156⟩,(R (R Z1015 u28 28) u148 148),Z1808,Z2908⟩,⟨(R u14 Z470 14),Z1196,Z2025,Z3208⟩,⟨Z597,Z1392,(R u37 Z2296 37),Z3524⟩,⟨Z787,(R Z1575 u63 63),Z2632,Z3911⟩⟩⟩,⟨⟨⟨⟨Z35,Z3971,Z35,Z35⟩,Z823,Z1609,Z2692⟩,⟨Z187,(R u21 Z1079 21),Z1869,(R u121 Z2937 121)⟩,⟨Z520,Z1235,Z2058,(R Z3316 u124 124)⟩,⟨(R (R Z665 u69 69) u78 78),(R u21 Z1458 21),(R (R Z2378 u78 78) u106 106),Z3644⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4035,(R u65 Z71 65),(R u65 Z71 65)⟩,Z942,Z1653,Z2806⟩,⟨Z353,(R u21 Z1130 21),(R u37 Z1913 37),(R u127 (R u121 Z3036 121) 127)⟩,⟨Z543,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3384⟩,⟨Z724,(R u14 Z1510 14),Z2450,Z3765⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4067,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z983 u81 81),Z1773,(R (R Z2880 u64 64) u184 184)⟩,⟨(R u1 Z421 1),(R u85 Z1170 85),(R u101 Z1985 101),(R u121 Z3150 121)⟩,⟨Z565,(R (R Z1363 u28 28) u155 155),Z2256,Z3495⟩,⟨(R Z772 u111 111),Z1541,Z2488,Z3870⟩⟩,⟨⟨⟨Z161,Z4129,Z161,Z161⟩,Z1036,(R Z1817 u97 97),(R u57 Z2919 57)⟩,⟨(R u42 Z474 42),Z1201,Z2030,(R u127 (R Z3258 u111 111) 127)⟩,⟨Z601,Z1423,Z2329,Z3547⟩,⟨(R u14 Z791 14),Z1582,Z2644,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3977,(R u1 Z39 1),(R u1 Z39 1)⟩,Z894,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2699 u114 114) u124 124)⟩,⟨(R Z270 u5 5),(R u21 Z1083 21),(R u37 Z1879 37),(R u121 Z2941 121)⟩,⟨Z525,(R u57 Z1248 57),Z2063,Z3321⟩,⟨(R u14 Z677 14),(R u21 Z1467 21),Z2386,Z3661⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4042 u50 50) u114 114),(R u1 Z91 1),(R u1 Z91 1)⟩,Z946,Z1657,(R (R Z2830 u53 53) u63 63)⟩,⟨(R Z375 u136 136),(R u21 Z1141 21),(R u101 Z1935 101),(R u121 Z3040 121)⟩,⟨Z547,Z1335,(R (R Z2192 u44 44) u171 171),Z3425⟩,⟨Z734,(R u14 Z1514 14),(R (R Z2459 u64 64) u176 176),Z3774⟩⟩,⟨⟨⟨Z139,Z4072,Z139,Z139⟩,Z993,Z1784,(R (R Z2885 u64 64) u184 184)⟩,⟨(R u65 Z441 65),Z1187,(R u101 Z1997 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z576,Z1373,(R (R Z2273 u106 106) u124 124),Z3501⟩,⟨(R u14 Z778 14),Z1553,Z2610,Z3897⟩⟩,⟨⟨⟨Z172,Z4139,Z172,Z172⟩,Z1041,Z1825,(R u57 Z2924 57)⟩,⟨(R u42 Z479 42),Z1215,Z2043,(R u127 (R Z3262 u111 111) 127)⟩,⟨Z609,Z1431,(R u42 (R u14 Z2336 14) 42),Z3606⟩,⟨Z796,(R u127 Z1586 127),(R u60 Z2652 60),Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3936,(R u1 Z5 1),(R u1 Z5 1)⟩,Z810,(R u127 Z1595 127),(R u60 Z2664 60)⟩,⟨⟨Z179,Z4152,Z179,Z179⟩,(R u85 Z1060 85),(R (R Z1844 u44 44) u164 164),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z512,Z1221,Z2050,(R u127 Z3298 127)⟩,⟨Z616,(R Z1444 u124 124),(R u14 Z2345 14),Z3613⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4022,(R u65 Z62 65),(R u65 Z62 65)⟩,Z921,Z1635,(R (R Z2778 u50 50) u53 53)⟩,⟨(R Z326 u5 5),(R u85 Z1107 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2979 121)⟩,⟨Z532,(R u121 Z1271 121),(R u57 Z2080 57),Z3327⟩,⟨(R u14 Z687 14),Z1496,Z2400,Z3670⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4053,(R u1 Z104 1),(R u1 Z104 1)⟩,Z967,(R (R Z1735 u33 33) u50 50),(R u127 Z2841 127)⟩,⟨Z403,(R u85 Z1157 85),Z1958,(R u57 Z3124 57)⟩,⟨Z555,Z1340,(R Z2217 u111 111),Z3446⟩,⟨(R Z745 u143 143),(R u14 Z1519 14),Z2480,Z3823⟩⟩,⟨⟨⟨Z150,(R (R Z4106 u50 50) u114 114),Z150,Z150⟩,(R (R Z1011 u28 28) u148 148),Z1799,Z2901⟩,⟨(R u42 Z463 42),Z1193,Z2019,Z3205⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1389,(R u37 Z2287 37),Z3519⟩,⟨Z783,Z1561,(R Z2619 u179 179),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3965,(R u65 Z21 65),(R u65 Z21 65)⟩,Z820,Z1600,Z2679⟩,⟨Z183,Z1076,Z1866,(R u121 Z2933 121)⟩,⟨Z517,Z1226,Z2055,Z3305⟩,⟨(R u14 Z622 14),(R u21 Z1449 21),Z2358,Z3639⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4030,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z934 u81 81) u114 114),Z1646,(R (R Z2801 u114 114) u117 117)⟩,⟨Z344,(R u85 Z1111 85),(R u37 Z1910 37),(R u57 Z3013 57)⟩,⟨Z539,Z1293,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3357⟩,⟨(R (R u14 Z692 14) u142 142),Z1504,Z2437,Z3754⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4058,(R u65 Z117 65),(R u65 Z117 65)⟩,Z971,Z1765,(R Z2855 u117 117)⟩,⟨(R u1 Z408 1),(R u85 Z1167 85),(R u37 Z1969 37),(R u121 Z3138 121)⟩,⟨Z559,Z1355,(R Z2221 u111 111),Z3489⟩,⟨Z753,Z1533,(R Z2485 u111 111),Z3866⟩⟩,⟨⟨⟨Z158,Z4124,Z158,Z158⟩,Z1016,Z1809,Z2909⟩,⟨(R u14 Z471 14),Z1197,Z2026,Z3209⟩,⟨Z598,Z1393,(R Z2299 u173 173),Z3525⟩,⟨(R u14 Z788 14),(R Z1577 u63 63),Z2639,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3972,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z824 u78 78),Z1614,(R (R Z2694 u114 114) u124 124)⟩,⟨Z189,(R u21 Z1080 21),Z1870,(R u121 Z2938 121)⟩,⟨Z521,(R u57 Z1239 57),Z2059,Z3317⟩,⟨(R (R Z666 u69 69) u78 78),(R u21 Z1461 21),(R (R Z2380 u78 78) u106 106),Z3645⟩⟩,⟨⟨⟨Z87,Z4038,Z87,Z87⟩,Z943,Z1654,Z2812⟩,⟨Z359,(R u21 Z1131 21),(R u101 Z1932 101),(R u127 (R u121 Z3037 121) 127)⟩,⟨Z544,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2170,Z3385⟩,⟨Z728,Z1511,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3767⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4069,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z985 u81 81),Z1774,(R (R Z2881 u64 64) u184 184)⟩,⟨(R Z429 u137 137),(R u85 Z1171 85),(R u101 Z1987 101),Z3158⟩,⟨Z566,(R (R Z1364 u28 28) u155 155),Z2258,Z3496⟩,⟨(R Z773 u111 111),Z1544,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3871⟩⟩,⟨⟨⟨Z162,(R (R Z4133 u50 50) u114 114),Z162,Z162⟩,Z1037,Z1818,(R u57 Z2921 57)⟩,⟨(R u42 Z475 42),Z1202,Z2031,(R u127 Z3259 127)⟩,⟨Z602,Z1425,(R u42 Z2330 42),Z3550⟩,⟨(R u14 Z792 14),(R u127 Z1583 127),Z2645,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3979,(R u1 Z42 1),(R u1 Z42 1)⟩,Z897,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2753⟩,⟨(R (R Z294 u69 69) u78 78),(R u21 Z1085 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2942 121)⟩,⟨Z528,(R u57 Z1251 57),Z2064,Z3322⟩,⟨(R u14 Z678 14),(R Z1470 u157 157),Z2387,Z3663⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4043,(R u1 Z92 1),(R u1 Z92 1)⟩,Z954,Z1658,(R (R Z2832 u53 53) u63 63)⟩,⟨(R Z376 u136 136),(R u21 Z1142 21),(R u101 Z1936 101),(R u121 Z3041 121)⟩,⟨Z548,Z1336,(R (R Z2193 u44 44) u171 171),Z3427⟩,⟨Z735,Z1515,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3810⟩⟩,⟨⟨⟨Z141,Z4075,Z141,Z141⟩,Z995,Z1785,Z2886⟩,⟨(R u65 Z443 65),Z1188,(R u101 Z2000 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R Z587 u44 44) u140 140),Z1375,(R (R Z2275 u106 106) u124 124),Z3503⟩,⟨(R u14 Z779 14),Z1554,Z2613,Z3900⟩⟩,⟨⟨⟨Z175,(R (R Z4141 u50 50) u114 114),Z175,Z175⟩,(R u21 Z1044 21),Z1831,(R u57 Z2925 57)⟩,⟨Z488,Z1216,Z2045,(R u127 (R Z3263 u111 111) 127)⟩,⟨Z612,Z1432,(R u42 Z2340 42),Z3608⟩,⟨Z797,Z1587,Z2653,Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3938,(R u1 Z9 1),(R u1 Z9 1)⟩,Z811,(R u127 Z1597 127),(R u60 Z2665 60)⟩,⟨⟨Z180,Z4163,Z180,Z180⟩,(R u85 Z1062 85),Z1845,(R u121 Z2930 121)⟩,⟨Z513,Z1222,Z2051,(R u127 Z3299 127)⟩,⟨Z617,(R Z1445 u124 124),(R u42 Z2346 42),Z3632⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4025,(R u65 Z63 65),(R u65 Z63 65)⟩,Z923,Z1636,Z2793⟩,⟨Z331,(R u85 Z1108 85),(R u37 Z1906 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z533,(R u121 Z1274 121),(R u121 Z2102 121),Z3328⟩,⟨(R u14 Z688 14),Z1500,(R Z2406 u63 63),Z3689⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4055,(R Z113 u131 131),(R Z113 u131 131)⟩,Z968,Z1751,(R u127 Z2849 127)⟩,⟨Z404,(R u85 Z1158 85),(R u37 Z1959 37),(R (R Z3129 u53 53) u63 63)⟩,⟨Z556,Z1341,(R Z2218 u111 111),Z3470⟩,⟨(R Z748 u143 143),(R u14 Z1520 14),(R Z2482 u111 111),Z3824⟩⟩,⟨⟨⟨Z151,Z4107,Z151,Z151⟩,(R (R Z1013 u28 28) u148 148),Z1800,Z2906⟩,⟨(R u42 (R u14 Z466 14) 42),Z1194,Z2020,Z3206⟩,⟨Z592,Z1390,(R u37 Z2290 37),Z3521⟩,⟨Z784,Z1565,Z2626,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3966,(R u65 Z25 65),(R u65 Z25 65)⟩,Z821,Z1606,Z2680⟩,⟨Z184,(R u21 Z1077 21),Z1867,(R u121 Z2934 121)⟩,⟨Z518,Z1227,Z2056,Z3306⟩,⟨(R Z644 u5 5),(R u21 Z1452 21),Z2369,Z3641⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4032,(R u65 Z69 65),(R u65 Z69 65)⟩,Z936,Z1647,(R (R Z2802 u114 114) u117 117)⟩,⟨(R Z349 u69 69),(R u85 Z1112 85),(R u37 Z1911 37),(R u57 Z3014 57)⟩,⟨Z541,Z1305,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3359⟩,⟨(R (R u14 Z695 14) u142 142),(R u14 Z1506 14),Z2439,Z3756⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4061,(R u65 Z118 65),(R u65 Z118 65)⟩,Z972,Z1770,Z2859⟩,⟨(R u1 Z414 1),(R u85 Z1168 85),(R u37 Z1971 37),(R u127 (R u121 Z3143 121) 127)⟩,⟨Z560,Z1358,(R Z2222 u111 111),Z3491⟩,⟨Z756,Z1537,(R Z2486 u111 111),Z3867⟩⟩,⟨⟨⟨Z159,(R (R Z4125 u50 50) u114 114),Z159,Z159⟩,Z1027,Z1811,Z2910⟩,⟨(R u42 (R u14 Z472 14) 42),Z1199,Z2028,Z3210⟩,⟨Z599,Z1421,(R u101 Z2322 101),Z3545⟩,⟨(R u14 Z789 14),(R Z1579 u63 63),Z2641,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z3973 u50 50) u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z827 u78 78),Z1620,(R (R Z2695 u114 114) u124 124)⟩,⟨Z190,(R u21 Z1081 21),(R u37 Z1873 37),(R u121 Z2939 121)⟩,⟨Z522,(R u57 Z1242 57),Z2060,Z3318⟩,⟨(R (R Z668 u69 69) u78 78),(R u21 Z1462 21),(R (R Z2381 u78 78) u106 106),Z3647⟩⟩,⟨⟨⟨Z88,Z4040,Z88,Z88⟩,Z944,Z1655,Z2813⟩,⟨Z370,(R u21 Z1133 21),(R u101 Z1933 101),(R u127 (R u121 Z3038 121) 127)⟩,⟨Z545,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2188,Z3388⟩,⟨Z730,(R u14 Z1512 14),(R (R Z2457 u44 44) u176 176),Z3769⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4070,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z988 u81 81),Z1775,(R Z2882 u184 184)⟩,⟨(R u65 Z434 65),Z1180,(R u101 Z1988 101),Z3168⟩,⟨Z567,(R (R Z1365 u28 28) u155 155),Z2267,Z3498⟩,⟨(R Z775 u111 111),(R Z1550 u78 78),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3872⟩⟩,⟨⟨⟨Z163,Z4134,Z163,Z163⟩,Z1039,Z1819,(R u57 Z2922 57)⟩,⟨(R u42 (R u14 Z477 14) 42),Z1206,Z2034,(R u127 (R Z3260 u111 111) 127)⟩,⟨Z604,Z1426,Z2332,Z3559⟩,⟨(R u14 Z793 14),Z1584,Z2646,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4017,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z906 u17 17) u50 50),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2767⟩,⟨Z308,(R u85 Z1103 85),(R u101 Z1889 101),(R u121 Z2943 121)⟩,⟨Z529,(R Z1256 u17 17),(R u57 (R u42 Z2067 42) 57),Z3323⟩,⟨(R u14 Z681 14),(R u85 Z1475 85),Z2389,Z3665⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4046,(R u1 Z101 1),(R u1 Z101 1)⟩,Z956,Z1712,(R u127 Z2837 127)⟩,⟨(R Z377 u136 136),(R u21 Z1143 21),(R u101 Z1938 101),Z3105⟩,⟨Z550,Z1337,(R (R Z2194 u44 44) u171 171),Z3428⟩,⟨Z742,(R u14 Z1516 14),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3816⟩⟩,⟨⟨⟨Z146,Z4077,Z146,Z146⟩,Z996,(R Z1788 u33 33),Z2888⟩,⟨Z455,Z1189,Z2011,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1381,Z2276,Z3505⟩,⟨(R u14 Z780 14),Z1556,(R Z2615 u179 179),Z3901⟩⟩,⟨⟨⟨Z176,(R (R Z4144 u50 50) u114 114),Z176,Z176⟩,(R u21 Z1046 21),(R (R Z1839 u44 44) u164 164),(R u57 Z2926 57)⟩,⟨Z499,Z1217,Z2046,(R u127 Z3292 127)⟩,⟨Z613,Z1434,(R u42 Z2341 42),Z3609⟩,⟨Z802,(R u127 Z1588 127),Z2654,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3963,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z812,(R u127 Z1598 127),Z2666⟩,⟨Z181,(R u85 Z1066 85),Z1851,(R u121 Z2931 121)⟩,⟨Z515,Z1223,Z2052,(R u127 Z3300 127)⟩,⟨(R u14 Z619 14),(R Z1446 u124 124),(R u42 (R u14 Z2347 14) 42),Z3633⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4026 u50 50) u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,Z926,Z1638,Z2794⟩,⟨Z334,(R u85 Z1109 85),(R u37 Z1907 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z534,(R u121 Z1277 121),(R u121 Z2106 121),Z3351⟩,⟨(R u14 Z689 14),Z1501,(R Z2408 u63 63),Z3694⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4056,(R u65 Z115 65),(R u65 Z115 65)⟩,Z969,(R (R (R Z1762 u97 97) u106 106) u114 114),(R u127 Z2850 127)⟩,⟨Z405,(R u85 Z1159 85),(R u37 Z1960 37),(R u127 (R u121 Z3132 121) 127)⟩,⟨Z557,Z1352,(R Z2219 u111 111),Z3471⟩,⟨Z751,Z1527,(R Z2483 u111 111),Z3854⟩⟩,⟨⟨⟨Z155,Z4110,Z155,Z155⟩,(R (R Z1014 u28 28) u148 148),Z1801,Z2907⟩,⟨(R u42 Z469 42),Z1195,Z2022,Z3207⟩,⟨Z596,Z1391,(R u37 Z2291 37),Z3522⟩,⟨Z785,Z1570,Z2627,(R (R Z3910 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3969,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z822,Z1608,Z2683⟩,⟨Z186,(R u21 Z1078 21),Z1868,(R u121 Z2935 121)⟩,⟨Z519,Z1228,Z2057,Z3310⟩,⟨Z660,(R u21 Z1456 21),(R (R Z2377 u78 78) u106 106),Z3642⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4034,(R u65 Z70 65),(R u65 Z70 65)⟩,Z941,Z1648,(R (R Z2804 u114 114) u117 117)⟩,⟨(R Z352 u69 69),Z1129,(R u37 Z1912 37),(R u57 Z3015 57)⟩,⟨Z542,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3375⟩,⟨(R (R u14 Z697 14) u142 142),Z1507,Z2444,Z3757⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4063,(R u65 Z126 65),(R u65 Z126 65)⟩,Z980,Z1771,Z2875⟩,⟨(R u1 Z420 1),(R u85 Z1169 85),(R u37 Z1972 37),(R u127 (R u121 Z3144 121) 127)⟩,⟨Z564,(R (R Z1362 u28 28) u155 155),Z2254,Z3493⟩,⟨Z767,Z1539,Z2487,Z3868⟩⟩,⟨⟨⟨Z160,Z4126,Z160,Z160⟩,Z1028,(R Z1814 u97 97),Z2911⟩,⟨Z473,Z1200,Z2029,(R u127 Z3246 127)⟩,⟨Z600,Z1422,(R Z2325 u111 111),Z3546⟩,⟨(R u14 Z790 14),Z1580,Z2642,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3974,(R u1 Z38 1),(R u1 Z38 1)⟩,Z883,(R (R Z1627 u28 28) u160 160),(R (R Z2697 u114 114) u124 124)⟩,⟨Z191,(R u21 Z1082 21),(R u37 Z1875 37),(R u121 Z2940 121)⟩,⟨Z524,(R u57 Z1245 57),Z2062,Z3319⟩,⟨(R (R Z669 u69 69) u78 78),(R u21 Z1464 21),Z2383,Z3651⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4041,(R u1 Z90 1),(R u1 Z90 1)⟩,Z945,Z1656,Z2816⟩,⟨(R Z374 u136 136),(R u21 Z1140 21),(R u101 Z1934 101),(R u121 Z3039 121)⟩,⟨Z546,Z1331,(R (R Z2191 u44 44) u171 171),Z3390⟩,⟨Z731,Z1513,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3773⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4071 u50 50) u114 114),(R u65 Z130 65),(R u65 Z130 65)⟩,Z989,Z1782,(R (R Z2884 u64 64) u184 184)⟩,⟨(R u65 Z437 65),Z1182,(R u101 Z1996 101),Z3178⟩,⟨Z570,(R (R Z1366 u28 28) u155 155),(R (R Z2270 u106 106) u124 124),Z3500⟩,⟨Z777,(R Z1551 u78 78),Z2594,Z3895⟩⟩,⟨⟨⟨Z167,Z4137,Z167,Z167⟩,Z1040,Z1822,(R u57 Z2923 57)⟩,⟨(R u42 (R u14 Z478 14) 42),Z1213,Z2042,(R u127 (R Z3261 u111 111) 127)⟩,⟨Z606,Z1428,(R u42 Z2335 42),Z3560⟩,⟨Z794,Z1585,Z2647,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4018,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z908 u17 17) u50 50),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2768⟩,⟨(R Z323 u5 5),(R u85 Z1104 85),(R u101 Z1891 101),(R u121 Z2944 121)⟩,⟨Z530,(R u121 Z1265 121),(R u57 (R u42 Z2070 42) 57),Z3325⟩,⟨(R u14 Z683 14),(R u85 Z1481 85),Z2391,Z3666⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4048,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z959 u17 17),(R u42 Z1723 42),Z2839⟩,⟨Z400,(R u21 Z1144 21),(R u101 Z1939 101),(R u57 Z3111 57)⟩,⟨Z551,Z1338,(R (R Z2195 u44 44) u171 171),Z3430⟩,⟨Z743,(R u14 Z1517 14),Z2472,Z3817⟩⟩,⟨⟨⟨Z147,Z4104,Z147,Z147⟩,Z1005,Z1796,Z2889⟩,⟨Z459,Z1190,Z2016,(R (R Z3183 u58 58) u190 190)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1384,(R u37 Z2278 37),Z3506⟩,⟨(R u14 Z781 14),Z1558,(R Z2616 u179 179),Z3902⟩⟩,⟨⟨⟨Z177,(R (R Z4146 u50 50) u114 114),Z177,Z177⟩,(R u21 Z1050 21),(R (R Z1842 u44 44) u164 164),(R u57 Z2927 57)⟩,⟨(R (R Z507 u78 78) u106 106),Z1219,Z2048,(R u127 Z3293 127)⟩,⟨Z614,Z1437,(R u42 (R u14 Z2342 14) 42),Z3610⟩,⟨Z808,(R u127 Z1589 127),(R u60 Z2655 60),(R (R Z3932 u50 50) u114 114)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
