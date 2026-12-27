import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s800403 : Store4 := (node (node (node (node (node (lf 57349) (lf 12550840499) (lf 999920078052524192) (lf 3359055)) (node (lf 3556941843) (lf 11658630518499585654812) (lf 1639371844329504812) (lf 3309947)) (node (lf 1297071879269613584) (lf 869299194036617376) (lf 8523833435) (lf 1297071879269613584)) (node (lf 3020201997) (lf 16040845519) (lf 3277083) (lf 3020201997))) (node (node (lf 10000375941) (lf 846776247694688404) (lf 13134568226422339960868) (lf 3391835)) (node (lf 50029859676187) (lf 35738356244511) (lf 13503584177088541343790) (lf 1490998)) (node (lf 10773132750418941878276) (lf 647239) (lf 70927023824991) (lf 10773132750418941878276)) (node (lf 3288719375) (lf 16174948557) (lf 3522857) (lf 3288719375))) (node (node (lf 110512261111943) (lf 106115288719529) (lf 1908841) (lf 3359079)) (node (lf 33537050976269) (lf 106115691405471) (lf 111225898279995991730552880) (lf 105563719991326)) (node (lf 2751782919) (lf 745551) (lf 70927023808625) (lf 2751782919)) (node (lf 1450033) (lf 6241869851) (lf 3522871) (lf 1450033))) (node (node (lf 26940249612297) (lf 8254906427) (lf 136905372803301) (lf 3482023)) (node (lf 4228112411) (lf 9371810785588751548590) (lf 1859763) (lf 105565330604086)) (node (lf 101716705222793) (lf 15906513101) (lf 3547567) (lf 101716705222793)) (node (lf 106114751783081) (lf 8523604059) (lf 3178821) (lf 106114751783081)))) (node (node (node (lf 1204357) (lf 33538661834789) (lf 120960776274080) (lf 3375445)) (node (lf 10182836931262867980292) (lf 12685107381) (lf 16175177901) (lf 3383707)) (node (lf 12953329823) (lf 6778593349) (lf 2089211) (lf 12953329823)) (node (lf 90673421238059478307602444) (lf 62127843418185) (lf 3211553) (lf 90673421238059478307602444))) (node (node (lf 13221666949) (lf 3691405351) (lf 1044961022799544484) (lf 3293533)) (node (lf 87421711769747) (lf 69823350956087) (lf 140203773255855) (lf 1966192)) (node (lf 125905692598437) (lf 44535120453701) (lf 14093889002893577404510) (lf 125905692598437)) (node (lf 7449468967) (lf 6241689621) (lf 3391789) (lf 7449468967))) (node (node (lf 9887797121271134789636) (lf 136902151184565) (lf 7047258153) (lf 3539303)) (node (lf 85837127663781805736280076) (lf 140200686117047) (lf 1085498367919390896) (lf 109962437656616)) (node (lf 96218610196615) (lf 14631420108) (lf 1729453183866896448) (lf 96218610196615)) (node (lf 35737416622097) (lf 12765696389844770185242) (lf 3178813) (lf 35737416622097))) (node (node (lf 82209907429028706310520840) (lf 12685107379) (lf 136904835899561) (lf 3424627)) (node (lf 122606352326811) (lf 35738221944865) (lf 17114783927) (lf 139650191573046)) (node (lf 483373) (lf 15906480269) (lf 3326217) (lf 483373)) (node (lf 106114751766697) (lf 8523603999) (lf 3375433) (lf 106114751766697)))) (node (node (node (lf 2483101701) (lf 1387141674136125476) (lf 1876069) (lf 3539285)) (node (lf 98966516703364) (lf 12953559213) (lf 1080994217999302828) (lf 3506559)) (node (lf 1351717) (lf 11953940561512800755716) (lf 16846135485) (lf 1351717)) (node (lf 12684992677) (lf 12396576851988690042896) (lf 3309861) (lf 12684992677))) (node (node (lf 581639) (lf 9076653869361651925158) (lf 7449894983) (lf 3318163)) (node (lf 981886983952621714) (lf 69823216705591) (lf 70926084202605) (lf 100066027552796)) (node (lf 125906229502117) (lf 12101532526851584983048) (lf 14093884496544365527102) (lf 125906229502117)) (node (lf 11879702695) (lf 22817570836) (lf 3375413) (lf 11879702695))) (node (node (lf 9961593105864873598982) (lf 1116994424628740264) (lf 8121032777) (lf 3342701)) (node (lf 8117414155484147122316) (lf 105015911309471) (lf 1007667) (lf 139649252048936)) (node (lf 22542605918217) (lf 7315529805) (lf 3227907) (lf 22542605918217)) (node (lf 62125695672361) (lf 6241755165) (lf 3309887) (lf 62125695672361))) (node (node (lf 7674638256168252833928) (lf 1548349) (lf 132506789159081) (lf 3408249)) (node (lf 999903581619609742) (lf 11806492703664705601568) (lf 25233981561) (lf 139650862661696)) (node (lf 1532077) (lf 6375989319) (lf 3244303) (lf 1532077)) (node (lf 132504104607913) (lf 17114587343) (lf 3490121) (lf 132504104607913)))) (node (node (node (lf 4630683653) (lf 103916265447589) (lf 59930162274341) (lf 3473751)) (node (lf 450591) (lf 12684992669) (lf 69826572574799) (lf 1277980)) (node (lf 55528894308389) (lf 1630279) (lf 16779018428) (lf 55528894308389)) (node (lf 15906218125) (lf 16174948559) (lf 3375401) (lf 15906218125))) (node (node (lf 40134926016521) (lf 1107989974220161190) (lf 1612349146718289990) (lf 3391845)) (node (lf 51131384569883) (lf 96111964126363120197550110) (lf 70926084186161) (lf 131951865233436)) (node (lf 1368103) (lf 8560226109437932765320) (lf 1148555360443547838) (lf 1368103)) (node (lf 16040452263) (lf 16644776136) (lf 3522869) (lf 16040452263))) (node (node (lf 9346855575561) (lf 4094124083) (lf 62129454227497) (lf 3375473)) (node (lf 4228128799) (lf 140200551833775) (lf 2023651) (lf 125356405981236)) (node (lf 10920940888539839889416) (lf 7315628109) (lf 3318163) (lf 10920940888539839889416)) (node (lf 62126769446953) (lf 1810637) (lf 3440961) (lf 62126769446953))) (node (node (lf 417811) (lf 35738221977645) (lf 1941613) (lf 3506553)) (node (lf 35736342732817) (lf 106115557171361) (lf 136905708339384) (lf 139653278580836)) (node (lf 3288703013) (lf 100949364644900102929432590) (lf 3211543) (lf 3288703013)) (node (lf 3959857203) (lf 14967054497) (lf 3244363) (lf 3959857203))))) (node (node (node (node (lf 155653) (lf 12148170899) (lf 122060556402848) (lf 3211601)) (node (lf 1946329093) (lf 106115557187765) (lf 1639370194458083372) (lf 3342715)) (node (lf 106113677910173) (lf 869298094524989600) (lf 8523833403) (lf 106113677910173)) (node (lf 7315234853) (lf 16040714383) (lf 3522845) (lf 7315234853))) (node (node (lf 11074117765) (lf 846777897163456660) (lf 130307766132901) (lf 3178845)) (node (lf 50031738740763) (lf 69823350956091) (lf 140203907735759) (lf 1572928)) (node (lf 10773348923201055662084) (lf 581639) (lf 70927023824959) (lf 10773348923201055662084)) (node (lf 7449485359) (lf 16174948553) (lf 3162411) (lf 7449485359))) (node (node (lf 110512261177481) (lf 136902151184567) (lf 7584161893) (lf 3408231)) (node (lf 51129237020685) (lf 140200686117051) (lf 111225898279994892218925104) (lf 125354929586206)) (node (lf 3691372583) (lf 181425459019852) (lf 70927023808577) (lf 3691372583)) (node (lf 35737416622121) (lf 8255168603) (lf 3359035) (lf 35737416622121))) (node (node (lf 44532435656713) (lf 8254873627) (lf 132506789388489) (lf 3506545)) (node (lf 4228112399) (lf 9371810785588751483038) (lf 1126035161941164210) (lf 109963377180726)) (node (lf 8560118009301034123428) (lf 14832738501) (lf 3383707) (lf 8560118009301034123428)) (node (lf 132503030849705) (lf 6376087583) (lf 3227973) (lf 132503030849705)))) (node (node (node (lf 9798992004) (lf 33538661834773) (lf 1859683) (lf 3391829)) (node (lf 85771907383428) (lf 12685107357) (lf 15906676941) (lf 3408255)) (node (lf 10805813393) (lf 4899512325) (lf 2056411) (lf 10805813393)) (node (lf 11879686309) (lf 44535388905489) (lf 3244321) (lf 11879686309))) (node (node (lf 13221798021) (lf 4228309031) (lf 1062975421309026468) (lf 3342685)) (node (lf 102815008792731) (lf 35738356146207) (lf 131957436039342) (lf 2031736)) (node (lf 99517145063557) (lf 40136939708425) (lf 14093889002893577404478) (lf 99517145063557)) (node (lf 4228243471) (lf 22817767492) (lf 3522861) (lf 4228243471))) (node (node (lf 918828891648401540) (lf 136901614280873) (lf 8121098345) (lf 3178861)) (node (lf 8117288054694580748428) (lf 106115691307167) (lf 1085498367650955440) (lf 125355600674856)) (node (lf 100616656707719) (lf 1679437) (lf 3162371) (lf 100616656707719)) (node (lf 62126769446959) (lf 14967087323) (lf 3244349) (lf 62126769446959))) (node (node (lf 82209907429036952849072140) (lf 12685107355) (lf 128108474212521) (lf 3539315)) (node (lf 999887088878043278) (lf 70922862567473) (lf 2039929) (lf 109964048269376)) (node (lf 483375) (lf 1695823) (lf 3178765) (lf 483375)) (node (lf 132503030833321) (lf 12913288357382577569822) (lf 3408201) (lf 132503030833321)))) (node (node (node (lf 4630585349) (lf 1387141674136125460) (lf 59930162520101) (lf 3359063)) (node (lf 253971) (lf 12953559197) (lf 1957999) (lf 3539327)) (node (lf 29140078370853) (lf 125907840344261) (lf 15906611389) (lf 29140078370853)) (node (lf 11611185293) (lf 12396716465226540220432) (lf 3326245) (lf 11611185293))) (node (node (lf 891803995215036551) (lf 1107989974287311026) (lf 7449894951) (lf 3342687)) (node (lf 1286173) (lf 69823216705567) (lf 62129856946257) (lf 105563585773596)) (node (lf 125906229436549) (lf 12101532530700077023240) (lf 140203773386943) (lf 125906229436549)) (node (lf 12819243183) (lf 778311) (lf 3391797) (lf 12819243183))) (node (node (lf 96217938911367) (lf 1116998273120780456) (lf 8121032745) (lf 3244399)) (node (lf 8117414157133615890572) (lf 140200551866551) (lf 811059) (lf 100067638165556)) (node (lf 26940786663433) (lf 6241755205) (lf 3252619) (lf 26940786663433)) (node (lf 35737416605713) (lf 1567303803656044572) (lf 3350935) (lf 35737416605713))) (node (node (lf 1204243) (lf 35738222026805) (lf 136904835670185) (lf 3424633)) (node (lf 1318945) (lf 11806492703664705503264) (lf 25233924200) (lf 125357748158536)) (node (lf 1532079) (lf 7449731143) (lf 3293455) (lf 1532079)) (node (lf 7084346957107568115856) (lf 14966972575) (lf 3539273) (lf 7084346957107568115856)))) (node (node (node (lf 4630814725) (lf 846777897163571364) (lf 13134568226422340206660) (lf 3490135)) (node (lf 450567) (lf 7084401006900703232156) (lf 69826572574767) (lf 1294366)) (node (lf 55528088969221) (lf 5302198343) (lf 137454792966332) (lf 55528088969221)) (node (lf 1433647) (lf 14027448465) (lf 3408169) (lf 1433647))) (node (node (lf 9740061023700435124228) (lf 106115288719541) (lf 1612349146718289958) (lf 3457381)) (node (lf 33537319477269) (lf 96114251527134608856891438) (lf 111225898279995991999184976) (lf 139648446742556)) (node (lf 30239724216359) (lf 8560262142083443769480) (lf 1148555359906676926) (lf 30239724216359)) (node (lf 12819226767) (lf 1794139) (lf 3359031) (lf 12819226767))) (node (node (lf 26939175854089) (lf 4094124059) (lf 66527500738601) (lf 3408241)) (node (lf 6375612447) (lf 140200551833759) (lf 2023603) (lf 131953475846196)) (node (lf 10920940892388331929608) (lf 6241755149) (lf 3326211) (lf 10920940892388331929608)) (node (lf 62125695639569) (lf 1810589) (lf 3473729) (lf 62125695639569))) (node (node (lf 14161191059) (lf 35738221977629) (lf 62129722662989) (lf 3539321)) (node (lf 1297054836638056464) (lf 869299194305118384) (lf 136905708208312) (lf 139654083887216)) (node (lf 4094042157) (lf 14966989007) (lf 3277079) (lf 4094042157)) (node (lf 3557187603) (lf 14832836817) (lf 3260747) (lf 3557187603))))) (node (node (node (node (lf 141838207991812) (lf 12550856883) (lf 122060556337312) (lf 3244369)) (node (lf 3557007381) (lf 106115557187741) (lf 16175177957) (lf 3416479)) (node (lf 10805829789) (lf 1613893) (lf 8255135803) (lf 10805829789)) (node (lf 4094009357) (lf 1712209) (lf 3522847) (lf 4094009357))) (node (node (lf 13221601413) (lf 1499191) (lf 1062977070778040516) (lf 3244381)) (node (lf 10404369013426366930962) (lf 35738356211759) (lf 140203907735727) (lf 1638472)) (node (lf 10773348927599370608644) (lf 113812943986823) (lf 69827243663455) (lf 10773348927599370608644)) (node (lf 4228243495) (lf 14027399313) (lf 3244331) (lf 4228243495))) (node (node (lf 24740957921293) (lf 136901614297257) (lf 8121032805) (lf 3424615)) (node (lf 51131384569877) (lf 106115691372719) (lf 132507192107241) (lf 131951999451166)) (node (lf 10846928735012546469894) (lf 1695949) (lf 70927023743041) (lf 10846928735012546469894)) (node (lf 26941189333009) (lf 6376087579) (lf 3391803) (lf 26941189333009))) (node (node (lf 82208726765350394861289480) (lf 94905178124558541550665754) (lf 132506789388457) (lf 3359091)) (node (lf 6375858207) (lf 1581121) (lf 17114800375) (lf 125356540198966)) (node (lf 8560081976655523119240) (lf 15906480325) (lf 3178761) (lf 8560081976655523119240)) (node (lf 106114751783057) (lf 8523604047) (lf 3293509) (lf 106114751783057)))) (node (node (node (lf 1089541) (lf 29140480991253) (lf 827491) (lf 3473749)) (node (lf 98966516703378) (lf 12953559221) (lf 15906676909) (lf 3441023)) (node (lf 12953329821) (lf 6778626117) (lf 2056379) (lf 12953329821)) (node (lf 12685025453) (lf 62127843385361) (lf 3326241) (lf 12685025453))) (node (node (lf 73735) (lf 1396149973036711974) (lf 1062977070777794724) (lf 3211615)) (node (lf 120407194837147) (lf 69823350956079) (lf 139654017433774) (lf 2080894)) (node (lf 125906229469349) (lf 44535120437257) (lf 14093889002893577273406) (lf 125906229469349)) (node (lf 7449600047) (lf 186923151294484) (lf 3522863) (lf 7449600047))) (node (node (lf 25840603766799) (lf 136902151184553) (lf 7584161865) (lf 3244397)) (node (lf 8117414157133615939732) (lf 140200686117039) (lf 1085497268139327664) (lf 131952670539816)) (node (lf 1384489) (lf 5436448837) (lf 3187075) (lf 1384489)) (node (lf 35737416605737) (lf 1810525) (lf 3244351) (lf 35737416605737))) (node (node (lf 82209907429036952849055752) (lf 12819325083) (lf 136905372803273) (lf 3252619)) (node (lf 999903581619609754) (lf 11806208975238779502624) (lf 206716776947816) (lf 125357211287616)) (node (lf 163831125229612) (lf 5436465223) (lf 3244301) (lf 163831125229612)) (node (lf 106114751766673) (lf 17114587355) (lf 3424585) (lf 106114751766673)))) (node (node (node (lf 4630618117) (lf 1387137825643986964) (lf 55531981545509) (lf 3408215)) (node (lf 450579) (lf 12685058221) (lf 8523751535) (lf 3342721)) (node (lf 55528357437477) (lf 112163609419908) (lf 16779149532) (lf 55528357437477)) (node (lf 15906218149) (lf 14027448521) (lf 3227943) (lf 15906218149))) (node (node (lf 1122313) (lf 1107986675685277862) (lf 6644359207) (lf 3514795)) (node (lf 33537051025429) (lf 69823216672815) (lf 62129856946225) (lf 109961632350236)) (node (lf 810742502202318980) (lf 8560262142083443769540) (lf 1148555360443678942) (lf 810742502202318980)) (node (lf 16040468655) (lf 22952001606) (lf 3473717) (lf 16040468655))) (node (node (lf 113810124955783) (lf 1116998273120764072) (lf 7047028777) (lf 3285391)) (node (lf 2214846491) (lf 140200551866527) (lf 203417839222834) (lf 105565196386356)) (node (lf 26940786647049) (lf 7315497029) (lf 3260675) (lf 26940786647049)) (node (lf 62126769446957) (lf 1810651) (lf 3375425) (lf 62126769446957))) (node (node (lf 172051) (lf 35738222026781) (lf 1080992018976014504) (lf 3449251)) (node (lf 35736342749213) (lf 11806492703664571285536) (lf 136904835801273) (lf 139651399532616)) (node (lf 12483674284) (lf 5302181903) (lf 3522833) (lf 12483674284)) (node (lf 1466419) (lf 17114587295) (lf 3162443) (lf 1466419)))) (node (node (node (lf 10000343173) (lf 846777897163571348) (lf 13134568226422340206628) (lf 3539287)) (node (lf 1252030385236361222) (lf 1564735) (lf 8523735119) (lf 1376296)) (node (lf 55528894341157) (lf 598087) (lf 15839494332) (lf 55528894341157)) (node (lf 3288719399) (lf 14027432137) (lf 3424553) (lf 3288719399))) (node (node (lf 9740205138888510980100) (lf 101717107974313) (lf 1612345847780524070) (lf 3506533)) (node (lf 51129505521685) (lf 96114251527134608856825886) (lf 111225898279995991999184944) (lf 98966650126366)) (node (lf 3154452519) (lf 647245) (lf 1148553160883421374) (lf 3154452519)) (node (lf 16040583343) (lf 6376104027) (lf 3408183) (lf 16040583343))) (node (node (lf 44531361898505) (lf 8254890043) (lf 57731139051561) (lf 3441009)) (node (lf 52231030448159) (lf 140200551768223) (lf 2056419) (lf 136351522422836)) (node (lf 10920940892388331913224) (lf 14027432133) (lf 3350935) (lf 10920940892388331913224)) (node (lf 62126769446929) (lf 14832738461) (lf 3522881) (lf 62126769446929))) (node (node (lf 1220629) (lf 35738221912093) (lf 62129722662957) (lf 3187075)) (node (lf 1297071879269629980) (lf 869299194305118368) (lf 136904768684216) (lf 1297071879269629980)) (node (lf 7315267629) (lf 16040730831) (lf 3293463) (lf 7315267629)) (node (lf 3959873587) (lf 14832836769) (lf 3293515) (lf 3959873587))))) (node (node (node (node (lf 1106053) (lf 1482805) (lf 122060287901856) (lf 3342673)) (node (lf 3556941829) (lf 12953559227) (lf 16175177933) (lf 3359103)) (node (lf 10805829777) (lf 5167980613) (lf 1702429936633724986) (lf 10805829777)) (node (lf 7315365933) (lf 62127843434569) (lf 3178785) (lf 7315365933))) (node (node (lf 11074183301) (lf 4228309043) (lf 1062977070778040484) (lf 3277149)) (node (lf 10404369013426501148690) (lf 35738356211743) (lf 132507191861423) (lf 1867876)) (node (lf 99517413531813) (lf 1646665) (lf 69826438225983) (lf 99517413531813)) (node (lf 3154436111) (lf 16174948497) (lf 3309867) (lf 3154436111))) (node (node (lf 9887797121270329483268) (lf 106115288703145) (lf 7047258185) (lf 3457383)) (node (lf 85835946946058649289785356) (lf 106115691372703) (lf 1085498367919587536) (lf 139648580960286)) (node (lf 100617059377319) (lf 1794255) (lf 70926621089857) (lf 100617059377319)) (node (lf 62125695688745) (lf 8255135771) (lf 3440955) (lf 62125695688745))) (node (node (lf 82209907356971112272592904) (lf 12819341499) (lf 136904835899593) (lf 3391859)) (node (lf 86441664369572614550798350) (lf 35738356260913) (lf 16712130743) (lf 131953610063926)) (node (lf 385069) (lf 15906611405) (lf 3211529) (lf 385069)) (node (lf 132504104607919) (lf 6375989279) (lf 3342661) (lf 132504104607919)))) (node (node (node (lf 1409359877) (lf 33538661720085) (lf 1868003) (lf 3490133)) (node (lf 98966046916740) (lf 106115557073053) (lf 15906480301) (lf 3473791)) (node (lf 12953329809) (lf 6778560517) (lf 17114816699) (lf 12953329809)) (node (lf 15906250925) (lf 12396716465226540220488) (lf 3178789) (lf 15906250925))) (node (node (lf 319495) (lf 855785096552530086) (lf 7047012391) (lf 3244383)) (node (lf 981886983818403986) (lf 69823350956063) (lf 1974385) (lf 86871887822876)) (node (lf 125905424130181) (lf 12101532530700077023300) (lf 14093889002892771967038) (lf 125905424130181)) (node (lf 91277957943850287122137102) (lf 22817767444) (lf 3244337) (lf 91277957943850287122137102))) (node (node (lf 9961593105863934074886) (lf 864792845495992488) (lf 7584161833) (lf 3309933)) (node (lf 8117414157133615939724) (lf 140200686117023) (lf 1007715) (lf 136350717116456)) (node (lf 26940786663461) (lf 6241787981) (lf 3195139) (lf 26940786663461)) (node (lf 26941055115281) (lf 6241869853) (lf 3277119) (lf 26941055115281))) (node (node (lf 7674566190327676371080) (lf 16845889723) (lf 136905372803241) (lf 3375481)) (node (lf 8191210140627843104910) (lf 11806492703664705601584) (lf 206716776947816) (lf 131954281152576)) (node (lf 1433773) (lf 6376005711) (lf 3211535) (lf 1433773)) (node (lf 132504104607917) (lf 14967070879) (lf 3457353) (lf 132504104607917)))) (node (node (node (lf 2483200005) (lf 1387141674136010772) (lf 57731139018789) (lf 3424599)) (node (lf 253959) (lf 12685058205) (lf 7584210991) (lf 1179664)) (node (lf 29139809902597) (lf 125358017388676) (lf 16779149500) (lf 29139809902597)) (node (lf 15906349229) (lf 132505178595529) (lf 3309863) (lf 15906349229))) (node (node (lf 40134925950983) (lf 1107989974287311014) (lf 7449665575) (lf 3375461)) (node (lf 51129237069845) (lf 69823216607263) (lf 70926084202545) (lf 125354795368476)) (node (lf 1026915284316102788) (lf 7969930299079227113608) (lf 1148555360443678910) (lf 1026915284316102788)) (node (lf 12819226791) (lf 16711885001) (lf 3506485) (lf 12819226791))) (node (node (lf 927837190414786694) (lf 4228358203) (lf 62129454227529) (lf 3342703)) (node (lf 2214846479) (lf 105015642808479) (lf 2056439) (lf 109963242962996)) (node (lf 10920940892388331929636) (lf 5167947789) (lf 3293443) (lf 10920940892388331929636)) (node (lf 35737416572945) (lf 14832853149) (lf 3408193) (lf 35737416572945))) (node (node (lf 221203) (lf 33539064504349) (lf 1117024664621220008) (lf 3473785)) (node (lf 35736342749201) (lf 106115691421881) (lf 136905708339416) (lf 131956697071716)) (node (lf 1417261) (lf 7449862223) (lf 3178773) (lf 1417261)) (node (lf 3691421747) (lf 14967087321) (lf 3195211) (lf 3691421747)))) (node (node (node (lf 13221568645) (lf 828761849185206420) (lf 13134550210374361710628) (lf 3359067)) (node (lf 32437673631771) (lf 35738356244535) (lf 8523735087) (lf 1474612)) (node (lf 55528894275589) (lf 4899528711) (lf 2089087) (lf 55528894275589)) (node (lf 4228259887) (lf 132505178579145) (lf 3457321) (lf 4228259887))) (node (node (lf 9740205152082650513412) (lf 136901614297269) (lf 1612349146718060582) (lf 3539301)) (node (lf 51131384602653) (lf 106115691405495) (lf 111225344864161882050265136) (lf 100066161770526)) (node (lf 3691323431) (lf 745549) (lf 9408965512754617893054) (lf 3691323431)) (node (lf 16040452239) (lf 8255152219) (lf 3473719) (lf 16040452239))) (node (node (lf 18143082815497) (lf 4228341787) (lf 62129453998121) (lf 3457393)) (node (lf 2080595983) (lf 7084410014100092207262) (lf 2056371) (lf 139650057355316)) (node (lf 101716168319113) (lf 14832771277) (lf 3416479) (lf 101716168319113)) (node (lf 91882494649641645491191824) (lf 1826911) (lf 3547567) (lf 91882494649641645491191824))) (node (node (lf 1946329107) (lf 33538661785629) (lf 1639371844329701452) (lf 3219847)) (node (lf 1297071879269629968) (lf 869299194305052832) (lf 2056315) (lf 1297071879269629968)) (node (lf 4094009381) (lf 16040714439) (lf 3244315) (lf 4094009381)) (node (lf 12282405043) (lf 122060556402896) (lf 3342667) (lf 12282405043))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8be11784db046d 0x5d211bc1ff0465 0x18e2161c2c3059a 0x18e632d82cd8d0a) (w 0x16ea37ec6890c25 0x4ec11646ff8d12 0x1694091816d056a 0x15442a685530b1e)) (q (w 0x14aa380c0050a96 0x1452381c545092a 0x1a2434347058a12 0x8840af821c8d0f) (w 0x1b6c24286d88e0f 0x1c2e26b85148e13 0xb0616082cb02e9 0x1a92165c40d0871))) (q (q (w 0x1462386c6ab076e 0x11cc27e470f8a12 0x1c4e34285d68e23 0xd0c2b7867f0bed) (w 0x1c3a2b7c00100a2 0x199426a4715851a 0x150c29646658ac6 0x142414a85188e2f)) (q (w 0x191c33086188e33 0x1c7637f85b08e37 0x1aaa38fc6850c15 0x1c8635286a708ce) (w 0x1a8434e82410d45 0x1c4e38985b28e47 0xf1e1e38263014d 0x1a74351824d0d55)))) (q (q (q (w 0x1a7412386a28e4b 0x1ca628485168e4f 0x13f2395c2a90a59 0x7a40ba472d88da) (w 0x6ac0d3822c8e5f 0x1cce0f883028e63 0x10222ddc5bb0459 0x7dc10a47358746)) (q (w 0x190434486588e6f 0x1cee242851c8e73 0x196a2acc5590af9 0x18c42fe457d8d0a) (w 0x1cf60b683430b4e 0x13ea39fc4a502e9 0xdd41da474189ce 0x1d160f882fa8e87))) (q (q (w 0x19c23a3c28d0a31 0x1cdc27885b30d0a 0x1d2e27482328e93 0x107a3a6c2cf01e1) (w 0xa5c28c474f89a6 0x1d4e28681748ea3 0x16ca3aac18b02e9 0x121c28e45b38d0a)) (q (w 0x18d42db475787ba 0x1d6e10a87598c1e 0x1d7e0fb875d8762 0x1d8631d86610c19) (w 0x8ba3b1c41f0762 0xb4c0ba4765828e 0x183e31a860e85a7 0x13e23b3c4e509f1))))) (q (q (q (q (w 0x11e428e47698496 0x19ce33a86728ed7 0x1dbe277876d8bb2 0x1c7c338477185e6) (w 0x13c43bac3b10ee7 0x1de634486408eef 0x13ea2d3c5a702d9 0xf6c3a8477b89ca)) (q (w 0x4241fa874c8efb 0x13dc26b85188e9b 0x8fc350477f87b6 0x8b23c1c69f0f03) (w 0x4440ab47858552 0x1a3433a86168f0f 0x142429a4617876a 0x1e2e01c86968f13))) (q (q (w 0x142d2866d0aa1 0x1e3e14a81748f1b 0x184e2b186130769 0x1e3a2cec6750b39) (w 0x19b42fc478f8512 0x1e4e0ff821e8f23 0x1e5630586850bd5 0x5d23cbc1f70459)) (q (w 0x107a145c28b0532 0x9b417047998232 0x156a136c0f101d6 0x182c1d542e18aba) (w 0x6440ba455b8abe 0x87c10e82d10abb 0x10923cdc1ff046e 0x186a3cec3ab060a)))) (q (q (q (w 0x4640ab461b8c6a 0x5d23d0c4590f3f 0xaa43cb4205840a 0x84c38982f08f47) (w 0x143e28781748f4b 0xb022f8c6350be1 0x40c1818301051e 0x18d618483aa8207)) (q (w 0x15462a985510009 0xeba2a9c5630b75 0x6c417f45638c16 0xe1426341b1836e) (w 0x1e9e0ff821a8b77 0x17022d0c5610b41 0x15842dc45c18ac2 0x16e63c6816c8ac3))) (q (q (w 0x8b22d2c5a502d9 0x17e41a1478d89a6 0x197e330865e8bf3 0x115e1848457065d) (w 0x8723d4c1d90f41 0x64410e47ab804e 0x17be33085ee8f5b 0xeb23cac7950761)) (q (w 0x1e9a3d7c55f0c16 0x8fc11b47b1847e 0x1ed624684268f67 0x123dbc4d10a59) (w 0x158a2a5c54d0a96 0x19842cf454d8abe 0x158e28485368abf 0xeba2cfc6890b31)))))) (q (q (q (q (q (w 0x1d841d747b980fa 0xedc27b47bb883a 0x1efe11f84f88f7b 0x14b23e0c5a102ad) (w 0x10723e1c3e9055e 0x14c23e2c21509a6 0x86a3e3c439099e 0x135c26d85170846)) (q (w 0x86a211c4fd09f6 0x63c28b84df0316 0x1f2e24a85288f93 0x28604f80a10e79) (w 0x1ec23e6c6750d19 0xec23d5c1ff0f56 0xa3c0ba47cf8612 0xfd429c4285850a))) (q (q (w 0x80409b821a851f 0x1a14321417182e2 0x197633a865c8fa3 0x13023e9c645097a) (w 0x1f4c21d47d58cb2 0x18e631c84bc8fa7 0xc0418182c50509 0x1f6626784388faf)) (q (w 0x1f6e1ec839d0811 0x145a3eec7610835 0x1f3432247df88f2 0x191e33086468f9b) (w 0x19023e8c7d10c15 0x198431d459f8b3e 0x17b632e85ec8c77 0x1f428c84df0439)))) (q (q (q (w 0x19061d583b1079a 0x44426f87df0841 0x5d232ec223043a 0x1dcc1d74661857e) (w 0x121428b477389da 0x8040d987548fbf 0x1d56181821d0446 0x123f0c4e1043d)) (q (w 0x99c17142e185c2 0xb4e16c82d285c7 0x14dc0dcc1b90461 0x1f8e274850905b2) (w 0x7fc11b81b70469 0x135c2868175036f 0x1f9e206843a8fcb 0xb8e11b81b705c5))) (q (q (w 0xebc25e857d0c15 0x182e3d6821e8afb 0x8ba3cac7950661 0x17723d6c139053a) (w 0xe9c03845dd8bbe 0x1fa6206843c80e3 0x1e6c17147eb863a 0xb8e0ff821d036e)) (q (w 0x1e6e34b81db0d51 0x8de16484e9046d 0x1f8e0ff87e30f1d 0xc0203dc07b09c5) (w 0x14ba271c1090582 0x19d432247cd8f9a 0x1fb61c686968c8b 0x1fbe148828702e9))))) (q (q (q (q (w 0x16123f8c31d0769 0xedc39645858bbe 0x13c43b682f28e5b 0x14e4252850e8fe7) (w 0x1e442f147f58a7a 0x1bea2f1c3110686 0x10aa3c8c5430a8e 0x14e23fbc51509ba)) (q (w 0x143e287817505aa 0x1d56146875505f9 0x14ee29d84d70a79 0x8e0118193026d) (w 0x1efa0c9c4e70f65 0x8ec11b453d89ce 0x1eae11f87aa846f 0x1f223d9c4470fd5))) (q (q (w 0xf943a147bf852a 0x155e2ab80048e87 0x122a7c54f0009 0x168c0b640058aaa) (w 0x15562d4818882db 0x6ba0c4c5ab0311 0x170c13241af8b5a 0x16a62e282648b47)) (q (w 0xd0a132c5c704c9 0x17dc1a145ab8bea 0x170e2fd83428b5b 0xd0a2e2c5fd0685) (w 0x18041bc43438bfe 0x171e30f83c886f3 0x13521e4c6210791 0x19a426a45f58cce)))) (q (q (q (w 0x135633584d48bef 0x141a2fdc6830a0d 0x1a242d145078d02 0xde634483788b47) (w 0x15522e3c6890b8d 0x1a142d445558d0a 0xf2634283c88b53 0x17da2fac6850be9)) (q (w 0x177c2c145f78cea 0x15d62ef85748b07 0x6ba0c4c5df0311 0x19f40b641af8bbe) (w 0x16ae33e85aa82db 0x16b22a7c67f0a9d 0x19b42ca45ad8cfe 0x1632a80048b2b))) (q (q (w 0x15ca2e1c6550b85 0x18c42f245738c62 0x179631886288bbf 0x17122abc6310aad) (w 0x174c2c945c58c62 0x15a62e985688b27 0x1f122c6c5d30b19 0x1dbc17a45d38232)) (q (w 0x17fe08c84208bfb 0x180608c874f0421 0x187e0fd81f90b71 0x188610b8213022e) (w 0x18062d982cd0c01 0x18a624881970a31 0xbc2318c2d30e95 0xabc27886558eda))))))) (q (q (q (q (q (q (w 0x9ec2fe46678a86 0x19ae3ba84f28cd3 0xabc32ac65509dd 0x11c419d466d8a86) (w 0x9ec33346758746 0x14e40de82de8ccf 0x1dc216fc5090f12 0x145233ec54703ba)) (q (w 0x1db427846298c52 0x7940f686608cff 0xc020f6c30305fa 0x7b43f781e5058a) (w 0x7b6013821a83cb 0x6cc0ba81710402 0x1d5418182fd0f7e 0x198601180d282e3))) (q (q (w 0x86c1b381950921 0x135c26d85170a32 0x1a0e38f83b08d03 0x147428c818f0ea5) (w 0x4f40a085b8831f 0x1a2628485388d0b 0x4da0b8c28d02e1 0x86c10e8027032a)) (q (w 0x1d2e28e851909be 0x103424a813f0875 0x1d4e09f87e68e9f 0x1d562e2864f0905) (w 0x1daa3b6c07d0761 0xb3c35f476b879a 0xb24363476f8dd2 0x12423b7c76f058e)))) (q (q (q (w 0x8823b8c51706ce 0x1ee23bac07d0222 0x134411647b9879a 0x1f261e683ae8f8b) (w 0x10343f5c4950871 0xace159852c8ff3 0x14aa3fdc4950975 0x14ba3fec19f0346)) (q (w 0x94a3ffc19f0346 0x94e111822103fe 0x20062d5864b0901 0x67c0ce87c50ff9) (w 0x200e158822c8f8b 0x200a402c17d0901 0x8ec10e480383fa 0xb6c344480783fe))) (q (q (w 0x2026269843c85b7 0x1f9a405c0310879 0x19da406c1a3033a 0x1034279841d0c76) (w 0x201e1468806901f 0x8b2405c02f1015 0xa343d34811853a 0xd6421048138476)) (q (w 0x137c28c481586a6 0x1c5a40cc221102f 0x106a40dc2a30a06 0x1034405481d86b2) (w 0x208613a80c6903f 0x1992411c4790a29 0x122409b4825881a 0x20a600b8158904f))))) (q (q (q (q (w 0x14b2129c66104a5 0x11c0644661853a 0x20b608884209057 0xbca2adc34d0ab5) (w 0x140c295482f8556 0x20ce25187889063 0x20d614a84890e51 0x169a41bc1390471)) (q (w 0x14e241cc1c3039a 0x142441a883b85a6 0x20fe16187f4907b 0x11243a983730879) (w 0x145a420c13f081a 0x1eac09b48438a1a 0x1922422c23f0f4e 0x154c2cc48478b82))) (q (q (w 0x7bc0f381748aa7 0x7be41a82c283cf 0xcee19d801f0669 0x8722cec59d0f0d) (w 0x6f425541ed83da 0x129416e85368f0f 0x8fc3f188449093 0x145c0ca87b0908b)) (q (w 0x8fc28487e3108a 0x191632285d8908b 0x86a425c4e509ed 0x136c28b81ed104e) (w 0x724417482789ae 0xa940a1822c8393 0x142bd809c905f 0xfcc1ca8406909b)))) (q (q (q (w 0x3ac0dd8056909f 0x15e1a383ef01da 0x158a075c5f50d15 0x121428a41bb89d2) (w 0x214632f84ba868f 0x1532429c4950a5d 0x1144364454d80fa 0x1a06413868090ab)) (q (w 0xc423f0c7e10851 0x146a413c54b0bc2 0x140c39e4857891a 0x14bc29683730936) (w 0x216637e8687076a 0x13e239cc739087d 0x6f40dc485b88c2 0x21761c084aa8373))) (q (q (w 0x126418d874306f1 0x1c6c21c43798dfa 0x1214385885a8e37 0x1d0e27286888e17) (w 0x111c42fc3090ec5 0xe8c2664861881a 0x21963ee83b090c7 0x145a087c10f03c9)) (q (w 0x110c20e41e58f1e 0xe8c2034867881a 0x21ae1de83ae90d3 0x84a399c2470e65) (w 0x129429d486d8eb2 0x14ec0df80f090df 0x21ce1d3840490e3 0x147243ac0850425)))))) (q (q (q (q (q (w 0x19c427948778526 0x1424148851690f3 0x14243be487b891a 0x21fe3e0863e90fb) (w 0xa3a440c5091091 0xa3e272850905ba 0x220e33285b10425 0x100a442c4930871)) (q (w 0x8642134887820a 0x135c26c85171113 0x222e24284f709fa 0x139429a87870a71) (w 0x22361d184048f0f 0xd1a447c1b5098d 0x116c27948918a12 0x19fe33f82f488b7))) (q (q (w 0x21e2421c4851085 0x21b41d848798e3e 0x224e15482ee90db 0x3b244ac1d90981) (w 0xa5c39d4897853a 0x226e14e82ee9133 0x208a44ec1a90941 0x199a44fc41b079a)) (q (w 0xfc4419466781ea 0x228611e821c9067 0x1e4e11e812d0f25 0x20bc14f80750b71) (w 0x80410d48a3845a 0x78439748a5825a 0xc740a883308e5f 0xef41a148a78f66)))) (q (q (q (w 0xac09a48a986b2 0x109c2128191026b 0x1cec28a84dd1157 0x6a40a248ad890a) (w 0x1c42457c439087a 0x21c17048b1848a 0xb4c0dd48b38102 0x65c13381748377)) (q (w 0x84a45ac5190a2a 0x6c426461f8c3e 0x84c10b81f703f6 0x26c2ab48b78752) (w 0xe0c25548b98b4e 0x171428341bf837e 0x17dc346852c8a0f 0x1ee137807a8bef))) (q (q (w 0x9be0a382d7045d 0x1ed2346c879075d 0x1f3421d47b58262 0x22ee23784f88f9b) (w 0x229245ec3650629 0x13f2452c2470506 0x66424848bf876e 0x1d8431a48c186d2)) (q (w 0x23161ed85189187 0x10223f7c4a50fdd 0x14042fa437b86f6 0x231e3ac83ae8813) (w 0xc52464c2710ed5 0x122428e48cb8056 0x121c1d084cc919b 0x1fa622287e88743))))) (q (q (q (q (w 0x207a467c4450fcd 0x113c3a7481f888a 0x1fe622187f88e9f 0x722407c445101d) (w 0x13a441e41c981ee 0xde61f28378907b 0x23604680090121 0x156a048c4490ea5)) (q (w 0x1184456455b869e 0xde61c383788ea7 0x204a3a4c1190e91 0x10343cc48ad824e) (w 0x22661ed88988f33 0x1a9242ac45310a9 0x2304069478b8f16 0x202c2dc48c18a3a))) (q (q (w 0x8440cf825700ea 0x15843cb8157042a 0x4fc0fb85c10b42 0x55c0bd821091a3) (w 0x7dc2d0856111a2 0x154c0ab48d1827e 0x4fc224880d035a 0x1d42ab45538122)) (q (w 0x85420f80191016 0x7dc2cd85b3059a 0x234e2248119081a 0x1584468800f0429) (w 0x12d440248d183ee 0x18fc20f841d06aa 0x234c0ac815711a2 0x11242d3816d0c96)))) (q (q (q (w 0x7dc2a9840d027e 0x13522a9c0910232 0xd5440044d58a0a 0x12d40be855309aa) (w 0x234431f841f083a 0x5640ab80911082 0x1356206813f0892 0x13e2325c11f0429)) (q (w 0x85a468c4e7048a 0xf3413883af0eb2 0x143a3acc5150a2e 0x41405848819102) (w 0x4dc06880d30012 0xf6c35940098046 0x142c1eb87508047 0x4de3e887b28163))) (q (q (w 0x17bc31d88a7083d 0x18d4304860d0ef2 0xd9428e43d7881a 0x1ace1c2833286cb) (w 0x109421383631195 0x2342385c4850e16 0xe8c1dc48a788de 0xb6a469c403080a)) (q (w 0x96411642db89d2 0x1e3421d425984ae 0x10e20d1c1a3033e 0x2356206878d863a) (w 0xa5624482950a39 0x235e1ea83d90691 0x12940cb88b50fe9 0x121c1a483ed0f12)))))))) (q (q (q (q (q (q (q (w 0x20cc46b870f0a2a 0x38c13248d98a12 0xfaa051c5050146 0x222132c5ad0c5a) (w 0x492044c54b0aee 0xdec201457782f2 0x25404d808886f7 0x13040be875491b7)) (q (w 0x7fc45048dd8976 0x14041f085289143 0xf841f2873c91bf 0x18a4246851491c3) (w 0x155c2cb814491c7 0x39a405c0751016 0xd5424048e5809e 0x4642068799083a))) (q (q (w 0x8d40a3817491cf 0x23a626b84df0a1a 0x103424a84430f99 0x23ae2a585648f9b) (w 0x23b609185570b21 0x16562d285950289 0x141a477c3e50a5d 0x1c7c2fa83af077e)) (q (w 0x217e206885e8a0f 0x23c6243839f098d 0x20e2479c2e10685 0xbd617882f5053e) (w 0xb9434e87270e89 0xf2c1c083488e8b 0xd9c41f856311eb 0x7bc14687290e2a)))) (q (q (q (w 0x1534110483f906a 0x203c27981110ce2 0x20fc26d84e50d56 0xf340f787450892) (w 0xa3439484790e2a 0x23d434441ef8d4e 0x1ca438a83670ac6 0x1f7c0f74367851a)) (q (w 0x1a6a0f7c28d0a12 0x1d16084854d8132 0x1c7c0ab8775075d 0x4fc33d86710b42) (w 0xbfc39381c109e6 0xa34172874505fa 0x1aa422584db079a 0x7bc38a84e90d42))) (q (q (w 0x7be1b384e50d56 0x1a321b3c3f10691 0x264350477580fa 0xb3c34d82c9107f) (w 0x1a220f7c1ef11eb 0xf641b348f791ea 0x1214266436791ee 0x1aa447cc3a311ef)) (q (w 0x3a406948fb8a82 0xd8c1b240d181a2 0x7dc08c821481d3 0x1a8c12187250d42) (w 0x1fbc2b143638d56 0x1aa43f686a486cb 0x6640cb80d28fdb 0x84c00b88ec8333))))) (q (q (q (q (w 0x5cc14d47ef8422 0x8f43d3417382de 0x23f603a808891db 0x8bc31881470409) (w 0x14fe169853e840b 0x23ca318c27b10e9 0x1f0433d4875860e 0x4fc3cb47c188b6)) (q (w 0x22fe23388be91ff 0x154a480c13f02b5 0x23fc10882b1030e 0x1de437f85b303ee) (w 0x166c166841d0b32 0x154e224840d0232 0x55a2ccc87f0839 0x4d4212487f8aa6))) (q (q (w 0xf442fc4903884e 0x2262a88089079e 0x19ba449c5431125 0x1edc11649058c26) (w 0x19ec33785c10d0e 0xc7448284ec920f 0x8c60ff8230920b 0x1072484c3b30fd1)) (q (w 0xbba485c17f030e 0x46443f47138e26 0x1e1243fc449027e 0x19ec2e0813f1012) (w 0x1e623c2c66f0ef2 0x23ac01e47998612 0x115c25988d49013 0x23ae342815688af)))) (q (q (q (w 0xaa43c283b3120d 0x13be2778785827e 0x1f9a486c45507ad 0x58a2cfc79f0b3e) (w 0x85a0b1c41d0222 0x185c3e5479f8222 0x572488c31d121f 0x107a489c115039a)) (q (w 0x1fa208dc11b061e 0xbba48ac1410646 0x904180491783b2 0x246e1a784c29233) (w 0x247615682a30b4d 0x10fa48cc2c71231 0x1f64381491f892a 0x44c48e4703892a))) (q (q (w 0x75c01c82ef02ba 0x24861b983428fb3 0x10fa43bc3db10ed 0x133c21d49238272) (w 0x249e24a87cb124b 0x8440ab81f5106d 0xf4a41bc5610b42 0x169a494c5ab0c46)) (q (w 0xdbc260492b822a 0x9f448e492d86ee 0xc447e492f8bfa 0x13cc33786fd076a) (w 0x156c23e88e09263 0xab429384c1097a 0xfd416d42a38546 0x24ce05d82ee8ab7)))))) (q (q (q (q (q (w 0xd041e949358fe6 0x24e641383aa926f 0xd0c18883bd0755 0xb40ad493b8bce) (w 0x13cc33d85a10282 0xc3440e83aa927b 0x1ae443e8790903b 0x1fa41b984a0927f)) (q (w 0x2014407814f0fce 0x201640686510cae 0x24fa4a0c3a30671 0xfd4439493f8a8e) (w 0xa5c1ed82529287 0x251618683aa84a7 0x1bc24a3c09511e5 0x1b0637086c10ab6))) (q (q (w 0x201c40980270115 0xf941f386c0804f 0x2526146874a8de3 0x4341ed88d31181) (w 0x252e2a088dc9183 0x1bea47bc46311ed 0x1f2a44cc6f91132 0xc7441347cb8a82)) (q (w 0x13cc2a18784929b 0x24042bb81588f0b 0x253e2ab8591027e 0x250244cc8990d75) (w 0x15dc0ad495188c6 0xcac413495382b2 0x15043fd49558026 0x239e13c88e692af)))) (q (q (q (w 0x1fca3d4c6850f51 0x150c41c892f925e 0x156c36f49599036 0x85a35ec6d30d7a) (w 0x10dc297495b84f6 0x257e206881c92bb 0xd22460c2931181 0x122c28583b9072a)) (q (w 0xa4c28c84050806 0x258608683db10ee 0x47613c811d042d 0x1c5c29783bf1241) (w 0x24862ab8543123a 0x135c0c781b10471 0x20920d8c51905fe 0x1cac3e1884d00f2))) (q (q (w 0xc434386a30a86 0x19bc1df86fd076a 0x1df2395c30f09e6 0x16ac1b9852909fe) (w 0x1a1c34c83d30c46 0x14a637e83b506a6 0xf417789131239 0x20e44ac80f9017e)) (q (w 0x206c1a185c50ad2 0x177429483210a86 0xebc1a9867b0b42 0xc3c37e83b50062) (w 0x19c438f83b10612 0x150c279866f0d0e 0xed2294c69f0d46 0x1cac29445698642))))) (q (q (q (q (w 0x19c438f83b1075e 0x21f434c452989e6 0xf3c395c69f0d5a 0x1a842ad869a90fb) (w 0x258e04a80931227 0x259617083210685 0x259e1da803112c6 0x1bf41a989698d5a)) (q (w 0x14a443e830f0cde 0x19c438f83af0762 0x7f42d3452989e6 0x2443328115093e) (w 0x21f63bc840d101e 0x11e435080950aae 0x1ab428e84ff0476 0x7bc14687471292))) (q (q (w 0x25ae20880310d3e 0x13cc33786fd076a 0xebc1e68529061e 0x13cc338871f0762) (w 0x237c21886648a53 0x178a4b6c687077e 0x209c03c896d0642 0x1bf41da803106a6)) (q (w 0x1bf41da831d0a86 0x23da4b7c4f30cde 0x76434b86a9074a 0x1a940ae81c103ae) (w 0x25bc18580130036 0x1a9c279867b0b42 0x6c0ec815c92df 0x25541a389670d52)))) (q (q (q (w 0x1cac4b18509079e 0xd4c1e6867b0b42 0x19bc37e83b50062 0x25bc35686a709e6) (w 0x25be1f6834892cf 0x1c7c1d789670761 0x1aa24b3c4f30ce2 0x13fc3e5c73b0f96)) (q (w 0x1a1c4b8c28d0e8e 0x1a7c279866f079a 0x1c5435649738d4e 0x1a7c4b386a312e6) (w 0x19c438f83af079a 0x8a4332471589e6 0x1b6444886da92cf 0x10d40ac49738dbe))) (q (q (w 0x209c00d815892eb 0x25de4aa831d027e 0x25e6185831b11e5 0xc0a4bdc1db0721) (w 0x14a438a497d851a 0x1c5617089208a53 0x2486190813d0e79 0x1ada4bfc25d0cc9)) (q (w 0x1d4628488910ea2 0x7be34f81ef0d59 0x1eb649387ad10a5 0x8ca4c0c1ef0d45) (w 0x260e26b84ff0cc2 0x8cc15f82c502e9 0x206423c882c858b 0xf44479482d8a3a))))))) (q (q (q (q (q (q (w 0x20a24c2c083079e 0x5c0ae4829801e 0xc844c24987801e 0x274157895c9313) (w 0x261c0ac88390ab2 0xc403a800f002e 0x2f4062866c92bb 0x13bc4ae88fd109a)) (q (w 0x1d4351881b0a86 0x1a1c33d85a10a52 0x19bc37e83b50062 0x66426444ef89e6) (w 0x21cc11c853305a6 0x7fc27483a70216 0x1a8434c86970d52 0x75c0ec81390d5a))) (q (q (w 0x5c4c381590382 0xf3403e8931001e 0x2624279867b0b42 0x1bf41da803100ea) (w 0x250a1d3c4f30cde 0x1a5c354869b0216 0x75c0ec86ad0d32 0x16841e68931130e)) (q (w 0x13cc1d380990cf6 0xc403a89888a67 0xf441e789688cdb 0x13cc33786fd0106) (w 0x14a427786a30a66 0x25c441686a689df 0xea41e6807d051a 0xb3410384ef0a52)))) (q (q (q (w 0x13cc33786870ce2 0xdb41b984ba8a67 0x3d4449809c905b 0x206c4ac88390176) (w 0x21f205dc0750d46 0xc3420c83430a02 0xb841d5895302b2 0x2ea43ec5570b22)) (q (w 0x1d42ab854f0af2 0x1c7c1d5801911fa 0xed401885330ce2 0x177433786870dfa) (w 0x81c29484f30cf6 0x201e40386a08177 0x1a1c4b8896b0d4d 0x6433786fd076a))) (q (q (w 0x13cc338871f0756 0x2ec10385290a66 0x7160e285a49287 0x8b4195803d03fa) (w 0x159c2a883ab10fa 0xb040bb813f0a9e 0x21f60e082ff053a 0x80c11680af112d)) (q (w 0x44411081f50402 0xfcc43e813f02ae 0xf641ea834906d6 0x170434d81091286) (w 0x23f4059867b0b42 0x19c438f83ab0032 0x1d41da80310a66 0x2ec4038099051a))))) (q (q (q (q (w 0x1bf4103852900fa 0x1fc2057c4f30cde 0x13cc33780bb8dfa 0x44c13c82168403) (w 0x1a5c03886a88407 0x1c60e081d703b2 0x1c5c0ba84ff10ad 0x2162299c29d05ae)) (q (w 0x177c354891d12da 0xcac352831112a2 0x14cc117813902b6 0x33c35380ab00e2) (w 0x8408c8271020a 0x854109869b003a 0x1cc0fd8093011e 0xc6434385a10e2a))) (q (q (w 0x19bc37e83b50062 0xd4c18283cd0a86 0x80c338871f0762 0x13cc33d85610d3e) (w 0xb9c3db4021811a 0x6c10a821702ba 0x249c35440718026 0x14cc11781390e76)) (q (w 0x41435380cd0156 0x1a6c34c811904e2 0x24c31882150426 0x1c438a802103f6) (w 0x16841d883530406 0x19c438f867b0ac2 0xed401886870ef2 0x1a7c279866f0dfa)))) (q (q (q (w 0x1692010c3cd0a86 0x83c13c81570352 0x20e415782ef0a5e 0x2042a88557109a) (w 0x841d7408d810e 0x16842ee86a1011a 0xc4338871f0cf6 0x206c34f86fd076a)) (q (w 0x150c279866f0d0e 0x20e413c88928043 0x2362a885570b4a 0x23404380710761) (w 0x8404a87a30276 0x1a8c12a881b0a86 0x177405784eb0d3e 0x19ec2b085a10b82))) (q (q (w 0xc434386710e3e 0x13cc33786fd076a 0x44c0bd82168043 0x23628182b280e3) (w 0x23e03887ff0b49 0x14b41b985010685 0x242c4aa40cf8a5e 0x85410b815d09a6)) (q (w 0x33c15b85a50226 0x178a046c08d011e 0xc74190849511be 0x14041b98928811f) (w 0x6a62a187170a5e 0x25439b811912ed 0xc433d85610b42 0xd4c33786fd076a)))))) (q (q (q (q (q (w 0x19c438f83af0762 0x2bc34f422f89e6 0xade0c384808567 0xcae08c85d3042e) (w 0x25e414983cf0d31 0xcac35383110e76 0x194404685410d52 0xb842a8884d0bce)) (q (w 0xb3433d85610b42 0x1bf41da80310d0e 0xec41a983cd0cde 0x13cc338871f075e) (w 0x42440b81b0811b 0x84c34d8271058e 0x1f2a163c1fb0126 0x85c35384d104e2))) (q (q (w 0x23408b830f042a 0x19ec2b086a1058e 0xf341d8866f0d0e 0x13cc338871f075e) (w 0x464407408d845e 0x150433081b0845f 0x146435484df09fe 0x8bc35341b18e76)) (q (w 0xa4c08686a10362 0x1a6443b847907b6 0xb0417e41b1810a 0x89404c82510d36) (w 0xa4c1ed81990362 0x21434c810d10ee 0x1a1c275808d00fa 0x1802046c4f30cde)))) (q (q (q (w 0x6c61d585ff1192 0x574117c06b1011 0x6160bd8185058f 0x7dc1b9c11909a9) (w 0x44c0c282108a67 0xad415885a500a2 0xc4419e834d11fe 0x15c445985e7063a)) (q (w 0x7dc04080870aa2 0x7dc0898700830b 0x198609f81568bcf 0xacc01080af0119) (w 0x23608c85e68043 0x2484057c3cf0501 0x674038816d0b92 0x179e49081588567))) (q (q (w 0x140e28182570a59 0x8ac140817b02ad 0x4644a6452d8552 0x39a38bc3530e2b) (w 0x69c0d280bf0172 0x12e43d085a70502 0x174c195890b0a8e 0xc7426981f9104e)) (q (w 0x172c38b8215042e 0xb842a885570ca2 0x15842c285a1109a 0xec41a982cd0cf6) (w 0xc4338871f075e 0x13cc33786fd076a 0x1be42ad86c28173 0x142435647178dca))))) (q (q (q (q (w 0x9c43dbc5190f43 0xf340fd82130f97 0x179c2e480ae8fff 0x1c40ce82eb02da) (w 0x85c0ac815d03f2 0x2e408b8013042a 0x1bf41da87ff06a6 0x1c7c1d783b10cde)) (q (w 0x19ec2d085610ce2 0x45c38a407189e6 0x2e601880af86a6 0x72418e880902b9) (w 0x15442ab85a51072 0x2720b6c031109a 0x15641a083c111ca 0xb9c17485e70ae6))) (q (q (w 0x5740ce883903ae 0x7e40b6801302b2 0x80c05c8215042e 0x55a05cc03106a6) (w 0xa040e383cf1242 0x174c48584810b4a 0x19442e5831d104e 0xb342d082e10aa2)) (q (w 0x1c7c1d783b106a6 0x1bf41da80310ce2 0x7e426982170cde 0x13cc33d8561042a) (w 0x564159815c85cf 0x85c0fc82e70026 0x177405c80af042a 0x19ec2b085850b42)))) (q (q (q (w 0x1c7c1d783b106a6 0x1bf41da80310ce2 0x1c603884f30cde 0x12f401e838f00d5) (w 0x1ffc038403d82b6 0x1c7c1d7867b0ac2 0x8429484f30ce2 0x202407b82ec80e3)) (q (w 0x20e42d2815b0556 0x168a057c5570aa2 0xc7421a80af0542 0x2041df83c10cca) (w 0x83c1068113010e 0x2be34280ae8173 0x1ab2159c3470d4d 0xb9e35486a71122))) (q (q (w 0xba62a383cd0232 0x224426b82390dd1 0x13a441b4559868e 0x15ce2a387910dce) (w 0xa742b985590d4d 0x202409c80f705da 0x82c41c815d02ae 0x16842ee81f503f2)) (q (w 0x9cc47545598aae 0x15ce10882eb04f2 0x204043831d0ab2 0x13cc33d85610b42) (w 0xadc3004559879a 0xba42ac88150842 0x21342798671059a 0x22cc3288081010e))))))))) (q (q (q (q (q (q (q (q (w 0xade2a383a90062 0x1b82174c4e90471 0x158a2acc6b10526 0x1564274853910ba) (w 0xd222f3c5090a32 0x156424581bb0952 0x179c28c851502de 0x10dc25f416f8a12)) (q (w 0xfb434445e7829e 0x5be27482d302de 0x146428a8559032e 0x12bc35386ad0a12) (w 0x22cc34a80850a92 0x71c2d24197879a 0xd6424141c783a2 0x1e464bf82108e2b))) (q (q (w 0x14720e2c1cf0389 0x1084300847904e2 0xea415b81970232 0x13cc33882cd079a) (w 0xf6c35b41978062 0xade1ed86b4839f 0x1ad624284630859 0x1ad435bc3db0d71)) (q (w 0x44417381cf056e 0xeac1828085063a 0x13cc338871f032e 0x155405742e78a8e) (w 0x155c0fc820b1072 0xd541ab85730d73 0x1774173831d104e 0x213433d85610b42)))) (q (q (q (w 0xeac04080870062 0x13cc338871f032e 0xd0c07083c885cf 0x202407b832105da) (w 0x7e4105883902ba 0x19ec2d085dd09a2 0x4640188557109a 0x239c10843c98ce2)) (q (w 0x464184830d0792 0x19ec2b0854705ce 0xc44598651059a 0x65c1d580870102) (w 0x1c7c33786fd076a 0x1562173c4f30ce2 0x142428c88e30376 0x15ce1ed86b08793))) (q (q (w 0xf24011887b0376 0x14640b785588793 0xf2c1b3416f8a12 0x15cc27482d30d12) (w 0x10ac246816f0046 0xf24249843b0816 0x152425786a70bce 0x1ab41a5834d06aa)) (q (w 0x1de4088831d104e 0x21c04086770cbe 0xc1401888b30d2a 0x1bf41da81970756) (w 0x13cc338871f0cde 0x23920b7c08505ce 0x25d43c843678202 0x76c0e3880903f2))))) (q (q (q (q (w 0x12bc1e48493097e 0xd341aa86a70a92 0xc7441386ad0696 0x19ec2b085a102de) (w 0x1a542a886770cbe 0x20404380311166 0x1bf41da81970756 0x13cc338871f0cde)) (q (w 0x9520b7c08505ce 0x13a417482350592 0x81c10881f509d6 0x16840ab81390ac2) (w 0x5620cbc4f30cf6 0x16940e2819d1012 0x1a542a4419d8aa2 0xed417380311166))) (q (q (w 0x84038866f0dfa 0x97441241c789e6 0xa040c388668793 0x1a840cb820b0792) (w 0x15442e582cd010a 0x19bc37e83b50062 0x1ab408c8081010e 0x8403884f30ce2)) (q (w 0xf2c25c88668797 0xb9c0b78119038e 0x842798671059a 0x13bc4b9416f80e2) (w 0x3220e3c021079a 0x604070c2ed01c2 0x3d4092857704fa 0x9f413a868485cf)))) (q (q (q (w 0x202403580e305da 0xf2e07a815d02ae 0xbac41c809f0191 0x209c1a683570796) (w 0x3d42c882e7063a 0x6447e884d0aae 0xb940b781c70756 0x177403880750a8e)) (q (w 0x19ec2ba85830b42 0xed401886710e3e 0x71e279866f0dfa 0x19bc37e866d0769) (w 0xaac2d242e789e6 0x20240ad42a18542 0x1694073804d034e 0x3d41768275016a))) (q (q (w 0x20aa1e5c5510542 0xbac41c81d7013e 0xeac31a830d0796 0x155c07a856d05ce) (w 0x45447e884d0aa2 0x1c403a816f002e 0x160c2c285a10bba 0xc4338871f0cf6)) (q (w 0x13cc33786fd076a 0x103420f4017838e 0x19c416680710752 0x27e00b81c709e6) (w 0x202413e804501c1 0x3d403a815d0796 0x23f442682e1100a 0xeac31a8019061a)))))) (q (q (q (q (q (w 0xc40e38017013e 0x1c7c37e8779076a 0x17742d085850b06 0x19ec338866f00ea) (w 0x1c4010854709e6 0xdd4073401782de 0x11605e80b7130a 0x8400b816f1301)) (q (w 0x128449285a2802f 0x70c41c809f81aa 0xbbc178833d029e 0x83c05c82a107a6) (w 0x15443bc8113041a 0x195c03a80870aae 0x21401888b30c56 0x38619e89368173))) (q (q (w 0x3dc332820b0bf9 0x5740ab8809086a 0x9cc0fc85a282df 0x5bc0e688390542) (w 0x155c2a883bf0782 0x9cc41c88ea838f 0xd6435c821104f2 0x155c0e383d306b6)) (q (w 0x2e41508916838f 0xc740e38113041e 0x16842ee866f0ce2 0x214276867b0ac2) (w 0x22cc3158551109a 0x2e603a8031010e 0x27a0e3c4cf0b45 0xbc40b5814f03b2)))) (q (q (q (w 0x83c15080af05de 0x15443bc8113041a 0x9cc0b6409f80ea 0x1ae410880af84f2) (w 0xcf41aa8357013e 0x21c426831d104e 0xc4459865700ea 0x7e441c816e813f)) (q (w 0x18d4057821109a2 0x2e41d5809f0232 0x15842d085dd0cde 0x13b4338871f0cf6) (w 0xc40438557109a 0x69c073409f80ea 0x67c07340af834a 0x168405781570342))) (q (q (w 0xaec47240af8b0a 0x6ba057c585015e 0x2024026803d01b2 0x159c2ba85a102b6) (w 0x40407340b98a9e 0x5b60e281a1033e 0x162c2c285a50172 0x2e62a8856d0092)) (q (w 0x5be1c7806703bd 0x5be0b7897b0975 0x168c06c803d02aa 0x10c405c816b0146) (w 0xefc1e08665086a 0x16841e984830092 0x15442d7856d0aea 0xc4070854f0ace))))) (q (q (q (q (w 0x6bc06c806a8147 0x16840ad8809009a 0x1994218816d0aea 0x17ec34285a5014a) (w 0x15442c5857f0b0a 0x8bc0ad404d8062 0x10d406f80d50173 0x5b601886650b46)) (q (w 0x35e08080d700d1 0x35c073806d009d 0x133c131843b02a2 0x162c2b8877902da) (w 0x13e0b580310aa2 0x1994404843502b5 0x364071826100d6 0xc426184a1009e))) (q (q (w 0x76c1b3404f82d6 0x10ec13182610942 0x1b60b587790cca 0x35606c80d50b45) (w 0x19c07180df0b45 0x10c425d81df01aa 0x53c0aa806d099e 0x136026816b009e)) (q (w 0xcfc1ad8359069e 0x44c106820f0146 0x181c2ba85850b42 0x162c2b886570ca2) (w 0x18ac07085510b5e 0x55a027c0750062 0x1552036c685033a 0x17c051c4c108fe)))) (q (q (q (w 0x174051405f80c6 0x10dc02f80e700b2 0x1660ae81571012 0x1760e28101015d) (w 0x1b40b382bb00b2 0x16142d081f90416 0x15442c585710b9a 0x71412b80e680b3)) (q (w 0x20240ab806100b6 0x8443328975086a 0xf4c1df83c100b2 0x15442b085850b42) (w 0x1740c4405981c2 0x7e410580a500da 0x15fc2b885cd0b42 0x55a02ec5510b16))) (q (q (w 0x17ec0bd8665086a 0x16c073405f8502 0x10d4404815700c2 0x95c12d866512ea) (w 0x84402f805b84ba 0xcfc1ad835900ba 0x1684070804f00b2 0x18ac42685610b0a)) (q (w 0x1d42a885cb0ca2 0x19cc33880bb0062 0x22cc33b865f0cf6 0xed404f8031010e) (w 0x214276866f0dfa 0x834107804c809f 0x15d42c285a10226 0x16bc2c585710cae))))))) (q (q (q (q (q (q (w 0x13603a80310aa2 0x16c2a885cb00bd 0xd5c026805d0422 0xcf419f834d06aa) (w 0x13c1d5831d104e 0x19ec2b085850b42 0x19dc32f86710e3e 0xc4043884d1166)) (q (w 0x1bf41da809f00ea 0x13604284ed0cde 0x61c0be81970d41 0x1ab408c880f00da) (w 0x19ec2d08087063a 0xed40188021009a 0x1c403a866f0dfa 0x842027c01709da))) (q (q (w 0x46402781f90792 0x15840388021009a 0x5c276866f0cf6 0x20e413a82f0809b) (w 0x155c2a883cb0542 0x9f42fe404f81ea 0x213407a804f039a 0x16842ee80751262)) (q (w 0xed4018867b0b0a 0x13e276866f0dfa 0x641d583a70d3d 0x1c4010831d009e) (w 0x1bf41da86710e3e 0x13400b84ed0cde 0x19c25d81de802f 0x1662828664809f)))) (q (q (q (w 0x1a8c35082370d3d 0x5c02680210d5a 0x55c09d85a4802f 0xbac13c8273009b) (w 0x209a02dc1f70422 0x1761d783b106a6 0x24e202fc13f1145 0x172031c33d01c2)) (q (w 0x464089831d00be 0x15842d085c100b6 0x7dc338871f0cf6 0x17ea02dc55109e6) (w 0x172036c3bf04ba 0xbf2038c7370232 0x1a64128810d0526 0xa74103822509d6))) (q (q (w 0x16c2e086a311fe 0x1c7c18e8071010a 0x13cc33d85610ce2 0x1c6289842a80b7) (w 0x16e04a809b00b5 0x1cda04fc3db0d5d 0x172051c087022e 0x2960518749063a)) (q (w 0x9e413988390099 0x18a026c1f70422 0xf2031c2e10c56 0xd3c05c403d8092) (w 0x6b401e80af86b6 0x15b417086070e62 0x3562a785670aa2 0x2bc33284310079))))) (q (q (q (q (w 0x35445c805104c2 0x15c42b682e10c0e 0x4fc2a785670aa2 0x126024816e807b) (w 0x1241ad834f009d 0x14413086650862 0xf40d181551172 0x194430387790e2a)) (q (w 0x16bc2b8856d05c2 0x15442c580fd027e 0x1260d58050807b 0x77c33284310975) (w 0x55445c806704c2 0xd541ab80b90346 0xf41d58827069a 0x1de4089805f01fa))) (q (q (w 0x4fc2d7858b03ee 0x21403188ff0092 0x67201ec5510ae2 0x55c108817b04b2) (w 0xdcc0fb813f007a 0xc740fb87790e3e 0x254051805b014a 0x16842e0809b0132)) (q (w 0x1c7c33d85750ac2 0x19dc32f866f0ce2 0x261431a403d89e6 0x16440928660809f) (w 0x14604d80950aae 0x29c40480f90191 0xeac413833f129e 0x160c2d080990cda)))) (q (q (q (w 0x13cc338871f0cf6 0x26c04a85510afe 0x5fc0c0898100b7 0xed4498805102d2) (w 0x19bc33d85a10dfa 0x19ec2d0866109e6 0x76c2a4405189e6 0x20244a7406383ae)) (q (w 0x19ec2d0805100c6 0x1bf41da803d0a52 0x1a5401084f30cde 0x5c04d809505c2) (w 0x2d417640518402 0x3e426882270b8e 0x7f402c406380be 0x18c2a484970b4a))) (q (q (w 0x202408a89850686 0x103448087c1103a 0x15443bc813f0122 0x1442b482e10d2a) (w 0x26c2e082cd0402 0x19ec2ee85a1012a 0xed401e85291262 0x1c7c010866f0dfa)) (q (w 0x16600b84f30ce2 0x19941e684ff0a29 0x57420c84130756 0x19ec2d0866f1012) (w 0x11e427986710e3e 0x30c05e806a80cf 0xed401e898080d7 0x13cc010866f0dfa)))))) (q (q (q (q (q (w 0x128404840a5802e 0x15a4057c2e10cae 0x1bf43bc85470386 0x16402884f30cde) (w 0x8400b80950136 0x8b41308664816b 0x7f40a7841501ab 0x152425b809081af)) (q (w 0x19bc3bc8059016a 0xb8434a802109e6 0x14400b80950136 0x16640680ae80a3) (w 0x16941ab817f00b5 0xa9414f882702ae 0x19b449a83ab0456 0x1c7c33d85a10bba))) (q (q (w 0x2542a884f30ce2 0x1bf41da89810136 0x16e49884f30cde 0x964116825f0191) (w 0x202403081c503fa 0x209c1ab894f027e 0xeaa030c5510752 0x80402d80611312)) (q (w 0x16842e0809b012a 0x19c438f867b0b06 0xed401e85291262 0x84279866f0dfa) (w 0x13a02dc051002e 0x18c052404f8636 0x251c3e08809022a 0x17042ee813f1202)))) (q (q (q (w 0x24c4027867b0b42 0x25404d86710e3e 0xed401e85290752 0x5c279866f0dfa) (w 0xed4190805b061a 0x186279866f0dfa 0x19c2d281c70835 0x4ec1158229022a)) (q (w 0xdd403580b9058e 0x2dc05e898506da 0x1841d580c50186 0x154433d85750b42) (w 0x14a4498805b009e 0x19bc37e83b5007a 0x13cc338871f059a 0x13e00b80950136))) (q (q (w 0x12d42d280d7101d 0x164048880d03a2 0x170419085510ef2 0xed4010805b0cf6) (w 0x26c279866f0dfa 0x13e0278017012a 0x31405e82f51301 0x19ec2ee804f0756)) (q (w 0x14a449880510aae 0x1bf41da8021007a 0x13cc338871f0cde 0x13e00b80950136) (w 0x14a402780830e55 0x19bc37e83b5007a 0x5e00b84f30042 0x8637586b50ddd))))) (q (q (q (q (w 0xf4a003c0070095 0xb84313811712b6 0x24c04b83430b86 0x1a2201ec71707ce) (w 0x1b9c24684e905a6 0x13e28483470a2a 0xf61e683df007a 0xf2028c1f91071)) (q (w 0xd4c435867b0ac2 0x19c438f83b1075e 0xb6c361403d89e6 0x1fda02cc04f0dca) (w 0x121439d82710f3e 0xf437c86fb00b7 0xebc1d883cd060a 0x19c438f867b0ac2))) (q (q (w 0x13c353403d89e6 0x18e1ef83cd00c3 0x84415b81110d69 0x20e41a181f9060e) (w 0x25c17682e10aae 0x20404380db01ca 0xf8c1f38085060a 0xc1c18f897880cf)) (q (w 0x1e24133873e80d7 0x10940c884d90fea 0x1f7c24284630d6a 0x102c44240a58a12) (w 0x4441c2842b0992 0x56c0ac83330382 0xecc426802f005a 0x29415b8067090a)))) (q (q (q (w 0x1de41ef87df04e2 0xc142848081010e 0x1a9c02786b7010a 0x18c1d5808507be) (w 0xd0c04b88b280c7 0xf9c1f1830700cf 0x16842ee8062815f 0x19c438f867b0ac2)) (q (w 0x13cc33c85f10cde 0xf63568017007a 0x9ec32785e501c1 0x85c40a84811002) (w 0xebc2e9886b0406 0xf8c03340638232 0xb6c34d406787ce 0xf7c18680670d42))) (q (q (w 0xb3438f81b0816b 0x2d62798671016a 0x18a05bc02d02b1 0x19c438f82cd016a) (w 0x5c279867b0ac2 0x2de01780b68173 0xf601e80b90d59 0x9ec318805105dd)) (q (w 0x170c48e862707a6 0x80c1a980518b8a 0xe4a05cc3af0762 0x2dc199820f0fb2) (w 0x22cc301806b006e 0xd0c2e285ad0bc6 0x3ea061c081010e 0x247417782f103ae)))))))) (q (q (q (q (q (q (q (w 0x223206bc113041e 0x1a6c35283db020a 0x21406183070d32 0x1a6c08288d28187) (w 0x30c1d583cd0d32 0x17c42d083df09d6 0x2e404283e90cf2 0x5c1f083e50a86)) (q (w 0x1584338871f007a 0x1aa4279867b0bba 0xd0c40a89448173 0x21c04082e10187) (w 0x2e408c8063016e 0x5c01e83e107ca 0x1c7c33d85610b42 0xf62798671059a))) (q (q (w 0xc14354805b0d4d 0x16e1d783b1079a 0x18e34c89610d4d 0x16c05cc0850d46) (w 0x1544326405b87be 0xc3c0fd832b01b3 0xebc1d88215102a 0x2d435640db8232)) (q (w 0x16c08c80b701b6 0x13ac00b85a1007a 0x1584338871f059a 0x30a05ac4f30cf6) (w 0x22cc05a83e107ca 0x16c08c80b701b6 0x168400b84eb007a 0xb3438f867b0ac2)))) (q (q (q (w 0xbba01ec4f30ce2 0x9ec33483eb01ba 0x16b4316892900a2 0xec4435820306a6) (w 0x151c0ec892d075e 0xd341aa84c280a3 0x2bc05ac5e300b7 0x30e1f18087125a)) (q (w 0x36e49483591235 0x24b41f180c30756 0x9c444d40c3810a 0x142438784e90a72) (w 0x1a8206ec6c70d7e 0x76406e86ad0ab6 0x1aec2ad86b081bb 0xf7c06e83db013e))) (q (q (w 0xef406d409f810a 0x6fc29d40db925a 0x764061809e81bb 0x1d5413c82ee813f) (w 0x2254261852706aa 0x2da06fc1d9125a 0x17142c688b301ae 0xf8406f834d0686)) (q (w 0x30c06d809f0756 0x151c4968051010a 0x16842ee801703b2 0x19c438f867b0ac2) (w 0xf427986770cbe 0x13a4164868880a3 0x7ec04b82e0813f 0xd0c10b8213022e))))) (q (q (q (q (w 0xd4c1e683e70f96 0x7e4342843a8187 0x45c08984d303f6 0x9c424982170426) (w 0x1dbc356870f0a76 0x1de406183df0d82 0x82433240c3879a 0xec443580c281af)) (q (w 0xf6c38740c3875e 0x38e2ac86b101bf 0x1dbc356868909d2 0x8c47140e58d82) (w 0x13a434482c905a6 0xd2c35680e30a12 0xf8c05785e30047 0x2141ef80e507ce))) (q (q (w 0x8c49440af810e 0x2bc1f383e30756 0xf7c061808501ca 0xd40ad4023895e) (w 0x19bc0118016806b 0x19c438f867b0ac2 0x8e028803d09e6 0x4c00a856f00d1)) (q (w 0x178c34b879b0936 0xe1419383a511ba 0x42420184050772 0xfa425783df0d36) (w 0xd4c35183e507c2 0x13ac1d783b1079a 0x19c438f867b0aea 0x14427986770cbe)))) (q (q (q (w 0xf40118541002e 0x1441ef84eb0172 0x7ec1704023802e 0x174c10a830f1152) (w 0xf608c83af0762 0xc3c0fd83e71099 0x4641d88215007a 0xc34033884c807b)) (q (w 0xb3401e8081010e 0x2dc2b086710e3e 0x13cc33d85a10232 0x20541de83d280a3) (w 0x22cc31580510756 0x46405b803d010a 0x15842d080170046 0x19c4166871f0cf6))) (q (q (w 0x2542a5402389e6 0xf61a983d30c46 0xd0c09d8377087d 0x17417088b9063a) (w 0x28c3bc8277012a 0x84c435809b0cde 0xebc1d8835303ee 0x1cdc08986710e3e)) (q (w 0xf4279867b0ac2 0x1c7c1d783b110d6 0x19ec2b080a30ce2 0x17a01ec4f30136) (w 0x16842e0804d0226 0xf404085510aae 0x158405181f70136 0x1282026c4f30cf6)))))) (q (q (q (q (q (w 0x4fc47f843f035a 0xd0419f893b063a 0x10fa028c6570ef2 0xdc41bb813f0ef2) (w 0x1be202fc63307d6 0x844088853b0852 0x124c24b82bd04b2 0x23fc23b843f053a)) (q (w 0xc9c18e840b027e 0x14449d8665095e 0x17c1a0833f0786 0x173c459877907be) (w 0x2641828081000a 0x149c21f405183ee 0x614033c13f11fe 0x1de404c80fd00a2))) (q (q (w 0x2042a58587010a 0x22cc04c805e80a3 0x17c1d9806680bf 0x13402883ab077a) (w 0x15d42d085c109d6 0x19bc3bc86710e3e 0x15840518017007a 0x8c279809b0cf6)) (q (w 0x8601086ec807b 0x8c01e87790a65 0x13cc33d85a10cde 0x13a416485388047) (w 0x15ec1f3809c807b 0x21c45980050686 0xdc19840058102 0x4fc21f404d863e)))) (q (q (q (w 0x17e46986a880a3 0x73441c80a11041 0x540ac815d027a 0x24c170801b0026) (w 0x24a431683eb01ea 0xd4c2e285ad0686 0x24fc0ec80da802b 0xf7c356875100b2)) (q (w 0x13c3564059879a 0x282051c5470143 0xf9c38b80a3112a 0xf7c00a836f06ee) (w 0x14342ae4015879a 0x147428a87f702e6 0x1fda051c6d90e12 0x1aa439d84850432))) (q (q (w 0xa543f28346815f 0xc141e680af0d52 0xf3405186a70d42 0x28e05982e5060a) (w 0x150c0eb80f9125d 0xd4c0518928815f 0x276001809c8147 0x5c1f280230145)) (q (w 0x1d540c1815c8147 0x125444a84bd065a 0x2742f180a303b2 0xf942a185ad0af2) (w 0x160c2d0801507d2 0x21ac33b865f0cf6 0xebc1d88353002e 0x5627986710e3e))))) (q (q (q (q (w 0x254c18885df0b21 0xdbc016802f0666 0x254a051c00106e2 0x178c2c88037005e) (w 0x600080a30b8a 0x1cea013c0270d45 0x1b9437386e1051a 0x31a013c69f004e)) (q (w 0xae40b48257008e 0x4f403b84cf0a56 0xe344a9843901fe 0x15044a5832d0652) (w 0x178c0398027092a 0x1a1c3bc858305c2 0x17442c886770cbe 0x16ac2b585890b8a))) (q (q (w 0x16b44c083e90166 0xd4c00083431252 0xebc1e6866f0be2 0x19c438f83b110d6) (w 0x13cc33c867b0b42 0x26041f48579013a 0x17c41a980010b5a 0x1c7c1d8886b075e)) (q (w 0x19e433d85a10ce2 0xd4c000801509e6 0x1c7c1d8886b075e 0x168433c85f10ce2) (w 0x5c01184f30cf6 0xf940f786f0804f 0xd4c0008015004e 0x17c41d783b110d6)))) (q (q (q (w 0x19c433c85a10e3e 0x8c00b84f30cf6 0x9e14e8934802b 0x7642a3868901b6) (w 0x1b7c369897309d2 0x2612023c3cd07be 0x1de494807f012e 0x1da030c0611131)) (q (w 0xf341ef806107a2 0x36a030c3e7077a 0x7642a3807707a2 0x11c1de83e700c2) (w 0x19ec2ee86770cbe 0x28438b406189e6 0x31405e85fc80ef 0x7642a38059013b))) (q (q (w 0xf7c023806100ee 0x19dc32f867b0bba 0xd22023c3cd09e6 0x1b6c1ea83d91066) (w 0x1d5202cc6df12e6 0xbbc25e834d030e 0x1640ec8547112a 0x14e429a829d0926)) (q (w 0x1b7c369850909d2 0xf9c00088f280b3 0x18600c807507c6 0x1b9a050c83d0d51) (w 0x28437286e3014a 0xf7c03083070d5a 0x16c03040a1860a 0x16405081d90a8e))))))) (q (q (q (q (w 0x17741ef83e707c6 0x19e42f8867b0b42 0x11c1d586770cbe 0x16627986710e3e) (w 0x16e16d883d0d89 0x2202030c0191099 0x2dc088807109b2 0x1afc41a87df00c2)) (q (w 0xc14284805b0dce 0x1dc395807f0e2e 0x1aba02dc6ad0d7a 0x13a42ad8539004e) (w 0x24f403040718a12 0x1df403886b100fe 0x13cc33d85dd0a12 0x16c0ec85470d5a))) (q (q (w 0x11c1d580590d7a 0x1c7c33d85a107be 0x1b52023c4f30ce2 0x16636f86d3013e) (w 0x16402dc8070d45 0x11e03e83df008e 0x402cc07500c1 0x261c05a8061860e)) (q (w 0xeac04e80da80e3 0x178a038c1d900e2 0x109203bc01900c2 0xd1c231809d89ba) (w 0x1a9c35486a5090a 0x13740f240a1860a 0xe8c2638425094e 0x1a941a4848508c6)))) (q (w 0x2841ea86a70d52 0x1dc1a58061060a 0x17c41f483e107ca 0x13cc33d85a10cf2) (w 0xc3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,446499648945733521454184698049423164645383),(2,28715308972083972669612038),(3,918828891648401543),(4,37887460549781589250162963966414004372),(10,50779349004309603501285396),(11,756671264831815721),(16,59244449449493052279816256),(17,756671264831479849),(19,792339356073441428640438132757),(26,10921089541962830520358),(30,1148555358832697527),(34,47521807626091793741245736918492266502),(35,2555883222985378622110634606927893),(36,9961593115210722435078),(38,12101532526851450544135),(39,9408870923967094718518),(40,13208364209914352427049),(43,8080394567646673240198),(44,310778063115952134),(45,99515734949942),(46,102762384340328391255310340),(47,1117014768143827056),(48,2018390324016262554692638284774430911219703829),(49,1117014766331396124),(51,7261870199318887070955812499660841),(53,405364103403053074),(54,1837537925454864445),(56,1240297431049231257235326573480874514769216355500860728395371739594773),(61,74357276694911356073320595),(68,28110403232314353705336836),(70,51510160846302823079829717666335080452),(71,7748197419632559346625107766845444),(72,1612349146516611113),(78,1130533264413204676),(79,140202632290487),(87,1000293939601940502530626920465),(88,14698324125),(93,27716730953),(103,1010274529195581993108338434110),(104,67405731857672160349945996),(106,124833028297921364977139750),(107,15237560097918792671269),(108,200662080077828),(109,911162558709700137711995060252),(110,1148549861274534031),(111,17114300573),(112,191321265004572),(116,13758931132),(117,210564664803378),(129,869295894964723869),(135,106115221610641),(141,13134550210374361489413),(142,11363649248705133256724),(154,887308094182588581),(155,187473511129126),(177,59155351787071936960587908623918473314),(184,8412584593506855878816),(185,864795044384989340),(199,120958896971950),(201,136901949841589),(204,8744747577974843482260),(212,63473212964359299388560309059175563292),(219,1107986675685302447),(220,9076874545743393079471),(221,140203705950380),(223,16108085391),(226,1783457341564592145),(228,11806492703663698731025),(231,125359157444636),(243,132504104681649),(246,846777897163571333),(247,12953042996),(256,66527433572425),(257,11363487112520941248532),(258,9408695262688423805097),(280,9076653869361651949734),(297,614087175341631618419661185172),(306,4649007398022665568286),(310,628940642424331266672850886798),(311,828762948495548575),(322,106115557081245),(325,12685000861),(327,140204444082335),(336,1783461190794838047),(337,567652135108394363380446502972434116239408),(345,137455128510564),(352,106115691282591),(353,140200686117036),(354,9076667380160534036652),(357,1612349146718314566),(358,3416421),(361,140200551833772),(367,77078097798421557863170206),(368,224851335888900),(369,76775866208405513500532884),(372,1148522370866495654),(413,8560262142083443769477),(417,224306412503116),(419,137455128584412),(433,93094113946121203903537172),(434,9408947495604309180605),(444,1860056472676327497),(445,120960776265888),(464,132506722082992),(483,1270082716897075218),(491,3837377681476385538089),(516,1878070870179274802),(529,9187509991781898322101),(555,886464204214995786619224137798),(557,206716307021865),(618,886454532365473789395949920292),(625,869295894964830367),(641,14093889002891697954875),(643,1032480077543238171088214442004),(647,9408947485157673500831),(662,430166095800033789939768870539885099122716),(669,140203706269886),(670,136904768413877),(671,77078245480485829779841196),(677,213856219611140),(678,1294391),(679,216055242866692),(680,218254266122244),(681,10957937992465178337321),(683,222652312633348),(687,3481897),(688,3547445),(689,140204243271870),(698,3547409),(702,316946806270231605804997672980),(705,3547421),(706,3547423),(713,3350821),(714,17531416839961858464342022),(716,267426484283635801780595769380),(718,15532901661179784798246),(719,33249297417062336535273510),(720,3547433),(722,217707194990636),(723,222105241501740),(724,126035017979635242799349786),(725,213861052039244),(726,216060075294796),(729,3416373),(732,2140029502323630850052),(733,1085498367919587409),(736,3547447),(737,220458121805900),(738,222657145061452),(745,881506399244266231986032812052),(750,3547457),(753,30226466255621554296102916),(758,3023177),(759,3481929),(760,3514697),(762,229256362475570),(763,38690312250155892734410802),(764,217709342736460),(765,1837537925454839866),(766,38690090808144070703448096),(767,107598382910851808959569961),(768,126034354072493372836585513),(773,828761849185280148),(775,3514709),(777,27716730950),(779,25703465030),(781,3514711),(783,762589200042650530362150666244),(784,762589200042650530363560067078),(788,1126031863540580556),(792,1387144422915194909),(794,186923755470921),(796,107901352276055761768742960),(797,3481957),(800,1531327239748493380),(802,2941249),(803,3481959),(805,11363649242107861958661),(810,38690090808144070837764128),(814,881470134273929695327897296964),(815,3481969),(818,227057339220018),(819,4686017966014822866973),(821,66527433359380),(826,8892303531561723437192),(830,36574175475913290428973073),(831,4722911454162711871520),(832,9113718496494001496232),(833,27984953364),(834,2140020493476518051844),(835,3383679),(836,140204243140798),(838,66527433555988),(857,12102005421855090458632),(858,1085493417768157348),(862,810717205783543838),(864,864760401983094814),(894,3383639),(895,3383607),(896,421971238504781358268365899946335844483076),(897,945894393560867997993488883774),(898,17114693852),(899,6936791021115222950025),(901,75264524646615216928915640),(902,14563606600),(903,17114562748),(904,1121515067961442473),(905,11400664334043095466032),(908,140202497974445),(909,1544795152307732550),(910,2548021),(911,3416405),(912,128101158518856),(913,101709120978984),(914,101712879157288),(915,101716972797992),(916,17114693820),(917,8456142876),(918,136905372541112),(919,106115355779241),(920,1396146124410445839),(921,8892199941622327484576),(922,1085488470972506272),(923,1387138925356941332),(924,1661888742619136038),(925,132506520879292),(926,3320765255823988736044),(928,136903694680247),(929,140204444467390),(930,12953329719),(931,137453719003317),(933,8412706192896019570856),(934,140200685854862),(935,13208440776057900425257),(937,9187564042126399799464),(938,4021840617514677665836),(939,132504910004381),(940,1126029652771766292),(941,1535756613347213332),(942,306273915075067924),(943,306275014788022292),(944,2924885),(945,3837377684774584614932),(946,855785096552505513),(947,140204444549304),(948,1121531562716209321),(949,12617359453),(950,22818234436),(952,9224453026124502892716),(953,576527279736979476),(954,81921737293916),(955,70376864907284),(956,3383655),(957,140204444418232),(958,16778698909),(959,1121523865061130397),(960,136901614280758),(961,136901613240372),(962,4686017987456105111593),(963,9408965514404019552462),(964,140204243271902),(965,109960826789897),(966,1612349146718289993),(967,12685058222),(969,1031424932129874068),(970,3837251568591855321096),(971,1396149973036736550),(972,13134550210372683866153),(973,131951059410985),(974,12544848947193273139292),(976,2056318),(977,11437553318590417379366),(978,316932297389292598356305248276),(979,846777897297813668),(980,49183728006410635056475348046046183428),(981,1121499673590669445),(982,7748766889280406221359176372519006),(983,229254348963860),(984,1121499673590669476),(985,196819359965222),(986,1044961022799421613),(987,14765490302),(988,22818824341),(989,32644834507279763912294420),(990,136905708339401),(991,101167217909933),(993,14093889002893577035807),(994,115463853331053361089617967),(995,945894393560854487196217425982),(996,22818824212),(998,38690312209625145355517990),(999,186923755315220),(1000,2941269),(1001,316946806270231605805400326182),(1002,124524082295756912652320816),(1003,7121271975400449507485),(1005,118761014763680),(1006,12581165904211053658180),(1007,137455128584380),(1008,70126147029240945290018964),(1009,1148521821177831605),(1011,1612349146718314534),(1012,1612355193830686758),(1013,13208440776058102104134),(1014,131954818285649),(1015,6247229764068414440926157362839558),(1016,22952001609),(1017,4722911454162846089248),(1019,1062975420906373284),(1020,1612358493171130438),(1021,111225898343048036049813584),(1022,14093889002893576904751),(1025,1396185707433091110),(1027,106115019997238),(1028,2656412220204165152772),(1029,7261360159256144406976246099124228),(1031,66527702065188),(1032,1396220891536703526),(1033,106115154485412),(1036,990895284262568084),(1037,14093884495993535733819),(1038,13135613061535890161741),(1039,196820702371847),(1041,16779018349),(1043,30225949719762040749342724),(1044,10920940888539839766533),(1046,111225898279994892218916935),(1047,1396151622304153647),(1048,14093889002892771704891),(1049,140204243296463),(1050,140203907260589),(1053,9408965512753543831724),(1054,1148550411030290613),(1055,1490975),(1056,1612344197237891113),(1057,132506520617147),(1058,9408960999255694549160),(1059,2941239),(1060,9408965512754818834591),(1061,140204444549336),(1062,243210873760432132),(1063,972891332455694495),(1064,128453091209504457738747984),(1065,14093889002892973293630),(1066,109962438058089),(1069,1121531563320582328),(1071,468429891482976276),(1072,55530236444692),(1073,1085497268139270320),(1074,3984965149814424109076),(1075,1603343596999450660),(1076,1085489570484134048),(1077,186923352809492),(1078,306277763567206420),(1079,1148550411030347951),(1080,9408839381174497575071),(1081,1085489570752233617),(1082,27203708962205362278154244),(1083,15839273117),(1084,22885113960),(1085,140203102052525),(1087,4685927888524717457449),(1089,4501446939737518915604),(1091,999920078052122781),(1092,71335183677961894706487477),(1093,9187564043776271515829),(1095,8892393620597372231855),(1096,140203907653852),(1097,96718751587136349269319728),(1098,911162558709727164256689332265),(1102,13503584177088541343783),(1103,107603621786168744485822532),(1104,846777347407683732),(1105,6287707925961699823147182626750468),(1106,1031430430090764457),(1107,136905372393641),(1108,1837528577726980174),(1109,71335183677961894706446504),(1110,869295345544569001),(1111,886453928013438110653714071558),(1112,1121515067961434281),(1113,224853684822022),(1114,137453718986926),(1115,93090719515505519623389190),(1116,2140070035821533741060),(1117,1121531563320213673),(1118,130305551278212),(1119,136904567234744),(1120,9150612003333722054804),(1121,196269604307017),(1122,16778756253),(1123,20737392660),(1125,112163609419941),(1126,132505916637357),(1127,1612355194434920486),(1128,136904768413865),(1129,1117025213639000224),(1130,1612349146718314569),(1131,1810638),(1132,17114775793),(1133,247726568686919684),(1135,1720445434923434075),(1136,4685900878472160854060),(1137,1126031863003578541),(1140,1130504673822081193),(1142,846777347407683748),(1143,14093889002892771844158),(1144,1085498367650930889),(1145,3320765255821304053764),(1146,17114341567),(1147,1085493418237960368),(1148,1085495068914688176),(1149,70126147051754541890396281),(1151,1396149973036736553),(1153,71335183677961894102401192),(1154,576527279736995913),(1155,113945981437170503245029414),(1156,1612355193830891558),(1157,13134550210374361653293),(1158,454914144798801961),(1159,4722938507100114632774),(1160,4722938507100114632777),(1161,17113202718),(1162,1612355193830449159),(1164,7121267467952061677727),(1166,1819524072808636460),(1167,13208440776058101874726),(1169,1612380483202383942),(1171,945894393597824541485775437862),(1172,418884248603820060),(1173,14905424107008606674981),(1174,111225898279992692591681584),(1177,792320313167227023218662678549),(1184,8892375589155761586312),(1187,3320765255823787081732),(1188,8412706195644798640296),(1193,6004316231099598000573751083728900),(1195,111225861422538290866487376),(1199,1603468391300767821),(1200,1117018616569012381),(1201,2088979),(1202,3320756245873270243332),(1203,1860053722890428455),(1206,124826313813701618007859250),(1207,140202699505868),(1212,27203635175230170374225926),(1214,869295895300407456),(1215,1860040526267899954),(1216,8456241204),(1217,945862056898437423725693362270),(1218,3431445694425239535622)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s800403,get4 s800403 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s800403 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a5a03bc07f1309 0x41c13885fd03ae 0x1aa4469873b01e6 0xf34275869b0d4e) (w 0x13cc338871f0756 0x150c1f4806107be 0x150c038869f008e 0x19c438f867b0b42)) (q (w 0x19dc32f86790be2 0xf941f083e909e6 0x16c34f4047808e 0x5c03e804700b7) (w 0x1fca00ac0150046 0xddc0284047817e 0x562030c26506e2 0x254170801b0026))) (q (q (w 0x41a1813f00e3 0x19ec2d0806107ca 0x19e42f8866f0ef2 0xebc1d8835310d6) (w 0x26427986710e3e 0x134c408853a8003 0x4fc028843d0926 0x170400b83df0ef2)) (q (w 0x1ab4279866f0cf6 0x18600a80170766 0x182050c0150f0a 0x200c0e24061829a) (w 0x28e2a8880902a6 0xecc116852700a1 0x84146822103ea 0x28c4ab81570222)))) (q (q (q (w 0xd0c1a6830706aa 0x1f405086770cbe 0xc1403083e507c2 0x152c2c7895300e2) (w 0x25433787790136 0x400c813f0b82 0x19ec2d080170046 0x1a7c0a6801509e6)) (q (w 0x222010c14d0046 0x26c01083ab1052 0x1841f2813f012a 0x168401180170002) (w 0x13cc338871f0cf6 0x352000c14d002a 0x7f44bf401583fa 0x18603a884c8043))) (q (q (w 0x1a6a050c23b0d41 0x24542a840a58212 0xeba05bc5f9016b 0x13cc338871f00ea) (w 0x1af440386c08173 0xf9c1f180b6817b 0xf9405b40bd817a 0xc3405c80bd07c2)) (q (w 0x5340118017061e 0x1f433787790002 0x13cc338871f075e 0x13cc338871f0756) (w 0x2e609f8908816f 0x422d866f0ef2 0x2de0a68017016e 0x1a8c34f80a11291))))) (q (q (q (q (w 0x4208814d0046 0xec2050c0b7079a 0x46c4a340bd80ee 0x10344208915103a) (w 0x1de433882cd0e3e 0x284000845b0cde 0x53400b80b7077a 0x2de48986ac8143)) (q (w 0x14541d1839d0921 0x30e284871907fe 0x1a240ec8547004d 0x1a8441e84e90d52) (w 0x1e3a013c72b0d5a 0x2d2062c53f0372 0x8c01340b580fe 0x19ec2ee801707be))) (q (q (w 0x13cc338871f075e 0x8c34f814d0142 0x4141294027829a 0x35405a869881ab) (w 0x1044275869f0d36 0xc3c337877905ca 0xc341f285f907d2 0x1f401383e10756)) (q (w 0x13cc338871f075e 0x5c01180010142 0xe942034027829a 0x1c64274883a816b) (w 0x1a7c35686a10a12 0xdc41bb82ca81c7 0xb3438f895e81cb 0xf7c01180e281cf)))) (q (q (q (w 0x53400b8027079a 0xc343b680d481fb 0x35620889290d32 0x764151804705dd) (w 0x1a5c08388730d52 0x3541e885c5015e 0x41ef84eb0d36 0x1c7c33d85dd05ca)) (q (w 0x13cc33b865f0ce2 0xfa401383bd079a 0x150c0a6801707ca 0x8c34f80a101fa) (w 0x155c4954023829a 0x1de405c8016804f 0x13cc00080230cde 0x5e34e8001829a))) (q (q (w 0xc0417e82830e5d 0x1ab434d80a5059e 0xcba011c7270d46 0x22ca023c37106de) (w 0x230434c40a18136 0x13ac03e81ef010a 0x2be346841107be 0x7ba05cc65f0979)) (q (w 0x13ac3468063010a 0x1cba031c0af07be 0x14343b840af850e 0x1efc397818f114a) (w 0xa344be873303c2 0xbf415f872e81ab 0x18c35140fd8606 0x3fe424850e80c7)))))) (q (q (q (q (q (w 0x4063c782dd10dd 0x20d407f84db043a 0x103420e41158a12 0x4ee3f188a0824b) (w 0x1f8209ec2dd10e1 0x5a0a7c12d08d6 0x2641324153847a 0x1fbc0bc82ee82ab)) (q (w 0x9e42d341678422 0x11f42d2416984e6 0x1e3c088819b083a 0x7d40fe821d043e) (w 0x103440f85f50aa2 0x19bc3bc8671059a 0x454354816b89e6 0x5541f183c30d36))) (q (q (w 0x1f43bc83df01ca 0x1cac03f86ad0032 0x81c33783ab061a 0x13cc338871f075e) (w 0x169c0cd878e82db 0x5be23c847d0e52 0x32426180f90721 0x4840c0817f02f2)) (q (w 0x18142c7816f083a 0x15442a5855703fa 0x4206881f0bea 0xb3433d8583040e) (w 0x19dc32f866f0ef2 0xeac18680190c6a 0x19c438f83af00fe 0x12943c7417b89e6)))) (q (q (q (w 0x5f60b087070996 0x11c41d181859282 0x5ec2fa86a903ea 0x1f400b8319081a) (w 0x18d435283ab060a 0x394338871f075e 0x61e279866f0ef2 0xb2c3f4817b1139)) (q (w 0x61c04d85510ca6 0x3940aa83c3078a 0x81c395807f02da 0x6433787790d5a) (w 0x1c7c1d5830d075e 0x5b603184f30ce2 0x250418c82290fd1 0x103426d85f502fa))) (q (q (w 0xf0c34d811501fe 0xe8c072815507c6 0x151c354883508e2 0xc1418686a502da) (w 0xebc1d5863500fa 0x19c4337871f0ef2 0x1a84356850909e6 0x39600b806307be)) (q (w 0x5b623284850859 0xd243c484a90a1d 0x145c1ec84db091a 0x5ee284870f0442) (w 0x12a4215848b0691 0xb74344853b09b2 0xfac1dd817b0f1e 0x26c34d85510c5e))))) (q (q (q (q (w 0x6403e83df0132 0xc14395807f0d5a 0x394353812d0756 0x1c7c1d78207002e) (w 0x5f635084f30ce2 0x75404d80d90905 0xdbc1bb892d0976 0x1cac03f817d067a)) (q (w 0xc140b686a90a8e 0x197c1d783ab0032 0x13cc33886770e3e 0x18c35086a7025a) (w 0x3660728017040e 0x1f4450860b0189 0x20f435485470ee6 0x5c356850909d2))) (q (q (w 0xf7c06c815303fe 0xf8c0aa40c580c6 0x30403240d987ce 0x19f40ee80490bfa) (w 0x19643c83aa8093 0x3c2060c2dd0d11 0x5d416a853b037e 0x3c616e853a81cb)) (q (w 0x55634c80850d3d 0x41417882a70d35 0x9c41b0840501e6 0x142438785150c52) (w 0x414469815507b6 0x104418680d90d36 0x5541ed83df09d6 0x124c078828a82fb)))) (q (q (q (w 0x41420283850976 0x224434d86a907b6 0x1c3c28a84790132 0x17741ef817d0d4e) (w 0xeac33b865f0cf6 0x5541ed85090d42 0x19c438f83af0d5a 0x3c603180c509e6)) (q (w 0x1a9c34d830d01b1 0x1aa44698891020a 0x5541ed80f10a8e 0xf7c27586a10d5a) (w 0x19c438f83af0756 0x36603180c509e6 0x3c6387813d0515 0x3c2072c13d01c9))) (q (q (w 0xa2c46640f187b6 0x55435483db05a6 0x13cc338871f075e 0x5f6274868905b2) (w 0xf6c0c3c28b0e1d 0x42c33e86968313 0xb640c4410b81e6 0x151c3b981550d12)) (q (w 0xf7c0bec4e902fa 0x1ab406c80c500c6 0x316080870e80c7 0x151c23c88510ced) (w 0x314354851509e6 0xdbc1bb80230d36 0x439583d104ca 0x18c1de83cd07be))))))) (q (q (q (q (q (q (w 0x8e41f8509002e 0x18c1e6822501c5 0x8e34f802307be 0x3660f181eb02e9) (w 0x1542071c47102ca 0x8541d8801b012a 0x158404d81f70142 0x406338871f0cf6)) (q (w 0x7ec10982730a0d 0xec4187840d0aa2 0xaac39e41658e3e 0x17f432a81f902f2) (w 0x19ec2b08631042e 0x3d413d808509da 0x18cc45983b081eb 0xef413283eb06a6))) (q (q (w 0x18ac0808624832f 0x1c7c04d819701c2 0xb640c341018ce2 0x1a6435084e90d12) (w 0x61e03183cd07be 0x1b0401e81090d7d 0x3743a6403d8a12 0x37635f86e1059e)) (q (w 0x234c06e809f0d81 0x134c21c403d807a 0xddc01e863101bb 0x15843bc826506e2) (w 0x13ac279867b0cde 0x8c1de83cd07be 0xf6031818707a2 0x27e350809f0d45)))) (q (q (q (w 0x1a9c0b283230595 0x19bc02785610ef2 0x13cc2a3867b0ce2 0x13a43c480f50926) (w 0xf9c350809f0bf2 0x61c04283d1007a 0x18c1de83cd07be 0x264080403d8046)) (q (w 0x8c01e84f300c6 0x199420a8122809f 0xb842a585fb0b1e 0x6c13b827f012a) (w 0x21439b82130762 0x19bc2b0871f009e 0x26c0fb867b0ce2 0x4011803d09e6))) (q (q (w 0x23b2011c063077a 0xb440ba403d825a 0x1034457404f85ae 0x43414980fc80c7) (w 0x2bc48c409f8482 0x8e01186ac815f 0xb2417d81e90409 0x186043806081eb)) (q (w 0x1c12080c2d30409 0x1b433241658912 0x1e3a036c2e1082a 0x23c428b84cd036a) (w 0x13220c3c487073e 0xa243c780d9094a 0x121c28a851706be 0x192c03640d98a12))))) (q (q (q (q (w 0x1b61d882150426 0xce0a480530065 0x14e1d780bb0c11 0x5c3ba813b0d41) (w 0x1a8438c81008277 0x1a7c00b813b079a 0x5260a986a08277 0x1a5a09dc13b0d3e)) (q (w 0x3cc08385fd03ba 0x1c6438780e504e2 0x3220cbc6a907ea 0x9f40c080e501e6) (w 0x5bc2d2880f02ee 0x134428283c7105e 0x1704186816b0bf2 0x20c1d5867b0b06))) (q (q (w 0x1c7c1d7807d022a 0x3262bf84f30ce2 0x1a94064814f0d4d 0xf641a4836b063a) (w 0x155c354819707aa 0x20c18281150aa2 0x5c1d783ab00fa 0xfd427986710e3e)) (q (w 0x3140cb40c98d36 0x1cac064814f879a 0xed404d80950d3e 0xfd4279866f0dfa) (w 0x4ec4c080990d36 0x1ee408a40c98046 0x3242a386a9018a 0x13cc338871f0d3e)))) (q (q (q (w 0x260404c869b07ea 0x11c40c240c98276 0x136c1a486a50732 0x31407f83d5063a) (w 0xfd435480d9106a 0x36628483190d36 0x3cc08380490d2d 0x5ec35340498d36)) (q (w 0x1ca40908479101e 0x3943c78177024e 0xc7401f8049027a 0xf541ec834906d6) (w 0x163c06c84af032e 0x153c2a585710ace 0x1f404183050aa2 0x5c00083af0756))) (q (q (w 0x19c438f867b0aea 0x1a7c34d83f509e6 0x25434f872b029e 0x19bc37e83b50136) (w 0x26434d83f509e6 0x324011813b1302 0x1f418280d88093 0x3141e683af0756)) (q (w 0x32402485470d52 0x1bf434d83b507ea 0x19c433780990e3e 0x5c09d869f09e6) (w 0x132a024c9810046 0x2f2041c3a308e2 0xf441e7831b12f2 0x1b400d805c817b)))))) (q (q (q (q (q (w 0x1b61d883af042a 0x3263f782730b4d 0x404351829101e9 0x5c00087230d42) (w 0x2ac39782fe81b3 0x2f41d740ab850a 0x2ac34c815500da 0xed41fa80ed027a)) (q (w 0x1bf434d80a511ea 0x26404a85610e3e 0x1a8c33d86710cde 0x3640fb84f30136) (w 0x5c02482070046 0x12ec0ee839080db 0x151c25e8635105a 0x6ec35486a70926))) (q (q (w 0xd2c24784870916 0x5f41f883ed0692 0x42c35440ab88f2 0x5dc0b281990542) (w 0x169a05ec3db0e0a 0x83c10682a10b52 0x12f421081d50396 0x1a9c1df83c10a8e)) (q (w 0x121c24583d30d52 0xfc41f683490696 0xb4c0dd86890926 0x11e405583a9017a) (w 0x18ac27483db0e0a 0x1842ab85510c0e 0x21c45986a102aa 0x81c03e8075010a)))) (q (q (q (w 0x1c7c33b865f059a 0x1bf41da80310ce2 0x1b401184f30cde 0x4e421d40ab8092) (w 0xb4c0dd82390926 0x2f626981f509d2 0x169c15081cb05dd 0x10742ab85510412)) (q (w 0x1aa43538547061e 0x2f40bb8165091a 0x1c1423c84d303f2 0x84c138870e817b) (w 0x258c05e83af079a 0x15842ee86a1016e 0xc43bc82cd0cf6 0x8c33786fd076a))) (q (q (w 0x2ac1d883af079a 0x1b427986710e3e 0xfd407840238092 0x7dc3188699020a) (w 0x1a6c279867b0ac2 0x8c024806d0132 0xbc40e982a08047 0x3ea024c0f70bfa)) (q (w 0x5a4024406980d2 0x8c35640498392 0x1b618788f28047 0x1d92055c26f0f1d) (w 0x3f205bc78f009e 0x1f402d40af815e 0x2f63a280d480b7 0x16e00b824700b6))))) (q (q (q (q (w 0x10341e684790f75 0x1a9c47487470a2e 0x204c456803d0222 0x5c12386a1051a) (w 0x1b4353405b80b6 0x91c05e805a81ab 0x2ba02dc6a3002e 0x16c34f40af8212)) (q (w 0xa1c39784e280b7 0x3c19840bd8522 0x21d206cc30b0762 0x10dc48340e58616) (w 0xed434382a90a5e 0x150c276866f0dfa 0x182c05b40ed8046 0x2de34d81ff1142))) (q (q (w 0x18e353881f00c5 0x5c3508153016d 0x1aa2078c02307d2 0x1a9c09686b50ff6) (w 0xd0c186834d06aa 0x6407282e10d4a 0xcc1364019860a 0x2c02a83250082)) (q (w 0x2b405486a50692 0xd3c00680cd065e 0x236c08282970696 0xf3403b86991252) (w 0xb9428f80190756 0x19e42f886710e3e 0xf7c00b86770cbe 0x25411283e507c2)))) (q (q (q (w 0x26c1d9854309da 0x16c01183e90d36 0x1fac354400d81e2 0x11ac21486b50816) (w 0xb8418786a7025a 0xd4c07283430d4a 0x343b983b1060a 0x3c404a83b30136)) (q (w 0x19bc3bc86710e3e 0x5c02d854309da 0x3601183e507c2 0x38c46784950d51) (w 0x1e3c0cd8147028a 0x4ac00e81ed0512 0x7fc17080730116 0xd0c2f186a50d42))) (q (q (w 0xf200ec5c50b2e 0xc3c35380338156 0xecc01980628083 0x434d86a102a6) (w 0x17142cb83e90ef2 0x19bc01183e507c2 0x1f41d8877306a6 0x150c27686710e3e)) (q (w 0x14944b340338046 0x10a42058439087a 0x1a94353846b025a 0x26c17080e5061e) (w 0xd0c01980950766 0x1dcc1d8830506a6 0x19c438f800d00fa 0x150c276866f0ef2)))))))) (q (q (q (q (q (q (q (w 0xf941f0801700b6 0x1c7c06c400d8046 0xce33c85f10ce2 0x3401185431209) (w 0x1f405b405580b6 0x13b4338871f0762 0x39c0d440738a86 0x1cc15780450d4e)) (q (w 0x161435081530f26 0xc434380170cf6 0xeac33786fd076a 0x1c7c1d8807500fa) (w 0x8c2a184ed0ce2 0x62022c05b001a 0x1a1c3e185010642 0x13b433b865f0cde))) (q (q (w 0xc402c80230a86 0x19bc03a86fd076a 0x5c011854309da 0x66006804500b6) (w 0x2132020c0410d35 0x19bc37e83b50062 0x5c02086a080b3 0x150c276800d00b2)) (q (w 0x524022802300b6 0x1aa418782b28083 0x13fc067885305c2 0x1a1c02087c3055e) (w 0x19bc37e83b50062 0xd4c1e6800d09da 0x16c2a180190ee6 0x72020c0450046)))) (q (q (q (w 0x10342fa877d0a02 0x7635081ff1306 0x1a9c354812d0d69 0x2dc190801d011e) (w 0x1e435086a502a6 0x402080030126 0x5c34387790ce2 0x19bc37e83b50062)) (q (w 0x3402a830509da 0x150c00c877306a6 0x3b4022802300b6 0xe34f805b001a) (w 0x3621f802f00c1 0x55434d810500bd 0x15043358019840e 0xd3c3fd8018803b))) (q (q (w 0xec4042892906b2 0x19c433b871f0cbe 0xf7c00184eb09da 0x8c1f283e107d2) (w 0x2bc351402f879a 0x13ac00e802e8083 0x8c1f483df0006 0x101200ec065079a)) (q (w 0x12f41c9402f8732 0xb407c85270666 0x5e40c080c705de 0x39403580a70306) (w 0x85c0fd81f90246 0x160c2f8865f0c62 0x19e433b85dd0ac2 0x150c13d84ed0cf6))))) (q (q (q (q (w 0xea41f480030002 0x170c2c085ad0c06 0xf841a983430b26 0xc24185802307ca) (w 0x1563fe82ee808b 0x16608e891d11c2 0xc4202dc49b0979 0x13440fc801b00b2)) (q (w 0x15843438631042e 0x13b433d866f0bba 0xc2a1804504f6 0x16ac2f085c50752) (w 0x8c1f083e506a6 0x1a6c3918040808b 0x41a98929008a 0x8c1f283e107d2))) (q (q (w 0xb43594059803a 0xc9c03583b90802 0x207c2f1402d89d6 0xf941f08005005a) (w 0x1de40438081003a 0x13b433c85f10cde 0x5541ed8005820a 0x1042a18773040e)) (q (w 0x8c1f480590d36 0x1fea016c00307be 0xb4032c34d06aa 0x55432f83db0032) (w 0x150c27687730cee 0xf7c10384eb0082 0x8c1f4869b003a 0x1a6a016c00300b2)))) (q (q (q (w 0x81c0aa83db000a 0xb439185430ee6 0x8c1f480590002 0x64032800307be) (w 0x1dcc32f815507b6 0x1c8c27985430cee 0x42758059005a 0xfa41ef8003040e)) (q (w 0x24a2002c01d0046 0x14350401d86a6 0xd4c0228928800b 0xb601183e507c2) (w 0x322002c005002d 0x20740b38279093e 0x1344267852f019e 0x27c35187c3055e))) (q (q (w 0xc4426855705c2 0xed4040808702aa 0xb3437e86870762 0x19bc2ee85610e3e) (w 0x4276867b0ce2 0x1400182070046 0x55404f86a2808b 0x150c3358059840e)) (q (w 0x1a840018023008a 0x199c13d88b6808b 0x1194242809c80cb 0xfcc1a4406b868e) (w 0x17c3ab807387de 0x1a6c45b810504e2 0x6a415786a90d32 0xc41a983cd09d6)))))) (q (q (q (q (q (w 0x196018806480bf 0x22dc13c8595124d 0x6a402f82af055a 0x8c000881b00ca) (w 0x19ec2b083530006 0xed401886870ef2 0x14276866f0dfa 0x19604f869880bf)) (q (w 0xc8406a40758d46 0x1a6c4318093090a 0x1a9402081f108e2 0x1e612080310d52) (w 0x1eb2045c3b50d46 0xf3c04586a30482 0x1a1c02f87f100ea 0x13b433786fd0ef2))) (q (q (w 0x1141a980050046 0x1aa403586a680bf 0xf34045c30900eb 0x23e0118541060a) (w 0x18a04fc139119d 0xed42cb86190c8e 0x24c04b80790aae 0x1a6c1e78411061e)) (q (w 0x4020806500ea 0xc14351824106a6 0x150c2a0808f079a 0x14022802300be) (w 0x11ac19c40418d42 0xc341d280430d4e 0xabc02480cf0d2e 0x1a9418c830500b2)))) (q (q (q (w 0x1842a885570176 0xeac1da80311166 0x177438f86fd0d0e 0x19c43378081010e) (w 0x8c27687730cf6 0xc60018041000a 0x11e404f840d02c5 0x23ec43184930d4e)) (q (w 0xc7435284710106 0x1bf43bc863b076a 0x1641d786090c1a 0x1a8c39186a903e2) (w 0x401885430a82 0xc02080050046 0xcba002c0170d42 0xb840728343069e))) (q (q (w 0x26c18e8033012a 0x1427986790be2 0x5e01183e507c2 0x1f1439880690fe5) (w 0x9e406440318552 0xc4073804182ce 0xd6c2c58565007e 0x15442a58557069e)) (q (w 0x17741d880871252 0x1a1c338871f0aea 0x18c415485c10cde 0x7dc279867b0ac2) (w 0xf941f08099005a 0x8c04d8017012a 0x5e00280030002 0x8541a9801b11e5))))) (q (q (q (q (w 0xad4067402d8762 0x5fc17085510b4a 0x22dc10a85030036 0x2302021c3a906a6) (w 0x11603e815512c2 0x5c04a86a3005a 0x13ac1ef83e107ca 0x26c0fb82070046)) (q (w 0x19c438f867b0ac2 0x5e001800509e6 0x1ca016c3ef0691 0x38449480450696) (w 0x214050862b12da 0x7dc10384eb0762 0x1bf41da86710e3e 0x10c04c869b0cde))) (q (q (w 0xed407686a3012a 0x158404d81f7002e 0x26433786870dfa 0xc01184f30cf6) (w 0xc40204017800a 0x1a8a018c1f70552 0xd5c1a68031008a 0x3941a1803f061a)) (q (w 0x13ac1ef83e107ca 0x15842ee82070002 0x26433786870aea 0xeac011867b0b82) (w 0x162c2ab80a1010a 0x21c2a585650aa2 0x5c1d780810136 0x1427986710e3e)))) (q (q (q (w 0xda41a440018006 0xa4c1f983ef01a2 0x55402283db10ee 0xc603e869b0d46) (w 0xc201fc40d0811 0x5c1d7800101da 0x19c438f820709d6 0x1400184f30132)) (q (w 0xb841a783428003 0x17c40728033065e 0x105441340178cf2 0xec410a83530036) (w 0xf3400b80190067 0x1c7c2b0809b09d6 0xf841ef85410132 0x19c429085f507ca))) (q (q (w 0x401183b3012a 0x14279867b03ee 0xc41d740178006 0x1c7c10384eb002e) (w 0xc27980990ce2 0x8c0008543000a 0x81c01840178402 0x16940a187968033)) (q (w 0x17d401085510a46 0x84c019801b02fe 0x7dc00c83b1042a 0x26c27580170e3e) (w 0x170404c85610ce2 0x8c00085430cf6 0xc04a84f30cde 0x641d74017800a))))))) (q (q (q (q (q (q (w 0x2640008543002e 0x1427986710e3e 0x627580230006 0x1d9a001c3b70e21) (w 0x4355400588d2 0x182c16282e2802f 0x1e3c10e401983fe 0x8e0db878e8043)) (q (w 0x1ec005403189ce 0xf4093840f02ea 0x8401887ab0f62 0x64c0db82350296) (w 0x2e0ff801709ce 0x1fe2010c46911a1 0x2c34f40318fa2 0x91411e86dc8017))) (q (q (w 0x1d8a005c0010016 0x86c10e811100fa 0x1061868928807b 0x1322017c3f3005d) (w 0x1e3c28981e3094e 0x121423284268087 0x1262468174808b 0x87c3c784db0181)) (q (w 0x11bc27e405f8446 0xf7c309863680c7 0xd1423c87870836 0xb7a032c6290a2a) (w 0x88c144828d00be 0xec202fc21f09b6 0x1d8432040318062 0x3c04440698cba)))) (q (q (q (w 0xed41988635008e 0x18f437e85f10c1e 0x107c04a809b0c6e 0xc24206831d10be) (w 0x1de43fc86a8801f 0xc2418e83b10c12 0xcbc24985ba808f 0x2612039c31d11aa)) (q (w 0x1a3c31a809b11de 0x1fe432186470e3e 0x1fc18e82a9092a 0x1941fb805e80eb) (w 0x22ec35480750d5a 0x137c351869909f6 0x87c146829709b6 0x1034184807d00d2))) (q (q (w 0x193c240405f863a 0x441a884b30aae 0x2354198832f012a 0x60c3bc85ef0136) (w 0xec443286090c1a 0xc24007811100be 0x2c00b831d081a 0x1a9c352800b0d42)) (q (w 0x109c01488bc8017 0x136426d821f0852 0x3e234812d0ed2 0x20c2005c0170016) (w 0xc005402981d6 0x13943b4400b802e 0x1d1c26b84f880bf 0x125c0a1843a80eb))))) (q (q (q (q (w 0x1ee00186a480f3 0x1a7a03fc7dd0755 0x227c1d5400b8016 0x12e1cd804a8107) (w 0x2e005824b002d 0x1a7a009c0130761 0x4bc18a400b8016 0x1374212842706ba)) (q (w 0x221a044c4690a2a 0x1a443e3408f87b6 0xed430c861b0c8e 0x24e19083e5093a) (w 0x103418480230079 0xc23486a50d4e 0x1a8429e81ff09ce 0xf600086ab0496))) (q (q (w 0x2352021c3990085 0x1fa04bc7790962 0xc24206807308f2 0x18342f786090ef2) (w 0x208c432409f8c6a 0x103404f8985079a 0x25404d86990126 0x11bc35282a90612)) (q (w 0x92c45d84d70efa 0x27e12580030d4e 0x136404f812d0089 0x1514354824b1176) (w 0xf6005803d002e 0x5c237805f0d59 0x25c304405f807a 0x1941e6863500fe)))) (q (q (q (w 0x104435486ad0a12 0x1fe206831d0612 0x1a9a007c24b001d 0x92c001800f00fe) (w 0xc01e805f0d4a 0x2e00580170496 0xa3403a83fd0e65 0x92c23780630d46)) (q (w 0x1a414686a2807b 0x1a9c184804700fa 0x1a941258003001e 0x5c01e824b0006) (w 0x1a7c00589810016 0xf61db884a8017 0x145c17e848d0581 0x107a02fc109017a))) (q (q (w 0xb342fa83b1041a 0x47c3af40698e3e 0x187c156805480eb 0x158410b811d023e) (w 0x1a0c2eb868b0c22 0x72c02d40558762 0x1d8c06b860880b7 0x15840b3407f8762)) (q (w 0x133c38d40978bba 0x2861db8734813f 0x2352053c3b710d1 0x11bc03940a9892a) (w 0x2ae23484f880e7 0xcc2057c32312c9 0x17042f787010022 0x1844306827904e6)))))) (q (q (q (q (q (w 0x7dc3af83b110da 0xf8428089108023 0x26c04a801101ca 0x2de154831d0126) (w 0x85402e801b0761 0xd0a00dc5b30e3e 0x12ea02ec8b30712 0xd641a7832f0bda)) (q (w 0x22cc07283430756 0x20418e84950136 0x1c7c1f083e50016 0xebc18389288177) (w 0xf9438f80bb0762 0x17400840bb87c2 0x26c1d980e5065e 0xf8405d85eb012a))) (q (q (w 0x214a02ec00b07ca 0xeba05dc31d0c2e 0x1c7c31883b10082 0xc3403640418b66) (w 0xd0c204868a80db 0x2f6206809310a6 0x15203ac30f00e9 0x1b426984d100fe)) (q (w 0x11ec02d405583f6 0xb842a883430b4a 0x9e413985610c96 0x1b41d8886d0c22) (w 0xec400e83ae80b7 0x10432d805a803b 0x24742fb405580aa 0xc241d7811d0066)))) (q (q (q (w 0xce1d8830f0aae 0x214c05e80e70d15 0xd1c26e804480b7 0x1fe182886c80db) (w 0x1ca205ec8c70c61 0x229c35440c1891a 0x32c14c8006818f 0x142c056851900ae)) (q (w 0x41401788730692 0x1aa434c869b07b6 0x26c45983430696 0xfa41ef808500fa) (w 0x31c35083e107ca 0x1a6a003c0170016 0x24a2017c699011e 0x17a419783ab0712))) (q (q (w 0xc743bc80578c12 0x8435383090152 0x2c04280170d42 0x2b600383e107ca) (w 0xc2402b87790151 0x214056805d0766 0x15141f083e50016 0x1c340174007800e)) (q (w 0x41ef83e9000e 0x24a2003c00b010a 0x1f1c1a784330812 0x1a443d183ab065e) (w 0x170438f85ef0c8e 0x187430a86190c36 0xaa418e8093076a 0x31c35081f7000e))))) (q (q (q (q (w 0xbe0058085002e 0xf6c01783050115 0xbe00580850d32 0x41401780a10d49) (w 0x1aa434c869b07b6 0x5c06386a10132 0xed2017c00b010a 0x125418e890f013e)) (q (w 0xbc2a2800700af 0x25c459805a80bb 0x214c138809b0d26 0x135c0fb82a9118a) (w 0x11cc45884f70d42 0x17438686990d4a 0x534000802f0a8a 0x2c0428081002e))) (q (q (w 0xe2c01d4007800e 0x15941a18331065e 0x1042a582e10bd6 0x7dc072801100ea) (w 0x26c04a83b30023 0x2c0a683e507c2 0x10cc3d1402f800e 0x170434885f50a62)) (q (w 0x187430a861b0a02 0xc7404983b50022 0x1a82008c09b012a 0xee00b80c7005e) (w 0x1a840fb82a90021 0x1c005814d018e 0x1a62008c03b002e 0x1a6c08283cd017a)))) (q (q (q (w 0xf7c1f480a707fe 0xe8418b403b8746 0xcd40af8161008a 0x16e1d186750676) (w 0x185400d803f0081 0x25402d8319076a 0x1364049803b0136 0x18c27b81f70552)) (q (w 0x1c3435286a108de 0x2c00080c70d52 0x460088017000e 0x8435383090061) (w 0x1c00b831d0d42 0x9143a040318022 0x401fc70d0d42 0xc6018805d802e))) (q (q (w 0x442a2802f00ad 0x1a2c381402f8062 0xecc02a801b0c86 0xf941f0809b012a) (w 0x7dc0088545000e 0xbc01882a90016 0xcc280804080ab 0x1a2c2b0871f0036)) (q (w 0x25442980930d26 0x151400380550136 0xaa400581f70022 0x1a82003c02f0062) (w 0x13fc0414011818e 0xbe38f82cd00d2 0x1ecc16584971015 0xc24206802f0c86))))))))) (q (q (q (q (q (q (q (q (w 0x1a9a018c087063a 0xc4019c6a10042 0x115a018c011029a 0x219401785eb0c86) (w 0xcc020c309081a 0x2c18e80110062 0x1e1a018c05d002e 0x552019c7890952)) (q (w 0x124c3c440558312 0x190c1da88d507be 0x1034184802f0c2a 0x1a6a02ec31d09ca) (w 0x81c04c8055051e 0x13dc23986a480c7 0x9ec03f40698e1a 0x12340948699085a))) (q (q (w 0xfd4287818908d2 0x26434d86a7051e 0x1394034805d00c6 0x18e0fb80010d5a) (w 0x17ac321847900e5 0x1c031801680e7 0x1a9a003c00b0062 0x1a8401080590082)) (q (w 0x401f8011063a 0x1034184802e8023 0x46008800a802f 0x1c9438687110d49) (w 0x2192010c4eb029a 0xc2400b804700e6 0x17c2a6402f881a 0xbc35380ab09ae)))) (q (q (q (w 0xbe005820702aa 0x2314181850d0e5d 0x1a9a018c293021a 0xbc356800500ba) (w 0x53439286a30062 0x2c008802109d6 0x2e3bc84d4800b 0x4642a982150b62)) (q (w 0x45c046401183ee 0x135442380a28043 0x46443f855302b2 0x1c82017c13f03ee) (w 0xbc39040318022 0xc404380810136 0x13ac38684fd0d3a 0x19c1da4031800a))) (q (q (w 0x10637f86fd0ef2 0x11e17e81b3031d 0xebc13883cd0606 0x11c08140598426) (w 0x1a6c34c829307b6 0x16c43048059010a 0x1a7404c80a50082 0x7dc0028031063a)) (q (w 0x464184875c8063 0x17e14988c480bb 0x842031c75b075d 0x23fc15880210a5a) (w 0x7dc2e085a10ac2 0x1c84386877e80cf 0x2040aa802f0526 0x26c10384eb010e))))) (q (q (q (q (w 0x28c3078012805f 0x8540ab81590b6e 0x166c47f82b10042 0x4fc0fb801b0b7a) (w 0x26c01780950022 0x125424286a88023 0x19c324843f10ee 0x21c0aa854b0b92)) (q (w 0x25404d8207010a 0x18dc3cc86a7027e 0xdea009c31d0082 0x10a41a480a509ea) (w 0x146424584dd0a16 0x4441e683050fee 0x8541d783b104e2 0x1e6435380130426))) (q (q (w 0x2642d886090c6e 0x1c94008831d0082 0x1a8c0fb84eb0062 0xf6c02387d68023) (w 0x81c0aa8293021a 0x217a009c6a10486 0xf843aa40218232 0x12fc089830707ca)) (q (w 0x198c0ae83b1076a 0x17c42d0871f0dfa 0xccc2f985eb0bd2 0x1aa43cd87ed092a) (w 0x1e2c01086a710b6 0x1c341db810f063a 0x139c12184fb0026 0x4e275869d0d42)))) (q (q (q (w 0x1c7c32380dd00b1 0x187430a86190ac2 0x440028012805f 0x168400540118d46) (w 0x46420e863f0c6e 0x552005c1f7081a 0x4e284820700be 0x22e43ef819b0955)) (q (w 0x44c08b82710702 0x14dc34482570d4e 0x2541b182150426 0x17042b088f511fe) (w 0x1242018c1f70a12 0xbe41b284670fb6 0x145442582f70522 0xebc1e6870d0e1e))) (q (q (w 0x90c35080310c22 0x1a94272850909d6 0x166386877a808f 0xed2023c4eb008e) (w 0xf7c018831d0c3a 0x1a9c43d82c30d12 0x90c35081f700ba 0xc602384e509d6)) (q (w 0xf7c1fc802f0769 0xb0c29b86890926 0xc7401086a710f6 0x4c02380310ef6) (w 0x1a74356850909ca 0x17fa008c011000a 0x1c3c23c83cd1186 0x52009c3090e52)))))) (q (q (q (q (q (w 0xe0434440158dfe 0x1a8a017c5090a6e 0x1c3427d40118022 0x11e12484eb0063) (w 0x11c340870d0845 0x13ac34f8249051a 0x1d2a023c011000a 0x176146817107fa)) (q (w 0x25f417e87bf0581 0x17e146869b014a 0x4e4350829d0461 0x1a4421f80510f8e) (w 0xed430c861b0c8e 0x125418e805f07d2 0x13ec02e885b0d52 0x17a028c2490d3a))) (q (q (w 0x14427386a10132 0x11c0f7869f0492 0x163518011000a 0x4d2008c4d30ec5) (w 0x1f7c21284270522 0x18ec2e94047890a 0x146308860d0ac2 0x1ef202ec561042d)) (q (w 0xf34029405f88ce 0x1e3c060850e80a7 0xec2033c68905ba 0x11543924073882e) (w 0x13e427b84eb0e1a 0x13f203ac0050882 0x111c224870d0e4a 0x1fe002844109d6)))) (q (q (q (w 0x1a9c22780470d51 0x13ac124824d0e4a 0x11e26c84d70882 0xc9c226870b0d51) (w 0x1a9c02384fd0e1a 0x1422084eb00fe 0x1b5a002c07509b2 0x1a8a023c6db0e5a)) (q (w 0x231c3254005800a 0x21c1878011010e 0xd241cb84cc8023 0x109428581e70626) (w 0x12143ef884309ba 0x157c32384d480eb 0x1fe0fb81190b7e 0x1a9a002c0050d55))) (q (q (w 0x110435286a900ea 0x422584450002 0x1cbc47c4075800a 0x1a9434e86a90d4e) (w 0x1d414380010882 0x4222844b08a6 0x13743ce4075800a 0x121439d87df079a)) (q (w 0x4e22a80128107 0x1d400284510001 0xebc3b585d2800b 0x1d62d9871f059a) (w 0x2045c3a311ed 0x1174010408d888a 0x1600286a2812f 0x13140dd800b0dc5))))) (q (q (q (q (w 0x1bd439484790912 0x27e220846d0de6 0x13da050c3b70de9 0x29627380a38e1a) (w 0xb9437a824f0e59 0x29c1278766814f 0x14172809f014a 0x1b7c236803c813f)) (q (w 0x1a9201ec09f0dae 0x296052809f88da 0x29e154807f11fd 0x29c37140a98d42) (w 0x93c27c40a78de6 0x18c438e88fe8157 0x1b940e781f70552 0x2ac26b85190152))) (q (q (w 0xb9405280a708da 0x1ef201ec03d000a 0x11a053c46d09ce 0x11e36b80a7049e) (w 0x12bc00282e5007a 0x29e2248124807b 0x1d642da84790c76 0x131a056c119042e)) (q (w 0x157c0ab40bd894e 0x84445185b5039a 0x4fc03f80870136 0x135c37480ad03ee) (w 0x46400284f71096 0x139437c80a10892 0x27c00282e50156 0x2a4002407f84e2)))) (q (q (q (w 0xf4052807f0d4e 0x12bc00282e5008e 0x22ac3ef403d8d56 0x118424284d709b2) (w 0xf423080a3008f 0x240c0c58426807b 0xf601e86aa80ff 0x13dc04fc4e7049d)) (q (w 0x14172872d076e 0xf436786c908da 0x1ab406f8154807b 0x25c46c86f88143) (w 0x182050c4e70142 0x185402683b507d2 0xc2418e80170bd6 0x1a9c112845d0042))) (q (q (w 0xd3c1c940618142 0xcc419780e10072 0x181c315831d07ae 0xe62f5804d1166) (w 0x841848601010a 0x1a9c13884af08ba 0x2a4356404d80c2 0x4e02680050026)) (q (w 0x4c13886010071 0x11740108309010a 0x2362009c03d095e 0x4c353402189ca) (w 0x3a446540138d3e 0x1f7c26e8425084e 0x1ba01cc461090a 0x9400f83490706))))))) (q (q (q (q (q (q (w 0x7cc088842d062a 0x131c2668759031a 0xfec1fe815502e6 0xb941ec83d507b6) (w 0x118427b8485000a 0x1d4c01c8511008e 0x8943c1401f864e 0x13e400f824f09f2)) (q (w 0xb940098461008e 0x1aac34e803d000a 0x7e3d486fa8027 0x7c3948479014d) (w 0x168408c821704e6 0x1584101860d0c76 0x4200fc3af0c22 0x18c0fd801f0892))) (q (q (w 0x9c402e401f8232 0x4641d7801f0c22 0x11e432d84bc803f 0x9622c851d00ea) (w 0x7ec3fc88df015d 0x16c444187790d0e 0x9c4056821709fe 0x1d8c187830d004a)) (q (w 0x76408c840d092a 0x96002854508b2 0x23c42787db0059 0x12ac2b1402d820a) (w 0x9c43d080ac807b 0x1400f83cd0f6e 0x11f43d4401f8d4e 0x1440fd81f90b42)))) (q (q (q (w 0xebc03180110c22 0x92008c4590232 0x143548011079a 0x46009801f0d4e) (w 0xb6410881f505d1 0x18fc09c86a10ac2 0x1034433800b0b32 0x1aa413881d908b2)) (q (w 0x11e400281190f6e 0x15439085090a2a 0x1c3400986ad1096 0x219a005c3db0022) (w 0x7e4014401f8c72 0x1454342891d09fe 0x155c00f847908fa 0x103424a859f0282))) (q (q (w 0x1aa40ec84590a8a 0xf6c00586a70232 0x20404380050026 0x2e00881550022) (w 0x461ca83f307fd 0x175a005c00b0d39 0x1434024401f8d06 0x122c1ee8514804b)) (q (w 0x13dc04f84fc8053 0x1a9400282e508ce 0x1d52005c00b0e1a 0x225425e804786a2) (w 0x46c01381568093 0x1a7a013c09b00f2 0x9428e400b8016 0xd2012c28b0a32))))) (q (q (q (q (w 0x5040ad40358b42 0x66c1388621006e 0xebc1e680250a32 0x16842b0871f0406) (w 0xc741da861d0c2a 0x142400281d908be 0x1d0c0de8188806f 0x1a9c01b83df0f12)) (q (w 0xde04b84e50d52 0x22d201ec02f0079 0x139401e850900a6 0x5cc029870e807b) (w 0xf600282e5007a 0x1e3426986310d31 0x184430485610ef2 0x99c14d404d875e))) (q (q (w 0x146284870f11c6 0xd1402883cd0099 0x1e243a187870926 0x1aa422f803d07be) (w 0x142400282e5006e 0xbc4b7403789ca 0x20fa017c4e50e86 0x1a9c014802f05a6)) (q (w 0xa643f88615002e 0xca00bc509118a 0xa3c34d801707be 0x1424354805508be) (w 0xdc0aa803709ca 0x12200bc69d0d5a 0x18342b0865f0406 0x74014c1d90c22)))) (q (q (q (w 0x125402b83e507c2 0x14354845f0a8a 0x8e200ec0b3012e 0x196413487791246) (w 0x11e424684bd02ea 0xbe28a8519116a 0x123428e81910855 0xbc26e850d02ea)) (q (w 0x12f409c8738805f 0x147426f84790472 0xbc0b982d70a32 0x1a841d884e7060a) (w 0xf3434d80b70052 0x1341f483e507c2 0x151418e849500ae 0xb94354845f03b2))) (q (q (w 0x743538097000a 0x3200ec017012e 0x225432c87790082 0x1a6c0828405070a) (w 0x125402b83df07d2 0x117c2a283db063a 0x7400286a902aa 0x1f52006c69d002e)) (q (w 0x5e1c383790932 0x4c005800d0d3d 0x361ed80248017 0x7dc15487130425) (w 0x7627580688027 0x15a014c4610e15 0xc24486402f889a 0xde238805a8067)))))) (q (q (q (q (q (w 0x1e9c098804f0465 0xf60ff84e7047e 0x21143f180c105a5 0x7fc273823f0466) (w 0x12600586ad0083 0xa642d84d90051 0x113c22480210ded 0x18ec04a80268043)) (q (w 0x18342d08779002a 0x103409f86110c12 0x30c1fa854c804f 0x76401383af079a) (w 0x1a9c010846d0d52 0x1a94386805f1096 0x16427280050f02 0x8600586ad0d3a))) (q (q (w 0x19a026c1370f9d 0x13e04c869b07ea 0x1a8409f804d0d4e 0x8434e86ad09ca) (w 0xf2010c00b0092 0x139c01840238046 0x1f7a018c00b047e 0x2e201ec4851112)) (q (w 0x12621385db08f2 0x1461f783d507fd 0x46c485849f0b71 0x5431d82ed0fce) (w 0x18340eb85dd0ef2 0xebc34b86110c12 0x213c1e680f3020e 0x1a6c02883490022)))) (q (q (q (w 0x103409f8099012a 0x1415484490136 0x13dc1d184d7030e 0x1a8423686a70e1a) (w 0x5600580210062 0x11b400a870d1115 0x1c445440158016 0x1f4c1d783b10b42)) (q (w 0x24c04d80270c92 0x15143a784950f9a 0x4fc206844903b2 0x1415486a70d52) (w 0x11e41e6857c80a7 0xbba02ac5170a32 0x12613882190092 0x13f426b84d900aa))) (q (q (w 0x151424a870d09ee 0xaa4354844f03b2 0x540298467000a 0x2c01080310d42) (w 0x13200ac69d0d4a 0x1e52018c86102a2 0x1a9c1848031063a 0x1a6a018c3270052)) (q (w 0x11d401783e90046 0x110401886a90a8a 0xc9c00284e70a7a 0x8e35082070f06) (w 0x197c25e80470981 0x9f405f83ad0c1a 0x7e00f82ef05e6 0x196400f80db0759))))) (q (q (q (q (w 0x190c3bc80e50e3e 0x125421f83e1012a 0x4fc18e809b0176 0x1a9c09f804c803f) (w 0x1ebc321402f8046 0xc141a3843d079a 0xc7422a84dd0816 0x864213842d027e)) (q (w 0xa423084850072 0xc60118327005e 0x7642a28017003d 0x104415486a908be) (w 0x140118031005e 0x2c01080150d3a 0x1a00bc03f002b 0x139400e401f8882))) (q (q (w 0x852010c0150d5a 0x158438f801b00e6 0x6a011c61d0c2a 0x1e5c35485bd0886) (w 0xed418c842f006e 0x1c35280950046 0x6e00281f70136 0x77407980b50d2d)) (q (w 0x151413d80130f4a 0xec04786a90d32 0x7426c801b07be 0x26415486a50d36) (w 0x1c3427e800503ee 0x8400b8005003e 0x13f2009c69f002a 0x7c009824b0e1a)))) (q (q (q (w 0x2242009c015000a 0x133200bc83311ae 0x1a8200dc08903c6 0x76002801f11a2) (w 0xc1430787c900d5 0x9c4109886d0b6e 0x1a9c35481f70072 0x111c22683270d3e)) (q (w 0x54009801d000e 0x111c003401d800a 0x3e00786a7000a 0x540098327003a) (w 0x129c28984c68027 0xe8c02883490022 0x4e00986aa8023 0xf34182809d0a35))) (q (q (w 0x5d426e87b4802b 0x6d43c788430fbe 0xfd4062401d898e 0x7600e808a803f) (w 0xeac01583cd1031 0xbca010c305062e 0x4fc48f40239266 0x8fc00c402b863a)) (q (w 0x4c03e801989ce 0x654004402f8016 0x2c428e88190a1a 0x261ed877d052e) (w 0x1662017c02f0d41 0x88428b811108f2 0x1e3a018c4db09ae 0x1a5c0eb80310022)))))))) (q (q (q (q (w 0x1441a4884f020e 0x13dc26b81870746 0x1914011401188da 0x1aa42a281d90e9e) (w 0x1c3404c869b0022 0x24c03b80330d4a 0x1124206813f0136 0xaa434e86a70d32)) (q (w 0x1f4004802f0d5a 0x2600580050026 0x4603e80190d41 0xfcc069804b0809) (w 0xd2404c869b020a 0x147409881330916 0xf6c14b80b11032 0x17642ce82208033))) (q (q (w 0x113c24a80230092 0xf4354854503b2 0x135c26c84db027e 0x1a9439088bf00be) (w 0xbe154841100fa 0xf641fd80bd0691 0x137427b834707aa 0x1e3c10c842709b2)) (q (w 0x121401c84610052 0x17543bc802a8053 0x15140ec845f0046 0xbc19380290d52) (w 0x1ab434e82a90d32 0x4c03e80110032 0x26004800b000a 0x24419b80350c91)))) (q (q (q (w 0xdfc1be83450042 0x1e243c3878f0926 0x139428483f5051e 0xedc425846d0882) (w 0x764013854d027e 0x110423686a70d52 0x1403e83b71096 0x19400f869a8023)) (q (w 0x103418e83cd0132 0x1a9c22e80330612 0x211435080110d4a 0x1a82008c5090d3a) (w 0x1042728011009e 0x1aac009800b0012 0xedc016854c8013 0x111c352400b82aa))) (w 0x110446886a10016 0x4c0048005000e 0x23 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,991336),(1,136902688047273),(2,64),(3,11342250049),(4,1376376),(5,1121506820213891093),(6,15369355421),(7,1121506270526120009),(8,136901278236773),(9,983060),(10,8707908163811156926533),(11,140204243296485),(13,5050916749743385166813963857813673),(14,72846488539945220276035765),(18,125908846755997),(33,8892326052857791291561),(34,1085493419445657764),(54,1085493419043004580),(61,136901547073608),(63,71335183677961894102442152),(65,1531356380028248252),(69,132506520723632),(70,991333),(170,12080873493),(182,1085493417432391844),(688,3547445),(750,3547457),(831,4722911454162711871520),(911,3416405),(940,1126029652771766292),(955,70376864907284),(967,12685058222),(1007,137455128584380),(1066,109962438058089),(1095,8892393620597372231855),(1096,140203907653852),(1097,96718751587136349269319728),(1128,136904768413865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s800403 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0x1aa200cc4850035 0x1a9c0068019089a 0x1a8400586a50022 0xf6c003844111a2) (w 0x4c0aa8009000a 0x1c125807a800f 0xc007400b8012 0x2c00480070496)) (q (w 0x111436540038d56 0x541d7400788a6 0x1c7c00084410eee 0x2600184f10ce2) (w 0x2e22584530d99 0x1e00180070001 0x72006c4530da1 0x1c24288550746))) (q (q (w 0xb9412a80010882 0x2c00184eb000a 0xd22007c0030002 0x131c1ea83d90946) (w 0x215400683a31122 0xc00084850882 0x3bc35f400d800e 0xabc079826b0466)) (q (w 0x13840ba8381053a 0xbbc33f889309b2 0x6340da84ad0706 0x22c26381c100fe) (w 0x121422088550746 0x13c433d85dd0a3e 0x22a008c2710a86 0x1e3c42a83a3111e)))) (q (q (q (w 0x19c438f80830022 0x1214006854309e2 0x40028441000e 0x4005800f0006) (w 0x23400140078006 0x4440b6400b8d4e 0xec41388305042e 0x158424280070012)) (q (w 0x13c4338871f0cf6 0x136400b40098006 0x14243ac8111008a 0x22441ed8155090a) (w 0x3600580070d5a 0xf6c01281e30115 0x21422886990d4a 0x1400685430012))) (q (w 0x2c00380030002 0x10c1a440058d3e 0xf541ec84dd0fbe 0x2c096806d008a) (w 0x112c3548007000a 0x30002 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h11 h12 h28 h42 h43 h44 h51 h58 h59 h62 h76 h112 h122 h128
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u48 := (R u112 Z2435 112)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u126 := (R (R (R Z3938 u12 12) u62 62) u76 76)
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s800403 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z1268 121),(R u112 Z2483 112),Z3680⟩,⟨(R u42 Z469 42),(R Z1524 u62 62),(R (R Z2777 u53 53) u62 62),Z3871⟩,⟨(R (R Z803 u12 12) u48 48),(R Z1657 u128 128),(R u57 Z3117 57),(R (R Z803 u12 12) u48 48)⟩,⟨(R u21 Z1082 21),(R u101 Z1998 101),Z3446,(R u21 Z1082 21)⟩⟩,⟨⟨(R u65 Z66 65),(R Z1339 u122 122),(R Z2567 u58 58),Z3735⟩,⟨Z622,Z1556,(R Z2830 u53 53),(R (R Z3924 u12 12) u76 76)⟩,⟨(R Z904 u17 17),(R u51 (R u43 Z1782 43) 51),Z3214,(R Z904 u17 17)⟩,⟨(R u21 Z1132 21),(R u112 Z2051 112),Z3515,(R u21 Z1132 21)⟩⟩,⟨⟨Z177,Z1425,Z2647,Z3784⟩,⟨Z688,Z1582,Z2884,Z3966⟩,⟨(R u51 Z946 51),(R u37 Z1879 37),Z3269,(R u51 Z946 51)⟩,⟨Z1182,(R u37 Z2285 37),Z3579,Z1182⟩⟩,⟨⟨Z370,(R u21 Z1462 21),Z2684,Z3830⟩,⟨(R u11 Z736 11),Z1601,(R u121 Z2943 121),Z4050⟩,⟨Z1032,(R u101 Z1934 101),Z3339,Z1032⟩,⟨Z1213,(R u43 Z2394 43),Z3632,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1293,(R (R u112 Z2487 112) u128 128),Z3707⟩,⟨(R Z480 u12 12),(R u126 Z1533 126),(R u126 Z2794 126),Z3881⟩,⟨(R u112 Z813 112),(R u42 Z1726 42),(R u126 (R u121 Z3132 121) 126),(R u112 Z813 112)⟩,⟨Z1102,Z2023,Z3470,Z1102⟩⟩,⟨⟨(R u65 Z70 65),(R u11 Z1355 11),(R Z2591 u122 122),Z3747⟩,⟨Z645,Z1560,Z2852,(R (R Z3936 u12 12) u76 76)⟩,⟨Z922,Z1819,(R Z3232 u59 59),Z922⟩,⟨(R u21 Z1142 21),(R u42 Z2135 42),Z3528,(R u21 Z1142 21)⟩⟩,⟨⟨(R Z272 u5 5),Z1433,(R u51 Z2651 51),Z3792⟩,⟨Z695,Z1586,(R Z2909 u128 128),Z4022⟩,⟨Z968,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z3288 u48 48) u62 62),Z968⟩,⟨Z1190,(R Z2299 u41 41),Z3598,Z1190⟩⟩,⟨⟨Z376,(R u85 Z1478 85),Z2688,Z3837⟩,⟨Z754,Z1620,(R u121 Z3038 121),Z4064⟩,⟨(R u21 Z1046 21),(R u101 Z1941 101),Z3359,(R u21 Z1046 21)⟩,⟨Z1219,(R u43 Z2401 43),Z3652,Z1219⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1310 u28 28) u58 58),Z2541,Z3715⟩,⟨(R (R Z511 u76 76) u106 106),(R u126 Z1541 126),(R Z2802 u117 117),Z3885⟩,⟨Z883,(R Z1735 u33 33),(R u126 Z3194 126),Z883⟩,⟨(R u85 Z1107 85),(R Z2033 u48 48),Z3495,(R u85 Z1107 85)⟩⟩,⟨⟨(R u11 (R u1 Z103 1) 11),Z1389,(R u51 Z2606 51),Z3756⟩,⟨(R Z670 u69 69),Z1566,Z2861,Z3945⟩,⟨Z927,(R Z1842 u44 44),(R Z3237 u59 59),Z927⟩,⟨(R u85 Z1156 85),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3563,(R u85 Z1156 85)⟩⟩,⟨⟨(R Z326 u5 5),(R Z1444 u76 76),(R u51 Z2655 51),Z3817⟩,⟨Z722,Z1591,(R u57 Z2925 57),Z4033⟩,⟨Z992,(R u37 Z1908 37),Z3321,Z992⟩,⟨Z1195,(R u42 Z2347 42),Z3611,Z1195⟩⟩,⟨⟨Z405,Z1500,Z2692,Z3859⟩,⟨(R Z775 u75 75),(R Z1629 u28 28),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59),Z4078⟩,⟨(R u85 Z1062 85),(R u37 Z1969 37),Z3385,(R u85 Z1062 85)⟩,⟨Z1226,(R u112 Z2416 112),Z3658,Z1226⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1325,Z2560,Z3721⟩,⟨(R u43 (R u11 Z531 11) 43),(R u126 Z1546 126),Z2814,(R (R Z3918 u12 12) u76 76)⟩,⟨Z898,Z1765,(R (R u126 (R Z3207 u122 122) 126) u128 128),Z898⟩,⟨(R u85 Z1112 85),(R u112 Z2045 112),Z3508,(R u85 Z1112 85)⟩⟩,⟨⟨Z160,(R Z1393 u75 75),(R (R u51 Z2615 51) u59 59),Z3776⟩,⟨Z681,Z1574,Z2874,Z3957⟩,⟨Z936,Z1867,(R Z3260 u128 128),Z936⟩,⟨(R u85 Z1168 85),(R (R (R Z2273 u76 76) u106 106) u107 107),Z3570,(R u85 Z1168 85)⟩⟩,⟨⟨Z354,(R u21 Z1452 21),Z2660,Z3826⟩,⟨(R u11 Z730 11),Z1597,(R u121 Z2936 121),Z4042⟩,⟨(R Z1013 u28 28),(R u37 Z1913 37),Z3326,(R Z1013 u28 28)⟩,⟨Z1200,(R u126 (R u112 Z2369 112) 126),Z3616,Z1200⟩⟩,⟨⟨(R u11 (R u1 Z420 1) 11),Z1511,Z2753,Z3863⟩,⟨Z791,Z1644,(R (R Z3100 u122 122) u128 128),Z4147⟩,⟨(R u21 Z1077 21),Z1983,Z3424,(R u21 Z1077 21)⟩,⟨(R u57 Z1242 57),(R u112 Z2468 112),Z3665,(R u57 Z1242 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z1271 121),(R (R u112 Z2484 112) u128 128),Z3690⟩,⟨(R u42 Z477 42),Z1527,(R (R Z2778 u53 53) u62 62),Z3872⟩,⟨Z806,(R Z1658 u128 128),(R u57 Z3118 57),Z806⟩,⟨(R u21 Z1083 21),(R u101 Z2000 101),Z3458,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1340 u122 122),Z2580,Z3742⟩,⟨Z634,Z1557,Z2840,(R (R Z3925 u12 12) u76 76)⟩,⟨(R Z906 u17 17),(R u51 (R u43 Z1785 43) 51),Z3215,(R Z906 u17 17)⟩,⟨(R u21 Z1133 21),(R u112 Z2054 112),Z3517,(R u21 Z1133 21)⟩⟩,⟨⟨Z186,Z1427,(R u51 Z2648 51),Z3786⟩,⟨Z689,Z1583,Z2885,Z3973⟩,⟨(R u51 Z954 51),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3271,(R u51 Z954 51)⟩,⟨Z1187,(R u37 Z2290 37),Z3589,Z1187⟩⟩,⟨⟨Z371,(R u21 Z1467 21),Z2685,Z3831⟩,⟨(R u11 Z741 11),Z1603,(R (R u121 Z2945 121) u122 122),Z4053⟩,⟨Z1037,(R u101 Z1936 101),Z3341,Z1037⟩,⟨Z1215,(R u43 Z2395 43),Z3635,Z1215⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1294,Z2488,Z3708⟩,⟨(R (R Z507 u76 76) u106 106),(R u126 Z1536 126),(R u126 Z2796 126),Z3882⟩,⟨(R u112 Z818 112),(R u42 Z1727 42),(R u126 (R u121 Z3137 121) 126),(R u112 Z818 112)⟩,⟨(R u85 Z1103 85),Z2024,Z3471,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u11 Z1358 11),(R Z2592 u122 122),Z3749⟩,⟨Z647,Z1561,(R (R Z2855 u115 115) u117 117),(R (R Z3937 u12 12) u76 76)⟩,⟨Z923,Z1822,(R Z3233 u59 59),Z923⟩,⟨(R u21 Z1143 21),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3534,(R u21 Z1143 21)⟩⟩,⟨⟨(R Z296 u69 69),Z1435,(R u51 Z2652 51),Z3810⟩,⟨Z719,Z1587,(R Z2910 u128 128),Z4026⟩,⟨Z970,Z1905,Z3317,Z970⟩,⟨Z1191,(R u101 Z2304 101),Z3601,Z1191⟩⟩,⟨⟨Z377,(R u85 Z1481 85),Z2689,Z3841⟩,⟨(R Z772 u75 75),Z1621,Z3052,Z4067⟩,⟨(R u21 Z1050 21),Z1958,Z3372,(R u21 Z1050 21)⟩,⟨Z1221,(R Z2406 u48 48),Z3653,Z1221⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1311 u28 28) u58 58),Z2548,Z3716⟩,⟨(R u43 (R u11 Z525 11) 43),(R u126 Z1542 126),Z2806,Z3886⟩,⟨Z894,Z1750,(R u126 Z3204 126),Z894⟩,⟨(R u85 Z1108 85),(R Z2035 u48 48),Z3496,(R u85 Z1108 85)⟩⟩,⟨⟨(R Z139 u75 75),(R Z1390 u75 75),(R u51 Z2607 51),Z3757⟩,⟨Z671,Z1569,Z2862,Z3946⟩,⟨Z929,(R Z1843 u44 44),Z3257,Z929⟩,⟨(R u85 Z1157 85),(R u43 (R u11 Z2188 11) 43),Z3564,(R u85 Z1157 85)⟩⟩,⟨⟨Z343,(R Z1445 u76 76),(R u51 Z2656 51),Z3821⟩,⟨Z723,Z1592,(R u57 Z2927 57),Z4034⟩,⟨Z995,(R u37 Z1910 37),Z3322,Z995⟩,⟨Z1196,(R (R Z2353 u48 48) u62 62),Z3613,Z1196⟩⟩,⟨⟨Z406,Z1501,Z2693,Z3860⟩,⟨Z777,(R Z1631 u28 28),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4106⟩,⟨(R u85 Z1066 85),(R u37 Z1970 37),Z3388,(R u85 Z1066 85)⟩,⟨Z1229,(R u112 Z2417 112),Z3660,Z1229⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1336 u122 122),(R Z2562 u58 58),Z3722⟩,⟨(R u43 (R u11 Z532 11) 43),Z1547,Z2815,(R (R Z3919 u12 12) u76 76)⟩,⟨Z899,(R u43 Z1770 43),(R u126 (R Z3209 u122 122) 126),Z899⟩,⟨Z1129,(R u112 Z2046 112),Z3509,Z1129⟩⟩,⟨⟨(R Z162 u12 12),Z1421,(R (R u51 Z2616 51) u59 59),Z3780⟩,⟨Z683,Z1575,Z2880,Z3960⟩,⟨Z941,Z1869,(R Z3261 u128 128),Z941⟩,⟨(R u85 Z1169 85),Z2276,Z3572,(R u85 Z1169 85)⟩⟩,⟨⟨Z359,(R u21 Z1455 21),Z2662,Z3827⟩,⟨(R u11 Z731 11),Z1598,(R u121 Z2938 121),Z4046⟩,⟨(R Z1014 u28 28),(R u37 Z1914 37),Z3327,(R Z1014 u28 28)⟩,⟨Z1201,(R u126 (R u112 Z2371 112) 126),Z3617,Z1201⟩⟩,⟨⟨(R u65 Z441 65),Z1512,Z2765,Z3864⟩,⟨(R (R Z799 u12 12) u48 48),(R Z1654 u128 128),(R (R Z3101 u122 122) u128 128),Z4164⟩,⟨(R u21 Z1078 21),(R u101 Z1986 101),Z3427,(R u21 Z1078 21)⟩,⟨(R u57 Z1245 57),(R u112 Z2472 112),Z3666,(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u121 Z1274 121),(R (R u112 Z2485 112) u128 128),Z3691⟩,⟨(R u42 Z478 42),Z1529,(R u126 Z2790 126),Z3875⟩,⟨(R u112 Z807 112),Z1712,(R u57 Z3124 57),(R u112 Z807 112)⟩,⟨(R u21 Z1084 21),Z2011,Z3467,(R u21 Z1084 21)⟩⟩,⟨⟨(R u65 Z68 65),Z1341,(R Z2588 u122 122),Z3745⟩,⟨(R Z643 u5 5),Z1558,Z2841,(R (R Z3928 u12 12) u76 76)⟩,⟨(R Z908 u17 17),Z1798,Z3225,(R Z908 u17 17)⟩,⟨(R u21 Z1140 21),(R u112 Z2055 112),Z3521,(R u21 Z1140 21)⟩⟩,⟨⟨Z261,Z1429,(R u51 Z2649 51),Z3787⟩,⟨Z690,Z1584,Z2886,Z3977⟩,⟨(R Z957 u17 17),(R u101 Z1889 101),Z3273,(R Z957 u17 17)⟩,⟨Z1188,(R u37 Z2291 37),Z3591,Z1188⟩⟩,⟨⟨Z374,Z1470,Z2686,Z3833⟩,⟨(R u11 Z743 11),Z1606,(R u121 Z3026 121),Z4057⟩,⟨Z1038,(R u101 Z1937 101),Z3351,Z1038⟩,⟨Z1216,(R u43 Z2399 43),Z3639,Z1216⟩⟩⟩,⟨⟨⟨Z35,Z1296,(R u57 (R u51 Z2490 51) 57),Z3712⟩,⟨(R (R Z508 u76 76) u106 106),(R u126 Z1539 126),(R u126 Z2797 126),Z3883⟩,⟨(R u112 Z819 112),(R u42 Z1729 42),(R u126 (R u121 Z3138 121) 126),(R u112 Z819 112)⟩,⟨(R u85 Z1104 85),Z2030,Z3475,(R u85 Z1104 85)⟩⟩,⟨⟨(R u11 (R u1 Z90 1) 11),(R (R Z1363 u28 28) u59 59),(R Z2593 u122 122),Z3752⟩,⟨Z648,Z1562,(R (R Z2858 u115 115) u117 117),(R (R Z3939 u12 12) u76 76)⟩,⟨Z924,Z1831,(R Z3234 u59 59),Z924⟩,⟨(R u21 Z1144 21),(R (R u42 (R Z2139 u41 41) 42) u44 44),Z3543,(R u21 Z1144 21)⟩⟩,⟨⟨Z308,Z1438,(R u51 Z2653 51),Z3813⟩,⟨Z720,Z1588,(R Z2911 u128 128),Z4030⟩,⟨Z989,(R u37 Z1906 37),Z3318,Z989⟩,⟨Z1193,Z2329,Z3609,Z1193⟩⟩,⟨⟨Z379,(R u85 Z1487 85),Z2690,Z3854⟩,⟨(R Z773 u75 75),(R Z1627 u28 28),(R (R (R Z3073 u44 44) u58 58) u59 59),Z4071⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1959 37),Z3375,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1222,(R u112 Z2411 112),Z3654,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z1312 u28 28) u58 58),Z2551,Z3718⟩,⟨(R u43 (R u11 Z528 11) 43),(R u126 Z1544 126),(R u51 Z2811 51),Z3892⟩,⟨Z896,(R (R Z1760 u97 97) u106 106),(R (R u126 (R Z3205 u122 122) 126) u128 128),Z896⟩,⟨(R u85 Z1109 85),(R u112 Z2042 112),Z3501,(R u85 Z1109 85)⟩⟩,⟨⟨Z141,(R Z1391 u75 75),(R u51 Z2610 51),Z3763⟩,⟨Z677,Z1571,Z2863,Z3949⟩,⟨(R Z930 u81 81),Z1865,(R Z3258 u128 128),(R Z930 u81 81)⟩,⟨(R u85 Z1159 85),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3568,(R u85 Z1159 85)⟩⟩,⟨⟨Z344,(R Z1446 u76 76),(R u51 Z2657 51),Z3823⟩,⟨(R u11 Z725 11),Z1595,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z4035⟩,⟨Z1001,(R u37 Z1911 37),Z3323,Z1001⟩,⟨Z1197,(R u126 (R u112 Z2358 112) 126),Z3614,Z1197⟩⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z1503,(R Z2696 u115 115),Z3861⟩,⟨Z780,(R Z1632 u28 28),Z3098,Z4113⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1971 37),Z3399,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1235,(R u112 Z2418 112),Z3661,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1337 u122 122),(R Z2563 u58 58),Z3724⟩,⟨(R (R u11 Z533 11) u12 12),Z1553,(R u51 Z2823 51),(R (R Z3922 u12 12) u76 76)⟩,⟨Z901,(R u51 (R u43 Z1773 43) 51),(R (R u126 (R Z3210 u122 122) 126) u128 128),Z901⟩,⟨(R u21 Z1130 21),(R u112 Z2048 112),Z3510,(R u21 Z1130 21)⟩⟩,⟨⟨(R Z163 u12 12),Z1422,(R (R u51 Z2618 51) u59 59),Z3782⟩,⟨Z684,Z1577,Z2881,Z3964⟩,⟨(R u51 Z943 51),(R u37 Z1873 37),(R Z3262 u128 128),(R u51 Z943 51)⟩,⟨(R u85 Z1170 85),(R u37 Z2278 37),Z3574,(R u85 Z1170 85)⟩⟩,⟨⟨Z360,(R u21 Z1456 21),Z2663,Z3828⟩,⟨Z734,Z1599,(R u121 Z2939 121),Z4047⟩,⟨(R Z1015 u28 28),(R u101 Z1932 101),Z3328,(R Z1015 u28 28)⟩,⟨Z1202,(R u126 Z2375 126),Z3619,Z1202⟩⟩,⟨⟨Z459,Z1514,Z2766,Z3866⟩,⟨(R (R Z800 u12 12) u48 48),(R Z1655 u128 128),(R (R Z3104 u122 122) u128 128),(R (R Z800 u12 12) u48 48)⟩,⟨(R u21 Z1080 21),(R u101 Z1987 101),Z3428,(R u21 Z1080 21)⟩,⟨(R u57 Z1248 57),(R u112 Z2474 112),Z3668,(R u57 Z1248 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1288,(R (R u112 Z2486 112) u128 128),Z3696⟩,⟨(R u42 Z479 42),(R u126 Z1530 126),(R u126 Z2793 126),Z3880⟩,⟨(R u112 Z812 112),(R u42 Z1723 42),(R (R Z3129 u53 53) u62 62),(R u112 Z812 112)⟩,⟨(R u21 Z1085 21),Z2017,Z3469,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u11 Z1353 11),(R Z2589 u122 122),Z3746⟩,⟨(R Z644 u5 5),Z1559,Z2842,(R (R Z3932 u12 12) u76 76)⟩,⟨Z920,Z1818,Z3231,Z920⟩,⟨(R u21 Z1141 21),(R u112 Z2057 112),Z3524,(R u21 Z1141 21)⟩⟩,⟨⟨(R Z270 u5 5),Z1431,(R u51 Z2650 51),Z3789⟩,⟨Z692,Z1585,(R Z2906 u128 128),Z3980⟩,⟨Z967,(R u101 Z1895 101),Z3282,Z967⟩,⟨Z1189,(R u37 Z2296 37),Z3593,Z1189⟩⟩,⟨⟨Z375,(R u85 Z1475 85),Z2687,Z3835⟩,⟨Z748,Z1608,(R u121 Z3029 121),Z4061⟩,⟨(R u21 Z1044 21),(R u101 Z1939 101),Z3352,(R u21 Z1044 21)⟩,⟨Z1217,(R u43 Z2400 43),Z3641,Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1305,(R (R (R (R Z2537 u81 81) u97 97) u115 115) u117 117),Z3713⟩,⟨(R (R Z509 u76 76) u106 106),Z1540,(R u126 Z2799 126),Z3884⟩,⟨(R u112 Z823 112),(R u42 Z1732 42),(R u121 Z3144 121),(R u112 Z823 112)⟩,⟨(R u85 Z1106 85),(R Z2032 u48 48),Z3488,(R u85 Z1106 85)⟩⟩,⟨⟨(R u11 (R u1 Z102 1) 11),(R Z1388 u75 75),(R u51 Z2604 51),Z3753⟩,⟨(R Z669 u69 69),Z1563,Z2859,Z3940⟩,⟨Z925,(R Z1839 u44 44),(R Z3236 u59 59),Z925⟩,⟨Z1154,(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3547,Z1154⟩⟩,⟨⟨(R Z323 u5 5),(R Z1441 u76 76),(R u51 Z2654 51),Z3816⟩,⟨Z721,Z1589,(R u57 Z2923 57),Z4031⟩,⟨Z990,(R u37 Z1907 37),Z3319,Z990⟩,⟨Z1194,(R u42 Z2336 42),Z3610,Z1194⟩⟩,⟨⟨Z401,(R u85 Z1488 85),Z2691,Z3858⟩,⟨Z774,(R Z1628 u28 28),(R (R (R Z3074 u28 28) u58 58) u59 59),Z4075⟩,⟨(R u85 Z1060 85),(R u37 Z1960 37),Z3384,(R u85 Z1060 85)⟩,⟨Z1223,(R u112 Z2412 112),Z3656,Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1314 u28 28) u58 58),Z2557,Z3719⟩,⟨(R u43 (R u11 Z530 11) 43),(R u126 Z1545 126),(R u51 Z2813 51),(R (R Z3895 u12 12) u76 76)⟩,⟨Z897,(R (R Z1763 u97 97) u106 106),(R (R u126 (R Z3206 u122 122) 126) u128 128),Z897⟩,⟨(R u85 Z1111 85),Z2043,Z3505,(R u85 Z1111 85)⟩⟩,⟨⟨Z151,(R Z1392 u75 75),(R u51 Z2613 51),Z3775⟩,⟨Z678,Z1573,Z2868,Z3953⟩,⟨(R Z932 u81 81),Z1866,(R Z3259 u128 128),(R Z932 u81 81)⟩,⟨(R u85 Z1166 85),(R u112 Z2266 112),Z3569,(R u85 Z1166 85)⟩⟩,⟨⟨(R Z349 u69 69),(R u21 Z1449 21),Z2659,Z3825⟩,⟨(R u11 Z729 11),Z1596,(R u121 Z2935 121),Z4038⟩,⟨(R Z1011 u28 28),(R u37 Z1912 37),Z3325,(R Z1011 u28 28)⟩,⟨Z1199,(R u126 Z2365 126),Z3615,Z1199⟩⟩,⟨⟨(R u11 (R u1 Z417 1) 11),Z1506,(R Z2698 u115 115),Z3862⟩,⟨Z785,Z1633,(R (R Z3099 u122 122) u128 128),Z4144⟩,⟨Z1076,(R u37 Z1972 37),Z3412,Z1076⟩,⟨(R u57 Z1239 57),(R u112 Z2462 112),Z3663,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1338 u122 122),(R Z2565 u58 58),Z3733⟩,⟨Z621,Z1554,(R u51 Z2824 51),(R (R Z3923 u12 12) u76 76)⟩,⟨Z903,(R u43 Z1774 43),Z3211,Z903⟩,⟨(R u21 Z1131 21),Z2049,Z3512,(R u21 Z1131 21)⟩⟩,⟨⟨(R Z165 u12 12),Z1424,(R (R u51 Z2619 51) u59 59),Z3783⟩,⟨Z687,Z1580,Z2882,Z3965⟩,⟨(R u51 Z945 51),(R u37 Z1875 37),Z3263,(R u51 Z945 51)⟩,⟨(R u85 Z1171 85),(R u37 Z2284 37),Z3577,(R u85 Z1171 85)⟩⟩,⟨⟨Z364,(R u21 Z1461 21),Z2666,Z3829⟩,⟨(R u11 Z735 11),Z1600,(R u121 Z2941 121),Z4049⟩,⟨Z1029,(R u101 Z1933 101),Z3331,Z1029⟩,⟨Z1206,Z2382,Z3620,Z1206⟩⟩,⟨⟨(R u42 Z466 42),Z1517,(R (R Z2774 u53 53) u62 62),Z3868⟩,⟨(R (R Z802 u12 12) u48 48),(R Z1656 u128 128),Z3105,(R (R Z802 u12 12) u48 48)⟩,⟨(R u21 Z1081 21),(R u101 Z1996 101),Z3445,(R u21 Z1081 21)⟩,⟨(R u121 Z1265 121),(R (R u112 Z2482 112) u128 128),Z3670,(R u121 Z1265 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
