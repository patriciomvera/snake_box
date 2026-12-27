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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 17047249022) (lf 286725) (lf 286725)) (lf 132504104607919) (lf 16711885001) (lf 3326247)) (node (lf 82209907356971112272592904) (lf 12819341499) (lf 7449894951) (lf 3539285)) (node (lf 1335331) (lf 11806492703664705503264) (lf 7584210991) (lf 98965710602256)) (node (lf 483363) (lf 1679437) (lf 13946306040904549089338) (lf 2064419))) (node (node (node (lf 4630585349) (lf 16643981419) (lf 4630585349) (lf 4630585349)) (lf 1466419) (lf 139103053766813) (lf 3227955)) (node (lf 3557007381) (lf 139101174472891) (lf 7047028777) (lf 3375461)) (node (lf 55528894341157) (lf 1859779) (lf 111225898279995991999184976) (lf 105563585773596)) (node (lf 3020201997) (lf 1695823) (lf 69827243663423) (lf 139649252048936))) (node (node (lf 1122313) (lf 846777897163571364) (lf 14967087321) (lf 3375425)) (node (lf 981886983952621714) (lf 1564735) (lf 136905372803241) (lf 3375473)) (node (lf 100617059377319) (lf 109964519030918) (lf 811059) (lf 1597598)) (node (lf 7449485359) (lf 1712209) (lf 70926621089857) (lf 13423263816))) (node (node (lf 42333143965709) (lf 136901614297257) (lf 59930162520133) (lf 3539273)) (node (lf 8191210140627843104910) (lf 140200551866527) (lf 62129722662989) (lf 3539321)) (node (lf 101716705222823) (lf 8560226109437932765320) (lf 206716776947816) (lf 12886237248)) (node (lf 62125695688745) (lf 16174948557) (lf 3375385) (lf 16913006656)))) (node (node (node (node (lf 1204357) (lf 131954818023496) (lf 1204357) (lf 1204357)) (lf 132503030833321) (lf 8255152219) (lf 3506473)) (node (lf 7674638256168252850316) (lf 9224227824150620029082) (lf 1612345847780524070) (lf 3473751)) (node (lf 811043) (lf 7121298999747529801888) (lf 8523735087) (lf 109960827043856)) (node (lf 1532077) (lf 6241755205) (lf 17114816731) (lf 98967321215016))) (node (node (node (lf 9463472261) (lf 17046683755) (lf 9463472261) (lf 9463472261)) (lf 12550840499) (lf 139103053652125) (lf 3391797)) (node (lf 85771907383428) (lf 106115557138605) (lf 66527500738601) (lf 3539301)) (node (lf 99517413531813) (lf 4899512325) (lf 111225898279994892218925104) (lf 15771861020)) (node (lf 11879686309) (lf 7449731143) (lf 14093889002893577273406) (lf 13087703092))) (node (node (lf 40134925950981) (lf 846777897163456660) (lf 14832836769) (lf 3506497)) (node (lf 85837127663781805736280084) (lf 1432213954964701230) (lf 1080992018976014504) (lf 3482023)) (node (lf 783718705347707014) (lf 40136939708425) (lf 2023635) (lf 1925278)) (node (lf 11879702695) (lf 62127843385361) (lf 3227907) (lf 16107618416))) (node (node (lf 112710479126669) (lf 136902151184553) (lf 13134568226422340206628) (lf 3260747)) (node (lf 2214830097) (lf 140200551768223) (lf 13429720636300764741676) (lf 3277179)) (node (lf 128105521160359) (lf 647245) (lf 206716776947816) (lf 1597603)) (node (lf 62125695672361) (lf 132505178546321) (lf 3490073) (lf 15301640259)))) (node (node (node (node (lf 1335431) (lf 15301697636) (lf 1335431) (lf 1335431)) (lf 106114751733905) (lf 14967087323) (lf 3244331)) (node (lf 14161191059) (lf 35738221977645) (lf 8121032805) (lf 3178845)) (node (lf 1859747) (lf 869299194036617376) (lf 132507191861423) (lf 16912613392)) (node (lf 1532067) (lf 15906513101) (lf 139104127525053) (lf 13087604776))) (node (node (node (lf 11074117765) (lf 139654083887216) (lf 11074117765) (lf 11074117765)) (lf 29140480991253) (lf 1576329145188302926) (lf 3522869)) (node (lf 2214764553) (lf 139101174472877) (lf 62129453998121) (lf 3457383)) (node (lf 125906229502117) (lf 97926681079912863791333380) (lf 1085498367919587536) (lf 139648446742556)) (node (lf 11611185293) (lf 14966989007) (lf 1148555360443678910) (lf 15772057652))) (node (node (lf 4899282953) (lf 1107986675685277862) (lf 122060556402848) (lf 3227973)) (node (lf 6936696433977169445004) (lf 106115691372719) (lf 909419) (lf 3424627)) (node (lf 26940786663433) (lf 12101532530700077023240) (lf 1859763) (lf 17046945918)) (node (lf 11745419407) (lf 14027448521) (lf 3326211) (lf 12885450816))) (node (node (lf 87420906365063) (lf 1116998273120764072) (lf 130307497435301) (lf 3178833)) (node (lf 1297071879269613584) (lf 35738356260897) (lf 139104396091597) (lf 3383707)) (node (lf 101716705222793) (lf 876635) (lf 136905708339384) (lf 15302156388)) (node (lf 62126769446953) (lf 6241689621) (lf 3522845) (lf 1925315)))) (node (node (node (node (lf 873787397950718084) (lf 16913301604) (lf 873787397950718084) (lf 873787397950718084)) (lf 7084346957107568115856) (lf 6241755165) (lf 3522861)) (node (lf 3556941829) (lf 11658630518499585654812) (lf 7584161865) (lf 3342685)) (node (lf 29139809902597) (lf 811075) (lf 1974385) (lf 10940022812)) (node (lf 3288703013) (lf 15906611405) (lf 1139548160517701820) (lf 15771959336))) (node (node (lf 13221798021) (lf 11363464594523139899412) (lf 14966972575) (lf 3211583)) (node (lf 155037179789339) (lf 139100905971869) (lf 136904835899593) (lf 3309933)) (node (lf 8412526040113556504708) (lf 1630279) (lf 1085498367650955440) (lf 12080889908)) (node (lf 8707709976289488437388) (lf 16040845519) (lf 9408965512754617893054) (lf 139650057355316))) (node (node (lf 110512261177481) (lf 101717107974313) (lf 1859683) (lf 3408201)) (node (lf 105014166282395) (lf 140200686117039) (lf 1958123) (lf 3424633)) (node (lf 10920940888539839889416) (lf 128107668906181) (lf 16712130743) (lf 12080930868)) (node (lf 16040452239) (lf 14027448465) (lf 3383707) (lf 12885778496))) (node (node (lf 113811198828687) (lf 8254890043) (lf 1062975421309026468) (lf 3391829)) (node (lf 10805829777) (lf 70922862469153) (lf 8855504637150434525356) (lf 3539327)) (node (lf 8560118009301034107016) (lf 1794255) (lf 2056315) (lf 16107044899)) (node (lf 106114751783081) (lf 22817570836) (lf 3211559) (lf 16644595832))))) (node (node (node (node (node (lf 548869) (lf 125357748158536) (lf 548869) (lf 548869)) (lf 132503030849681) (lf 16644776136) (lf 3375401)) (node (lf 82209907429036952849055752) (lf 12685107379) (lf 7449665575) (lf 3359063)) (node (lf 303139) (lf 11806492703664571285536) (lf 69826572574799) (lf 12214992912)) (node (lf 876603) (lf 5436448837) (lf 17114833147) (lf 2064547))) (node (node (node (lf 4630618117) (lf 16644923512) (lf 4630618117) (lf 4630618117)) (lf 3959857203) (lf 16980353229) (lf 3277107)) (node (lf 3556941829) (lf 103916399665309) (lf 66528037642341) (lf 3391845)) (node (lf 55528894275589) (lf 1613893) (lf 111225898279995991999184944) (lf 10469531676)) (node (lf 7315234853) (lf 5436465223) (lf 69826438225983) (lf 12215287860))) (node (node (lf 1140924421) (lf 846777897163571348) (lf 14967054545) (lf 3408193)) (node (lf 1286173) (lf 69823350956091) (lf 132506789159081) (lf 3408241)) (node (lf 100616656707719) (lf 113263053914246) (lf 203417839222834) (lf 13423067208)) (node (lf 4228243495) (lf 62127843434569) (lf 3162371) (lf 15302312036))) (node (node (lf 42333143932933) (lf 106115288703145) (lf 55531981545509) (lf 3162443)) (node (lf 999903581619609742) (lf 105015642808479) (lf 62129722662957) (lf 3187075)) (node (lf 97318121824393) (lf 8560262138234951729288) (lf 206716776947816) (lf 548899)) (node (lf 35737416622097) (lf 14027432081) (lf 3408153) (lf 139650862661696)))) (node (node (node (node (lf 1335429) (lf 136352864600136) (lf 1335429) (lf 1335429)) (lf 106114751766673) (lf 8255168603) (lf 3522857)) (node (lf 7674638256168252850312) (lf 1548349) (lf 1612349146718060582) (lf 3490135)) (node (lf 1351843) (lf 869299194305118384) (lf 110621361578709332567638062) (lf 125353990062096)) (node (lf 1925293) (lf 7315497029) (lf 17114816699) (lf 12215189544))) (node (node (node (lf 10000343173) (lf 17047576702) (lf 10000343173) (lf 10000343173)) (lf 12550856883) (lf 1826911) (lf 3424565)) (node (lf 270357) (lf 106115557138589) (lf 57731139051561) (lf 3359079)) (node (lf 125905692598437) (lf 6778626117) (lf 132507192074417) (lf 131951865233436)) (node (lf 12685025453) (lf 5302181903) (lf 14093889002892771967038) (lf 109963242962996))) (node (node (lf 2751602697) (lf 855785096552530086) (lf 14832771233) (lf 3522881)) (node (lf 85837127663781805736230924) (lf 106115691405495) (lf 1117024664621220008) (lf 3539313)) (node (lf 1384489) (lf 44535120437257) (lf 2023603) (lf 16107421808)) (node (lf 12819243183) (lf 12396716465226540220488) (lf 3252619) (lf 16644489336))) (node (node (lf 918828891648401540) (lf 864792845495992488) (lf 13134550210374361710628) (lf 3293515)) (node (lf 4362346525) (lf 9371810785588751483038) (lf 139104396091621) (lf 3342715)) (node (lf 101716705222821) (lf 745549) (lf 136905775456473) (lf 13422362659)) (node (lf 35737416605713) (lf 16174948497) (lf 3522841) (lf 15302418532)))) (node (node (node (node (lf 1597575) (lf 15772450916) (lf 1597575) (lf 1597575)) (lf 132504104607913) (lf 9224371956933029675162) (lf 3260715)) (node (lf 1220629) (lf 35738221977629) (lf 7047258185) (lf 3244381)) (node (lf 1351717) (lf 869298094524989600) (lf 140203773255855) (lf 139647641436176)) (node (lf 1925307) (lf 14832738501) (lf 139105000063196) (lf 109962437656616))) (node (node (node (lf 13221601413) (lf 16913465464) (lf 13221601413) (lf 13221601413)) (lf 1387141674136125476) (lf 17114587355) (lf 3178813)) (node (lf 153933775536136) (lf 139101174472861) (lf 136905372803301) (lf 3506535)) (node (lf 125906229436549) (lf 125907840344261) (lf 1085498367919587504) (lf 1294371)) (node (lf 15906218149) (lf 14027448463) (lf 1148555360443547838) (lf 131953475846196))) (node (node (lf 110510650499207) (lf 1107989974287311014) (lf 122060556337312) (lf 3260741)) (node (lf 8117414157133615939732) (lf 106115691372703) (lf 876643) (lf 3252619)) (node (lf 26940786647049) (lf 12101532530700077006856) (lf 1728691) (lf 11274616867)) (node (lf 16040452263) (lf 132505178595529) (lf 3350935) (lf 13087801408))) (node (node (lf 96216999387271) (lf 1531963) (lf 1062977070778040516) (lf 3211601)) (node (lf 88521357631633) (lf 35738356162593) (lf 139104396091565) (lf 3408255)) (node (lf 128105521225897) (lf 12175328519692063703106) (lf 136905708208312) (lf 1925155)) (node (lf 62125695639569) (lf 22817767492) (lf 3211553) (lf 16107044931)))) (node (node (node (node (lf 1089541) (lf 139653278580836) (lf 1089541) (lf 1089541)) (lf 8855301943827497320616) (lf 1567303803656044572) (lf 3211569)) (node (lf 172037) (lf 11658617006051033448476) (lf 7584161833) (lf 3211615)) (node (lf 55528894308389) (lf 1614019) (lf 70926084202605) (lf 92369446043676)) (node (lf 4094042157) (lf 14832738445) (lf 139104060407996) (lf 131952670539816))) (node (node (lf 11208302727) (lf 1387141674136010772) (lf 17114587295) (lf 3309887)) (node (lf 87421711769747) (lf 139100905906333) (lf 136904835899561) (lf 3342701)) (node (lf 1368103) (lf 5302198343) (lf 1085497268139327664) (lf 1491102)) (node (lf 1433647) (lf 14966972559) (lf 70927023808625) (lf 12886392896))) (node (node (lf 1155085) (lf 136901614297269) (lf 827491) (lf 3424585)) (node (lf 855771900802187406) (lf 140200686117023) (lf 1925347) (lf 3449251)) (node (lf 10920940892388331929608) (lf 128107668971721) (lf 17114783927) (lf 1490979)) (node (lf 8781505959783715618958) (lf 14027432137) (lf 3211535) (lf 15772155968))) (node (node (lf 927837190414786694) (lf 4228341811) (lf 1062977070777794724) (lf 3424597)) (node (lf 12953329823) (lf 11806208975238779502624) (lf 9298240007368015970476) (lf 9663963152)) (node (lf 385069) (lf 1925327) (lf 8523833435) (lf 16107462768)) (node (lf 97318524493969) (lf 186923151294484) (lf 3227943) (lf 2064451))))) (node (node (node (node (node (lf 141841429446660) (lf 13422649416) (lf 141841429446660) (lf 141841429446660)) (lf 106114751766697) (lf 1794139) (lf 3408169)) (node (lf 7674566190327676371080) (lf 12685107355) (lf 1612349146718289990) (lf 3408215)) (node (lf 319523) (lf 106115691421873) (lf 69826572574767) (lf 105562780467216)) (node (lf 10994736881380318609442) (lf 6241787981) (lf 16980599003) (lf 17046683683))) (node (node (node (lf 4630683653) (lf 2064491) (lf 4630683653) (lf 4630683653)) (lf 1378133375302656034) (lf 14832738461) (lf 3309875)) (node (lf 99516339626131) (lf 139100906021045) (lf 62129454227529) (lf 3457381)) (node (lf 88255274378863047984037892) (lf 5167980613) (lf 111225898279995991998988336) (lf 109961632350236)) (node (lf 7315365933) (lf 6376005711) (lf 14093889002893577404510) (lf 105565196386356))) (node (node (lf 2751537157) (lf 828761849185206420) (lf 14967054497) (lf 3440961)) (node (lf 51131384602653) (lf 69823350956079) (lf 136904835670185) (lf 3441009)) (node (lf 100617059360903) (lf 1646665) (lf 2056439) (lf 15302115428)) (node (lf 7449468967) (lf 62127843434513) (lf 3187075) (lf 1491051))) (node (node (lf 86321394720901) (lf 136902151184565) (lf 57731139018789) (lf 3195211)) (node (lf 999903581552459918) (lf 140200551833775) (lf 13429734148749317144652) (lf 3219847)) (node (lf 128104984289447) (lf 8560262142083443769480) (lf 25233981561) (lf 1597475)) (node (lf 62126769446959) (lf 16174948553) (lf 3424537) (lf 13422362691)))) (node (node (node (node (lf 1597573) (lf 16913072200) (lf 1597573) (lf 1597573)) (lf 132504104607917) (lf 6376087579) (lf 3162411)) (node (lf 7674638256168252833928) (lf 35738222026805) (lf 1908841) (lf 3539287)) (node (lf 1368227) (lf 869299194305118368) (lf 140203907735759) (lf 15771762704)) (node (lf 1532079) (lf 5167947789) (lf 16846119099) (lf 105564391079976))) (node (node (node (lf 11074084997) (lf 136355548954736) (lf 11074084997) (lf 11074084997)) (lf 1482805) (lf 8523604059) (lf 3473717)) (node (lf 172041) (lf 139101174472885) (lf 66528037642313) (lf 3408231)) (node (lf 99517145063557) (lf 5167947781) (lf 132507057856689) (lf 136349911810076)) (node (lf 15906250925) (lf 7449862223) (lf 14093884496544365527102) (lf 125356405981236))) (node (node (lf 4899086345) (lf 9076653869361651925158) (lf 122060556402896) (lf 3547567)) (node (lf 86322065875085) (lf 106115691405471) (lf 1925227) (lf 3359091)) (node (lf 26940786663461) (lf 12101532530700077023300) (lf 2056419) (lf 16644292728)) (node (lf 16040468655) (lf 12396576851988690042896) (lf 3260675) (lf 2064566))) (node (node (lf 918828892453707908) (lf 1116994424628740264) (lf 13134568226422339960868) (lf 3342667)) (node (lf 35736342732817) (lf 1581121) (lf 132507057823949) (lf 3416479)) (node (lf 128104984289445) (lf 745551) (lf 136904835801273) (lf 13423108168)) (node (lf 62126769446957) (lf 8855378520966094717072) (lf 3244315) (lf 876611)))) (node (node (node (node (lf 1335443) (lf 131956697071716) (lf 1335443) (lf 1335443)) (lf 132503030800529) (lf 1810525) (lf 3309867)) (node (lf 3557007381) (lf 35738221912093) (lf 7047258153) (lf 3277149)) (node (lf 29140078370853) (lf 565315) (lf 1080995317913600174) (lf 10604478492)) (node (lf 1053944579064430754) (lf 15906480325) (lf 139105000063164) (lf 125355600674856))) (node (node (node (lf 11074183301) (lf 139654620758136) (lf 11074183301) (lf 11074183301)) (lf 1387141674136125460) (lf 14967070879) (lf 3277117)) (node (lf 1269787) (lf 103915996946589) (lf 132506789388489) (lf 3539303)) (node (lf 6641602578041397330052) (lf 918844288368394372) (lf 8892402629997261095088) (lf 1335454)) (node (lf 15906349229) (lf 14966972615) (lf 1148555359906676926) (lf 136351522422836))) (node (node (lf 110512261111943) (lf 1107989974220161190) (lf 122060287901856) (lf 3342661)) (node (lf 8117414155484147122316) (lf 140200686117047) (lf 1007723) (lf 3375481)) (node (lf 10920940892388331929636) (lf 128107668906183) (lf 1126035161941164210) (lf 11275624488)) (node (lf 12819226767) (lf 114912858284177) (lf 3416479) (lf 109964048269376))) (node (node (lf 96217938927759) (lf 4228358203) (lf 1062977070778040484) (lf 3342673)) (node (lf 106113677910173) (lf 35738221944865) (lf 139104127590605) (lf 3441023)) (node (lf 8560118009301034123428) (lf 1695949) (lf 1121531562716496056) (lf 1335403)) (node (lf 62126769446929) (lf 186923151294484) (lf 3244321) (lf 16107724912)))) (node (node (node (node (lf 872488965) (lf 16107044971) (lf 872488965) (lf 872488965)) (lf 8855234388183685070992) (lf 16980353243) (lf 3162419)) (node (lf 434197) (lf 106115557187765) (lf 8121032777) (lf 3318163)) (node (lf 55528088969221) (lf 1630403) (lf 62129856946257) (lf 98966515908636)) (node (lf 7315267629) (lf 15906480269) (lf 2089087) (lf 136350717116456))) (node (node (lf 13355786375) (lf 103916265447589) (lf 140202699612319) (lf 3326271)) (node (lf 102815008792731) (lf 7084401006900703232156) (lf 128108474212521) (lf 3285391)) (node (lf 3154452519) (lf 598087) (lf 1007715) (lf 12886196288)) (node (lf 3288719399) (lf 16040714383) (lf 70927023808577) (lf 1491011))) (node (node (lf 15944059559941) (lf 106115288719529) (lf 1053967672365564066) (lf 3457353)) (node (lf 999887088878043278) (lf 105015911309471) (lf 2056427) (lf 3473785)) (node (lf 10920940892388331913224) (lf 8560262142083443769540) (lf 139654621749430) (lf 1491107)) (node (lf 1450033) (lf 132505178579145) (lf 3457297) (lf 131954281152576))) (node (node (lf 1187857) (lf 8254906427) (lf 7449944135) (lf 3473749)) (node (lf 12953329821) (lf 11806492703664705601584) (lf 1957999) (lf 10939924496)) (node (lf 483373) (lf 1925339) (lf 8523833403) (lf 16643981347)) (node (lf 132503030849705) (lf 778311) (lf 3260711) (lf 2064579))))) (node (node (node (node (node (lf 1106053) (lf 15772221512) (lf 1106053) (lf 1106053)) (lf 97318390276241) (lf 6376104027) (lf 3457321)) (node (lf 7674638247921714299016) (lf 16845889723) (lf 1612349146718289958) (lf 3424599)) (node (lf 417827) (lf 106115557171377) (lf 8523735119) (lf 13087408144)) (node (lf 1433773) (lf 7315529805) (lf 16980598971) (lf 17046986878))) (node (node (node (lf 4630814725) (lf 2064619) (lf 4630814725) (lf 4630814725)) (lf 12282405043) (lf 16980353181) (lf 3375413)) (node (lf 99516339626117) (lf 139100906021021) (lf 62129454227497) (lf 3506533)) (node (lf 88255274414894044026257412) (lf 6778593349) (lf 111225898279995991730552880) (lf 125354795368476)) (node (lf 90673421238059478307602444) (lf 6375989319) (lf 14093889002893577404478) (lf 12080144436))) (node (node (lf 4899020805) (lf 846776247694688404) (lf 14832836817) (lf 3473729)) (node (lf 51131384569869) (lf 1432179870104240174) (lf 1117024664621449384) (lf 3457393)) (node (lf 819750800968704162) (lf 44535120453701) (lf 2023651) (lf 1294443)) (node (lf 7449600047) (lf 62127843418185) (lf 3195139) (lf 1925302))) (node (node (lf 95118293082253) (lf 136901614280873) (lf 13134568226422340206660) (lf 3244363)) (node (lf 1318945) (lf 140200551833759) (lf 13429734148749316948012) (lf 3244411)) (node (lf 101716168335497) (lf 8560262142083443753096) (lf 25233924200) (lf 1335363)) (node (lf 35737416605737) (lf 14027399313) (lf 3473689) (lf 13423370312)))) (node (node (node (node (lf 1204359) (lf 139651399532616) (lf 1204359) (lf 1204359)) (lf 132503030833297) (lf 12765696389844770185242) (lf 3195179)) (node (lf 10403094675) (lf 35738222026781) (lf 7584161893) (lf 3359067)) (node (lf 1466531) (lf 869299194305052832) (lf 140203907735727) (lf 136349106503696)) (node (lf 1925295) (lf 7315628109) (lf 139105067049149) (lf 11274838056))) (node (node (node (lf 13221568645) (lf 16913399920) (lf 13221568645) (lf 13221568645)) (lf 33538661834789) (lf 8523604047) (lf 3506485)) (node (lf 270345) (lf 106115557073053) (lf 66528037642281) (lf 3424615)) (node (lf 125906229469349) (lf 6778560517) (lf 132506789224625) (lf 16912711708)) (node (lf 12684992677) (lf 100949364644900102929432590) (lf 1148555360443678942) (lf 12080472116))) (node (node (lf 40134926016521) (lf 1107989974287311026) (lf 999920078052524192) (lf 3178821)) (node (lf 121506840682645) (lf 140200686117051) (lf 893035) (lf 3391859)) (node (lf 22542605918217) (lf 12101532526851584983048) (lf 2056371) (lf 2064542)) (node (lf 12819226791) (lf 12396716465226540220432) (lf 3293443) (lf 17047142526))) (node (node (lf 148439304617999) (lf 1116998273120780456) (lf 130307766132901) (lf 3359055)) (node (lf 4362346513) (lf 35738356260913) (lf 132507057823917) (lf 3359103)) (node (lf 101716168319113) (lf 876623) (lf 136905708339416) (lf 15301640227)) (node (lf 35737416572945) (lf 119860928987282) (lf 3440925) (lf 1925187)))) (node (node (node (node (lf 1597587) (lf 136354743648356) (lf 1597587) (lf 1597587)) (lf 132504104607889) (lf 6241869853) (lf 3326251)) (node (lf 237589) (lf 33538661785629) (lf 8121098345) (lf 3293533)) (node (lf 55528357437477) (lf 581699) (lf 1144045712696787118) (lf 10469269532)) (node (lf 1417261) (lf 13758931085) (lf 139104999932092) (lf 11275165736))) (node (node (node (lf 13221666949) (lf 17047715966) (lf 13221666949) (lf 13221666949)) (lf 1387137825643986964) (lf 17114587343) (lf 3309885)) (node (lf 155035032059931) (lf 139100905971885) (lf 132506789388457) (lf 3178861)) (node (lf 8412490009117514285188) (lf 1026932878448541828) (lf 1085498367919390896) (lf 11275583528)) (node (lf 15906218125) (lf 16040714439) (lf 1148553160883421374) (lf 16912908340))) (node (node (lf 110510650499205) (lf 106115288719541) (lf 120960776274080) (lf 3375433)) (node (lf 8117414157133615890572) (lf 106115691307167) (lf 1941739) (lf 3408249)) (node (lf 89464347790445215167578120) (lf 119311039013061) (lf 17114800375) (lf 12080021539)) (node (lf 16040583343) (lf 16174948559) (lf 3547567) (lf 125357211287616))) (node (node (lf 113810124972175) (lf 4094124083) (lf 1044961022799544484) (lf 3375445)) (node (lf 10805829789) (lf 70922862567457) (lf 139104127590573) (lf 3506559)) (node (lf 8560118009301034123400) (lf 1925325) (lf 136904768684216) (lf 1925283)) (node (lf 91882494649641645491191824) (lf 22817767444) (lf 3309861) (lf 16643981379)))) (node (node (node (node (lf 2483101701) (lf 16108052592) (lf 2483101701) (lf 2483101701)) (lf 8855301943827497320592) (lf 14832853149) (lf 3195187)) (node (lf 1946329093) (lf 106115557187741) (lf 8121032745) (lf 3514795)) (node (lf 29140078338053) (lf 1728707) (lf 62129856946225) (lf 12215091228)) (node (lf 4094009381) (lf 8707854109071898083468) (lf 69827243663455) (lf 16912810024))) (node (node (lf 11208351879) (lf 103915996881045) (lf 140202699514015) (lf 3350935)) (node (lf 120407194837147) (lf 9298023808194401632412) (lf 136905372803273) (lf 3342703)) (node (lf 1324083581899038754) (lf 647239) (lf 1007667) (lf 1294403)) (node (lf 4228259887) (lf 8781650092566125265038) (lf 70927023743041) (lf 1597622))) (node (node (lf 24740957921293) (lf 136902151184567) (lf 1876069) (lf 3490121)) (node (lf 999903581619609754) (lf 140200551866551) (lf 1941613) (lf 3506553)) (node (lf 97318121824421) (lf 7969930299079227113608) (lf 2039929) (lf 12885426211)) (node (lf 35737416622121) (lf 114912724066449) (lf 3522833) (lf 136352327729216))) (node (node (lf 26939175837705) (lf 3959840795) (lf 7449894983) (lf 3490133)) (node (lf 12953329809) (lf 11806492703664705601568) (lf 8523751535) (lf 92368640737296)) (node (lf 483375) (lf 1053962173398220994) (lf 8255135803) (lf 16644333688)) (node (lf 106114751783057) (lf 22952001606) (lf 3309863) (lf 17046683715))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f222c0c4d50b01 0x152c1294839892e 0x89c127424b8496 0x29c096824884a7) (w 0xb3c16c81949077 0x1a8e37686a2859f 0x27411a483d8d86 0x21063788682907f)) (q (w 0x13fc2d348438cae 0x160c2c948458b7e 0x212637886ee908f 0x1eb22fec6bd0bf9) (w 0x212e3d987b709d6 0x1d3a426c5450b25 0x652427c7e101f6 0x1212166c2cd05ae))) (q (q (w 0x160c2cb485188b6 0x2156262857690a7 0x215e34186f10ced 0x21663a680fb0fbd) (w 0x190a42bc85707fd 0xab4429485b8dda 0x1764366854290bb 0x217e2de85a88d9b)) (q (w 0x21862c182b70b2d 0x149a315c6db0c55 0x1b243444863892e 0xb9c12548658d62) (w 0x156c173824e90cf 0x21ae376867890d3 0x1e343ef84bb0fad 0x1f5425e87d690db)))) (q (q (q (w 0x216c314486f8f1a 0x1f8c43487ba90b7 0x17bc36d867a90e3 0x16521fdc0cb07f6) (w 0x204c0ca45ef8b06 0x19ee0858129025e 0x8ea439c6f10c81 0x18ae17d86450c56)) (q (w 0x90a43ac4bf0aed 0x8140ca48778a96 0x21ee109831290f3 0x1aac43ec6f10d81) (w 0x2206275859a90ff 0x19aa441c6ed0d85 0x6141b986150d3a 0x221e2ac8572910b))) (q (q (w 0x165a1d5c3ab07fd 0xa2c2cb4889855a 0x174c30b488b882a 0x1bb436b4617830a) (w 0x156c127488d8c52 0x22460a1824a911f 0x165a449c2db01c5 0x161c0ca48958572)) (q (w 0x22660d48194912f 0x6244dc6ed0c51 0x166a3fcc77f0ff2 0x18ba44ec42909e2) (w 0x8dc44fc67f0d3e 0x19f2451c3f91143 0xfe4452c6a50d92 0xae412148a788d6))))) (q (q (q (q (w 0x22ae0a0824a9153 0x1bba16fc2df0329 0x1a7c33f487390e6 0x22b613385708cff) (w 0x1b62457c4df0b35 0x158c36cc6450db6 0x22ce43586d69163 0x22de2b288b587f2)) (q (w 0x1a8445cc6f10d55 0x15242a982509177 0x22f62ad82508aa7 0x15ca30ac6150309) (w 0x105422b48bf8aae 0x1bbe43e86ee9183 0x21f627f85ab10c6 0xdfa461c4271129))) (q (q (w 0x115c1da84110726 0x82429d43b588aa 0x10ec449441189e6 0x1d0400c489381f6) (w 0x89c45447418e6a 0x231637686049153 0x1b6c34348c78c52 0x23261ff86f50d0f)) (q (w 0x1722465c5830b5d 0x1430888cd8da6 0x11dc0d984fa919f 0xadc0ca44fb88e6) (w 0x176434183fe91a3 0x234615288d08bb3 0xdcc00288cd0ccd 0x234e3698666919b)))) (q (q (q (w 0x196246ac2270489 0x21246bc6790dda 0xaec0ca48d980d2 0x46c23542a7854e) (w 0x17462e985d091b7 0x174e2ea867907e5 0x90c16e81af0329 0x23761138253048a)) (q (w 0x237e1f9832308e5 0x552345c69f0d15 0x238e25388e18236 0xc32472c22b0329) (w 0xc9c3ea48e78596 0x216c17f48e98fae 0x162c0ca48eb846a 0x23be34f865e91db))) (q (q (w 0x2cc2f5c5d70bd5 0x23ce19383f291e3 0x1247ac0970e39 0x2ca2e4c5cb0b92) (w 0x231433c45cb8bc6 0x23de33c83f6918b 0x23e60e781c9061d 0x37a47dc4ab069d)) (q (w 0x14447d48fd817a 0x1eac19387ac91f7 0x1f0c19387c091ff 0x240e11382409203) (w 0x182a482c2870aa9 0x175c318460b8bae 0x233e46781848c63 0x2352483c1311205)))))) (q (q (q (q (q (w 0x18440c2490984b6 0x242e028834e8c23 0xdca486c4ab1029 0xa740ca46678cce) (w 0xad41518194921f 0x1b1e36486c68547 0x244619384a50699 0x162421e80bf0825)) (q (w 0x245602080b29227 0x18a631486ed0bc5 0x238a48bc6a30cb1 0x1a8c302491983e2) (w 0x14a42eb86ca9237 0xd412145d78c96 0x247e0d78242923b 0x1972490c09d046d))) (q (q (w 0x27447a465d8d92 0x6e603381b891eb 0x91a491c8d707f1 0x96c48149258442) (w 0x24a612d8252924f 0xfe2495c4f708e9 0x14fc2d4492d8646 0x24c643585e2925f)) (q (w 0x170e2e285c30009 0x189a2e2c5d511ed 0x1b2430345d59082 0x16c247bc5e70c0f) (w 0x1374476493385aa 0x40c083892091db 0x24de19183f2926b 0x179632286db0bc9)))) (q (q (q (w 0x1692322c5830b61 0xb9c2dc49398a7e 0x24f604c80b29277 0x1ea49fc6f10c05) (w 0xaa4487407b83a2 0xafe0d782be921f 0x25062d286ef0a45 0x15c24a1c4010add)) (q (w 0x182c0aa494584b6 0x252637886a0928f 0x252e11b854108d1 0x12c40ad88f70165) (w 0x1440ad494d80a2 0x16b24a8c4b1129f 0x1c7a4a9c4850a7a 0x11bc1204955812e))) (q (q (w 0x15142a5846f8b2a 0x114a4abc5770ae6 0x6a41204959882a 0x256e0d685950a9e) (w 0x16924aec0750115 0x1bbc293495f89fe 0x258636d86f48ddf 0x249a0abc60b02ad)) (q (w 0xfe248ec227123a 0x12c3844963864e 0x209c487470980a2 0x1a7c3594965855a) (w 0xa7c15781948d67 0x25a621d85b292cf 0x1f82438c8710e79 0x1acc32f496b91a2))))) (q (q (q (q (w 0x8a409b82408cbf 0x1bb435641898312 0x245e48b834e8d67 0xd02421c843069d) (w 0x1b121a0c31d0802 0x1abc29186c58db6 0x1b06360852692db 0x16b24b6c96d090d)) (q (w 0x20f4291496f89fe 0xc4c1688966907b 0x259c47349718622 0x25c41068201032a) (w 0x108c1ed845691cf 0x201c25f881e92e7 0x25de452846692eb 0x1aba4bcc4df0b29))) (q (q (w 0x1a241ff46af92c2 0x1ac636486b092c3 0xfe2359c6b30cf1 0x1aaa4bdc34511fe) (w 0x1b2435246ab927e 0x90c14082be8d4b 0x1b1432d42bf848a 0x165c2a782428cb7)) (q (w 0xfcc1fc84150126 0x153c4bc846c8d8b 0x24fe12482430226 0xb2c168820d0329) (w 0x1b524bcc30d0626 0xb2c0ca497d9082 0x260605e828892ff 0x260e2ad82d50499)))) (q (q (q (w 0x22ce2b088b307ed 0x209a4c2c4eb0b29 0x252434149878b2a 0x8a40e588988d07) (w 0x226618982430492 0x115a4a4c5510481 0x174400243918722 0x2626100890e8ba3)) (q (w 0xc4c18882d1121d 0x262e03a80e2921f 0xb7a4c6c28105d5 0x74c12642df85ca) (w 0x160c17285b1131f 0x73c12849918ab6 0x16aa0e7c22704a6 0x73c0ca487390e6))) (q (q (w 0x26562a285871327 0x13fc293865b06a1 0x116c24349978792 0x94c0e7898c9333) (w 0x148c4418678931b 0x220e48f82448cf3 0x92a48fc923069d 0x267609d899b8582)) (q (w 0x1934325499f8b56 0x92c0e880e28c97 0x72412549a185c6 0x269616f82529347) (w 0xcf44d3c45b0911 0x73c46e898c9353 0x26924c6c2270486 0x156c12949a58ab6))))))) (q (q (q (q (q (q (w 0xcf41a749ab85aa 0x26be03b83be935b 0x2646113899111a1 0x25aa4d8c0910aa9) (w 0xb34188496b8fb6 0x1c05449b381f6 0x1abc2d549b5801e 0x1abe19e84ff0916)) (q (w 0x26de15882a10329 0x26e64db81cd0c89 0x268e16889a30621 0x92a4ddc33d07fd) (w 0x100443a49bd85a6 0x159436c830090eb 0x16cc28788ec937f 0x234c32849c18b6e))) (q (q (w 0x20c2328c33106e6 0x20ba469c5bd0b82 0x89c43449c38b82 0x243c4c48978938b) (w 0x164c2a68478921f 0x65417085b29313 0x135c2ca49c791da 0xc3412188990a9e)) (q (w 0x16ec41b4899855a 0x16d42a285b69393 0x203419388188b6b 0xc40d881368b6f) (w 0x1ee01f807a9397 0x51a4e5c10b1395 0x136428b4147821a 0xc7618e83428a2f)))) (q (q (q (w 0x11721a1c4d90a29 0xc7c1f7445d8642 0xcde18d833687df 0x52219ac31b0669) (w 0x135c27c4149821a 0x4de085813689f3 0x4e209ac10b0269 0x156449441398216)) (q (w 0x24a62ac89448a2b 0x13924a2c2571355 0x133c27444e5899e 0x139e26784e689d3) (w 0x89209fc105027d 0xc541984225820e 0x142e268850a8663 0x49a092c1030249))) (q (q (w 0x96c48e41278206 0x26a624989a8923b 0xed24adc2b712b5 0x6440c443b58636) (w 0x64621783aa8313 0x23721d5c4990d5d 0x12644cb46af839e 0x173e2e7800491bb)) (q (w 0x122e3c5c70009 0x18340c240058b9a 0x183630781848b9b 0x69a0c2c6130309) (w 0x188411241a78c32 0x184e31182248c1f 0x89230cc61f0449 0x1874112461f8c4a))))) (q (q (q (q (w 0x18763318372844b 0xdca310c66506e5 0x19ac1b946238cd2 0xdce33683728c4b) (w 0x103a1d7c66f075d 0x1b3c2a1440f8d1e 0x150e36885428cc7 0x1602332c6e90b01)) (q (w 0x1b9c2c046698dd6 0xebe37883ae8b03 0x198a207c6f1081d 0x1b242ee46638dda) (w 0x150e36d85428bbb 0x17c22f4c69f0bd1 0x19342ef45f18c9a 0x69e32681a68bbf))) (q (q (w 0x8922e6c6e30b99 0x1b8c30e42258dc6 0x171e37285c68c3b 0x1862306c6e50c19) (w 0x1b9431046198dca 0x17ee36985fa8c43 0x194a307c6d30c1d 0x1af4002464d8d7a)) (q (w 0x61635e8184800b 0x1a5a311c6bd0c45 0x1a742e746538d3a 0x189634e86248b9f) (w 0x180231ec63f0c79 0x1fc400c46018c7e 0xc7e18f80188c7f 0x6218dc31b0031)))) (q (q (q (w 0xc8400c466b8eca 0x19b63c880188643 0x62337c7eb0031 0x1f4c00c468f8fce) (w 0x1a763fe80188d2f 0x6234fc8010031 0x1efc00c46bd8fea 0x1b3e3d480188d93)) (q (w 0xdfa00cc7070031 0x1da41bf4017802e 0x36006837e8da3 0x1b42009c01306fd) (w 0x1ddc31f437f8eee 0x1176088845c8c7f 0xc82335c1010cd5 0x1d5433643218222))) (q (q (w 0x19be3b8866e8cdb 0x1a5a347c76d0d1d 0x1e0c34e46978ec2 0x1a7e3c3869e8d3b) (w 0x1b2235ec77b0d79 0x1d6436746c98eba 0x6637e80188d9f 0x26e2368c5bb10f9)) (q (w 0x46c4a546d3860a 0x1b8e45883028db7 0x464372c223119d 0x1fe2373c23b046a) (w 0x208c0068013002e 0x161c10482bc8dd3 0x13ac2cd85930a76 0x10dc00946eb896e)))))) (q (q (q (q (q (w 0x267c4cc46ed8866 0x6d42cb46f189fe 0x223411a46fd89f2 0x1d9616f888e8e0f) (w 0x159a3b4c2930dc5 0x130c1b24777916a 0xcf43d5479187ca 0x1efe27f87b28f53)) (q (w 0x1f4e40d8327101d 0xc7a3f3c5bd106d 0x164a18fc5530286 0x1741fd45538dfa) (w 0x1b642b246fd865e 0x18b435284688db3 0x1b4c16c83108fd7 0x82c4bf42d9936e))) (q (q (w 0x1b4e189830d03fe 0x7fc3f8c2d10621 0xc32369c6d3136e 0xd412042d985b2) (w 0x6540c482290feb 0xc4c186895b0396 0x272c06b41899132 0x200604b83f48ffb)) (q (w 0x21f6059893107e9 0x9041cc81b309f1 0x15142a585950b2e 0x22c643583f8911b) (w 0x166c2cb81ad112d 0x22d609e88ce912f 0x622467c5830b65 0x6cc09b4189855a)))) (q (q (q (w 0x153c1208243006a 0x652498c59b0b2e 0x148a0ffc20b03fe 0x552105c4cf09a2) (w 0x7fa4a5c1050206 0x7fe38187c70eba 0x13a24cbc09707ed 0xfe2274c6250d72)) (q (w 0x105445746b98126 0x1f3c16d873a933f 0xb4c16a87509357 0xe6427c49ab9356) (w 0x138c29143998b2a 0x27362c385969373 0x273e14d81850c69 0x1c821cbc39700d9))) (q (q (w 0x1a5a4e8c70501e6 0x274e0068013002e 0x2756028832706a5 0x20ac00680130d3d) (w 0x19402b808c93af 0x276620a83f680af 0x18f631e857d058d 0x116c4edc4ff0909)) (q (w 0xb4c12b830893bb 0x424234876e93bf 0x13fc29049e18206 0x6fc0e085a693c7) (w 0x279618a83f2837f 0x279e26a84d10b4d 0x924123822704dd 0x187435b84e693d3))))) (q (q (q (q (w 0x139a4f5c19d099e 0x95c12149ed833a 0xb9c46749ef844e 0x2496089892493e3) (w 0x18424f9c4d308d1 0x27d613d860f8c1e 0x7060e081bd1331 0x27de022809b0165)) (q (w 0x159c23486a50db9 0xeb424249f988b6 0x1cba4fec3a713f7 0x27ba4ffc2ad0556) (w 0x1440ac4a01855a 0x95c15689029407 0xe241c7846c940b 0x282612b873c940f))) (q (q (w 0x91c505c54f0b2d 0x27aa507c2ad141b 0x13442d249eb871e 0x15f442f4a1189aa) (w 0xe3c2334a138586 0x285e26f8592942b 0x27ca50cc05106a1 0xe418d49f3899e)) (q (w 0x286e02880b28637 0x19ba50ec4f3026d 0x19be00680170026 0x287e08e804502b9) (w 0x288630386dd0ad1 0x23de05988f702b9 0x288e156878312c9 0x16a23fec7fd13d1)))) (q (q (q (w 0x42c18d4a258582 0x274e3ed89d28637 0x174a236c11308d9 0x134c2334a278706) (w 0x15f42d34a29899e 0x28ae28688ca8b4f 0x28b615b84f30bdd 0x1852517c5871301)) (q (w 0xc2a518c1df03ce 0xc2a519c25705a2 0x16ca51ac25705a6 0x28de2c18a2d05be) (w 0x2ca51cc13b02b1 0x21cc18045e58bca 0x28ee2c3859890e7 0x165251ec89d0dd1))) (q (q (w 0x247409b4a3f8b0e 0x1652520c25b1206 0x290e0ca88d109e6 0x283218dc0130635) (w 0x5c4eb4a458572 0x1a8c51449d79056 0x2436258890c948f 0x80610682010329)) (q (w 0x83626e85af1055 0x2926087810b0481 0x2a2106c4d90419 0xaac52440cf819e) (w 0x4c35e4a4b8e32 0x117235ec81f002e 0xbc1ae445d89b6 0xcdc1ae4a4d86ca)))))))) (q (q (q (q (q (q (q (w 0x1fd63fa8242949f 0x222528c1d70685 0x16c2101c20300ea 0x2902529c50f05d2) (w 0x249a52ac25b1322 0x264452a85950366 0x15ba52ac25b0b06 0xce41b24a578aae)) (q (w 0x1fd450e824094b3 0x28762a2854b0b2a 0xfca52dc0770dd1 0x1a5a52ec6a70cfe) (w 0x22c046807100ca 0x2360f5830280cb 0xfd20f5c1410499 0x121a1fac32f0136))) (q (q (w 0xa40364a5f89fa 0x1d4014c0890116 0x298609d824a8113 0x298e21c83d108a9) (w 0x164a532c55b0c89 0xfbc2aa4a6789d6 0xb542ad82d894d3 0x26dc10087f085b3)) (q (w 0x1482535c9790542 0xcf446e4a6d8d8e 0xcf4193834e91bb 0x29c6276853a94df) (w 0x16aa539c00d0cd9 0x4c5394a7589fe 0x12743c94a73802e 0x287650e888c94ef)))) (q (q (q (w 0x193e2e1864f0661 0x52253cca010f3d 0x13dc2cc4a7b83a2 0x174e19385d294fb) (w 0x263a53fc4b30ae1 0x294336498f83ae 0x160c4c885969503 0x2a1645c89a89507)) (q (w 0x2a1e26f83c10a6d 0xeba400c3271001 0x2104281833b0322 0xebe43284848323) (w 0x29fa536c4df14d9 0x233a426c4eb109a 0xa2c0654a898aae 0x16cc4c788ec9517))) (q (q (w 0x229a476c2df0b6a 0x116c2498a8d864e 0x2a4605a80c8951f 0x264a46ec04d11b9) (w 0x166c2a285870366 0xd424c9c9030b2e 0xf9429d4a938cae 0x2a5e4bb83f8952b)) (q (w 0x241a369c0ff0da5 0x123c2344907856a 0x29c5404a9988b6 0x2a6e1f284549503) (w 0x159254ec40707ed 0x2b445b497d92fa 0x27445b4a9f862a 0x28cc4bf4aa1862a))))) (q (q (q (q (w 0x98c43d497f8616 0x28ce04e83f890f7 0x16d2551c89f0469 0x7640714aa58a1e) (w 0x1b542b34aa78b6a 0x12442334aa99082 0x2ab61f584529557 0x38a557c07901c5)) (q (w 0x8d21d9c4550766 0xacc2cd4ab18142 0x2ad615985969567 0x2ade09782630491) (w 0x2aba55cc6d70acd 0x29345274abb8872 0x2af62c188c2949f 0x2afe18c831511b5))) (q (q (w 0x25a24a3c9470d51 0x2b062ab858305d2 0x1aa2561c54f1185 0x189c11a4ac58c62) (w 0x3e422a4ac78d9a 0x2b2e27584749593 0x28ca566c0f708a1 0x8f423a4a33862a)) (q (w 0x2b46215844c959f 0x155c2d78a510b65 0x36425f8a6314a3 0x155c2c18a890ade) (w 0x2a843d340d98876 0xe461c8859a95a7 0x299a56ac1cd0a61 0x1b641814ad78b06)))) (q (q (q (w 0x28fe2758a3e8db3 0x2ae256cc439089d 0x2a8c1fc4ab990d6 0x2b2621d8ac89547) (w 0xd8a56dc1f10a4d 0x9942b8436382de 0x2b7e15c888095bb 0x2b862c182b91309)) (q (w 0x2aaa571c11308f5 0x56a555c319062a 0xf941b34ae58276 0x25f64be83fe95cf) (w 0xffa574c64b0605 0x285a575c3170b46 0x28aa50bc467082a 0xc5c4ed4a2b886e))) (q (q (w 0x156c49d49db8632 0x1ef42bc859f0ffe 0x183a49dc4fd0856 0x1d8c4fa82ff04ee) (w 0x2bac164460f8fda 0x18e409f81e70602 0x5f430986190bfa 0xfe22fec1c50c1e)) (q (w 0x24ec33185fd0156 0xc5418b84850912 0x17f639f886b0632 0x96409786b911a9) (w 0x127c248878f0fd2 0x210445c83ff0bfa 0x1b5c36a864b10d6 0xc5418b85650dc2)))))) (q (q (q (q (q (w 0x17f63de8aa10f4e 0x183e2ad82e704a9 0x235235cc2590485 0x22da3b1c259025e) (w 0x1ef45008093062a 0x17f656985fd0fa2 0x90c46ac2ab0e45 0x95c1138093012e)) (q (w 0x17f43fd493b8f7a 0x29341ca83368bfb 0x8a41204ad386ba 0x7e443c4aeb825e) (w 0xf601e831c90f3 0xede1ae8367076e 0xd3a576c037066d 0x2bbe4d4833d029e))) (q (q (w 0x2bc61c7840706e5 0x6bc579c0390269 0x153457ac47508e6 0x2bde27588810b26) (w 0x4fa57cc2b90e41 0x7162428489038a 0x28ea1eac3d5135d 0x6524d7c195054e)) (q (w 0xb8c16e88d114fa 0xf441ed80129477 0x299616f8a6494fb 0x164c0da82810329) (w 0x3435e4afb8b2e 0x1b9411a46bd903e 0x7641de83428dcb 0x1d4c3b1876e83b3)))) (q (q (q (w 0x16a257ec49f0922 0x1e022a1c5430dea 0x15640e74aff856e 0xa1c4d84b0184b6) (w 0x654335845d050f 0x1dcc08081290286 0x9440a48559044e 0x90448e82430ab2)) (q (w 0x4043b98b0111a2 0x2a24d8c25b044e 0x96c1138243123a 0x2c0446889b1001e) (w 0x264a4d8c1010ee6 0x2c0446889b1084e 0x264e12d81010ee6 0x4c40ca82dd0e65))) (q (q (w 0x2c0446882411326 0x96c11387730202 0x26c620085729327 0x1452580c25b0ab2) (w 0xb440f549939326 0x41419e84889607 0x264c3c04b058212 0x2c1e27f84869327)) (q (w 0x41425a8b098ef2 0x11aa585c48d0212 0x2c360848103064e 0x280e08181051405) (w 0x280c3a984b71611 0x4240828b0b0ed6 0x22e4370860b091a 0x5b44bf4b098daa))))) (q (q (q (q (w 0x95c3b981010252 0x5b63c08a05055a 0x40c082804b02b1 0x1dcc08086d30df6) (w 0x181c36e856692ff 0x95c0b6875312fe 0x1e0424689930efa 0x137c52f853682db)) (q (w 0x414584876f08d2 0x1a8c24681090206 0x297e36a88b90dae 0x12344c985670ef9) (w 0x28b427e8a649617 0xf9452f8785090e 0x7740f8876b0ef2 0x182c45c894b1406))) (q (q (w 0x41458586e10daa 0x123408487730202 0x5b60b6875f0f02 0x130c3b78b0d0ed5) (w 0x1b5c351848d096e 0x9044c8878494bf 0x1dcc080812f1612 0x2c2612c8781044e)) (q (w 0x1dcc08089910bdd 0x13fc3c24b0f8f02 0x11a426f8b0f090e 0x297c3bc8b090ede) (w 0x1b5c36a86a31172 0x42408181051616 0x5b43a98259091a 0x1d7c500878082db)))) (q (q (q (w 0x65422e890494bf 0x1dcc0808129025e 0x89c14082409613 0x2bfc1204b0b84b2) (w 0x2445848b0b032a 0x94c0e787730202 0x1fd257fc259044e 0x5e458581950356)) (q (w 0x2bfc335812d0056 0x9440e782530286 0x5b411387730202 0x13ac3c0402b84b2) (w 0x404468878095ff 0x89c1208b098ee6 0x72c0ba4b0b84b2 0x504587c24b0397))) (q (q (w 0x2c2e12c816d1616 0x2c4612582e30e65 0x23c3354b138282 0xb7412582890286) (w 0x4a458981950e66 0x15145858035047e 0x89c3b981010056 0xb8c125402b84b2)) (q (w 0x90c584823f8282 0x1ccc0158259044e 0xd8423889ca8057 0x1bec1f480870a6a) (w 0x1043b583390ef2 0x280c24481f103de 0x182c45c894b02b2 0x16f42b486e10daa))))))) (q (q (q (q (q (q (w 0x1d4c0848103020a 0x2bf4015816d14be 0x7440e489930efa 0x1e14113824503a6) (w 0x21e0e78b110ab6 0x1bec1b083e90ef1 0xc8c19c84ff03a3 0x121c020804b0ed6)) (q (w 0x56450183f90912 0x1b54305886b1172 0x4142b386e10dae 0x1e1424f81090206) (w 0x21c04981cf0ab6 0x1d4c0b689930efa 0xce40e840878056 0x7bc020876b0646))) (q (q (w 0x280c1fc848903e2 0x21ac45c894b02b2 0x1b8436b86d50c16 0x40c082849f0ace) (w 0xac3a9816d0212 0x21c04982570ebe 0x11a20e8c9930efa 0x143c532447189be)) (q (w 0x288450147338f02 0x27e457f876e9443 0x1bec1f4853509be 0x7c40f784fd0ef2) (w 0x22e44a5848703ba 0x41437086d50c16 0x297e3be81090206 0x17043c287330ef1)))) (q (q (q (w 0x61c3b981010b7a 0x15a452f876a8e67 0x1d4c0b68afd1442 0x1d7c39981d10056) (w 0x264c3be808704ae 0x264c24f877c810f 0x1e020e8c02b0ea6 0xac3a9825712fe)) (q (w 0x1df42b486e10c16 0x14ea399c1d11326 0x1d7c0f8877907d2 0x252c0ee816d0e66) (w 0x12c37d8a210ed6 0x15a4370860b02b2 0x1d4c0e88103020a 0x5b64c9877d0056))) (q (q (w 0x7c43bc8aff13c1 0x5b426f87330ebe 0x182c4a586d70d46 0x264c3be85690dc2) (w 0x5b6015875303a2 0xfda043c0871611 0x6cc4d243e99572 0x9043b981010bde)) (q (w 0x2ca399c227010e 0x1bec2f48a218096 0x25e4369860901ce 0x16ec3af877912fe) (w 0x24c39987850b7a 0x89c3b981010486 0x1d4c043816d03a2 0x1e044c9877d0056))))) (q (q (q (q (w 0x5c006866a8057 0x108c20e84370dda 0x1de42ad8853146e 0x16f42e087850f02) (w 0x264c3be87730202 0xaa043c08702da 0x1d6c043875f04ae 0x21e098892a8057)) (q (w 0xa6a080c08f0511 0x13042b8416d8c6e 0xa6e1ca833483a3 0x18260848105160d) (w 0xa76131829d15d5 0x2c32335c0e90165 0x1dbc4d486ed9176 0x41425f84b30ed6))) (q (q (w 0x8ac1264105891a 0x1cce20085768df7 0x16ec198864d0cc9 0x164c2758779095a) (w 0x1e040c080010ede 0x12442b340018af2 0x1d5c49a889b0dae 0x15942b380010056)) (q (w 0xe24204889b0dae 0xfdc1fc8935082a 0x42408386cd013a 0x24da000c02b0eae) (w 0xa2c4574181882a 0xe740db84f8895b 0x6000877c8c9b 0x1d5c00086271269)))) (q (q (q (w 0x24d43ab40018056 0x434086310056 0x1004582876a8003 0x28411c86271172) (w 0x41c14582b30e2e 0x15cc01587570206 0x40e246825f0ab2 0x198c3c286ad0c11)) (q (w 0x42408385790b06 0x182c4bf4239891a 0x12ec3a98b050d6a 0x1234000825f0f02) (w 0x278445288f28c13 0x182624686090ede 0x12e44f08ac51269 0xac3ab86090ed6))) (q (q (w 0x105426f848d0002 0x40c11c85970b2a 0x97c2b881050ef2 0x1d6c3c080010ab2) (w 0x8e621385968207 0x1dbc3b586ed1609 0x15c424684bb098a 0x1de2304c55904c2)) (q (w 0xc9c258876f09d6 0x164c200876b1406 0x15e41fb83f9082a 0x18bc36686070cfe) (w 0x27449a86270c5a 0x156408481070ade 0x1e043ad86090ea6 0x41e01587570002)))))) (q (q (q (q (q (w 0x252c302889b1269 0x1234082877903e2 0x1d6c3048753020e 0xac3ab81030ebe) (w 0x24b41b040018002 0x7ec4ae402b813a 0x4161d884568207 0x38a083c57b0cc5)) (q (w 0x1ce039810985c6 0xfda0fdc22b1301 0xe419a43b1913e 0x13c41f0853a8073) (w 0xe4621183908c13 0x2bb2332c2b31139 0x12444d346ed8726 0x1d4e24889988e2f))) (q (q (w 0x27723abc4cf15e1 0x12444fc475b891e 0x1dae12b890e8ebf 0x13a23b7c4ab13a9) (w 0x96c54144e9899e 0x1bf604f86fc8ee7 0x642032c0f300c9 0x156c47640f3885e)) (q (w 0x1de61c28a268323 0x3ca3bec4b315ed 0x100406c40f38786 0x1e7402c870e81b3) (w 0x2a0402986fe8f03 0x1c2e248870a8f0b 0x33a457c1291409 0x236a067c007001e)))) (q (q (q (w 0x109c56f48bb88b6 0xc6e00b831a91b7 0x35a476c49f14ed 0x159a326c59b0c9a) (w 0x48c11b47078e0e 0x193e000864e921f 0x24b62ac82610ae1 0x83e279820f0a75)) (q (w 0xfdc44fc89f0475 0x164c2ca84150516 0x2407b80c0926b 0x272c09b80d501ae) (w 0x161421088948013 0x35635989a88183 0x19743528aef08d5 0x23cc33b867d1172))) (q (q (w 0xe542cd442188b6 0x24de12d8886872b 0x11cc23a83930071 0x2a1a426c4eb109a) (w 0x5741a8846903ba 0x252e303865d0d4a 0x100a4aec4c11259 0x25e6228845307ca)) (q (w 0x12124bfc55b13e1 0x264e22d8981867a 0x19ba4d3c9c9105d 0x156c2aa466f9026) (w 0xadc2cd49c98b06 0x108c33749cb89e6 0x2bec4e049d5883a 0x10cc465850f036a))))) (q (q (q (q (w 0x214c2c984f10cde 0x1dc44098a2b13aa 0x150411b450f8b06 0xffc19f88cc93ab) (w 0x1a6c21849dd8002 0x16ec29149e18c42 0x66409349f189fe 0x3400b80188333)) (q (w 0x114200cc70d0026 0x109c2cc4105820a 0xf84212845293f3 0xb4c12e824a9407) (w 0x28de16d8968944f 0x18c452fc6a30db5 0x2742b386e10dae 0x149c0ce84e894ef))) (q (q (w 0x89c35c419d8a42 0x236077808c8d73 0x1692377c6ef0b55 0x372541c57b085a) (w 0x10bc4424a8781f2 0x20fa55cc001085a 0x13dc2c9483f8446 0x43734ac58aa6)) (q (w 0x22d600088b48dcf 0x122e1c0010b85 0x42e340058002 0x174600085d08b8f) (w 0x173a2e4c0010b91 0x430a45cf8002 0x185e00086168c2b 0x1732308c0010c21)))) (q (q (q (w 0x430645cd8002 0x61600081848c1b 0x27d2442c0011109 0x451849f58002) (w 0x273e00089ce9463 0x1b92466c0011199 0x4c33640018002 0x2b7e2e786148dcb)) (q (w 0x139a575c09d11d5 0x116c45d84690716 0x5041284aed8236 0x16644d785450a9e) (w 0x9440a08194935f 0x2bbe2a2854f0b0e 0x2bc609285cf0bed 0x17ee30885fb027d))) (q (q (w 0x1f3457bc5571195 0x10bc2d54afd8f9e 0x2c1622d8a8c95ff 0x2c1e27883dd0a61) (w 0x14ea584c09307d1 0x2c361f28b0b89d6 0x5d21cac3930729 0x164a016c177005a)) (q (w 0x245c2334b118a9e 0x6d40d6830e922f 0x61c0c682bc835b 0x2c4e12c8902831b) (w 0x92c3b2814111c9 0x16e616f85b891cb 0x2332558c2931561 0x13744c34b15864a))))))))) (q (q (q (q (q (q (q (q (w 0xc161828b1789ae 0x2c663e382d30e91 0x2c6e40f82130f31 0x135c26c83e50a61) (w 0x135c26e8594963b 0x11cc01c8474963f 0x2c8626d84d706ee 0x2c6a591c35708e5)) (q (w 0xfa258dc497093e 0x12e423a43e9813a 0x5544a88113100e 0x2c82592c4db09ae) (w 0x2bcc132857706ae 0x12cc23984750a62 0x136c26b84d90316 0x2c9e58e8b2086af))) (q (q (w 0x44c23c83231359 0x1b7c30588ef02ba 0x136c26b85670dc2 0x2c9c25a8807009e) (w 0x85c00c879903ba 0x2c6c1bb837d06f6 0x2c5a1abc3571046 0x9343e349ad860e)) (q (w 0x2ca62ad87c6964f 0x22ca595c4d90c8a 0x284595882b0b76 0x164c39487b1082a) (w 0x135c26e82b3055a 0x2ca42d84b2b8936 0x2cbe26c84dd165b 0x3fc1868b2b104d)))) (q (q (q (w 0x87418289ad1046 0xd5c40f818f0316 0x1cca07fc7991026 0x1aac592421d8972) (w 0x1cce27f849b0916 0x22e411a85411301 0xfdc34086770c62 0xa2c10e88070142)) (q (w 0x135c2c98415163e 0x1ca427f849b09ba 0xacc15683070f62 0x207c3cc8827163e) (w 0xd5e40980ff06ae 0xd5c41585570b61 0xc1426c84dd01fe 0x13641828b2c81ff))) (q (q (w 0x251c234435789ba 0x209c5118b1e928f 0x29840aa4b25831e 0x7742b386e10c16) (w 0x3fc08d8495060a 0x2cae59287b10f32 0x55a598c401100d 0x26a400c86b5009e)) (q (w 0x77440f8975042e 0x12541be837b06ee 0x13220abc79901fe 0x15c40ab85190802) (w 0x15642b9824b0276 0x117c1828b2b1046 0x1e6459287b10236 0x3fe4d687c701fe))))) (q (q (q (q (w 0x18c442489390469 0x2542b186e10daa 0x288c15987b10e52 0x63c26e85950516) (w 0x2c6c27f882709ae 0x3fc109881f0b76 0x23320abc3571056 0x18402e840d078a)) (q (w 0x1b1c06580c910c6 0x158c37086dd0be2 0x1ec4394809501d2 0xa2c51182b3082a) (w 0x63c26e85950b26 0x209c3f784d7099a 0x84400c81dd02ae 0x13fc1bb837d06f6))) (q (q (w 0x84c40f85bb1636 0x1761ab882b01fe 0x123424c8b310aed 0xfdc46b835082af) (w 0xf240268415067a 0x1ca404a8401100e 0x15643e3415782ae 0x55c1abc573060b)) (q (w 0x164c59282b30f62 0x209c02e8823163e 0x84400c84d709ba 0x26b41bb837d06f6) (w 0x6607f8213103e 0x164a02ec8c702b9 0x11ca07fc4d709ba 0x62c0abc47515e6)))) (q (q (q (w 0x261a1e2c4db09ae 0xf14409440d8516 0x235e0af8474918f 0x24e61b283e7043d) (w 0x135c26c83eb0a61 0x62c4c3c2190436 0xa2c58b49a9831e 0x1f6c0ee8303135b)) (q (w 0x19ec23a4b178032 0x135c0c9818f1026 0x176436a467b89b6 0x209c4fc87288bb3) (w 0xa2c595c2931637 0x1582598c4dd05fa 0x10ac4be45d98bb2 0x103417e497d8672))) (q (q (w 0x1f6c0ee84d709ba 0x110c015440d8032 0xac3c889388057 0x62c12582590f62) (w 0x92a015c019031e 0x1034160802b02e2 0x1b8436b864b10d6 0xcf42ec402b8aca)) (q (w 0xac403849d081b 0x10ac2ce855f0aba 0x3b458d402b92fa 0x110e14584d709ba) (w 0x14f42aec3fd0909 0x125c27f88450b56 0x1f6c3868215103e 0x176642488b90032)))))) (q (q (q (q (q (w 0x1f6c0ee84430601 0x7742ec82fd0032 0x1b8432580190fb6 0x6c0d180008887) (w 0x2ec3d8863f0476 0x38c06f825900e2 0x125c4f880ab0496 0x1c343948215103e)) (q (w 0x133407380ef01d6 0x1d2416281dd0fde 0xc0c16080190fb6 0x68e00c87db03ba) (w 0xa2c26b84dd1655 0x1ec412c824a8c7f 0x110c16081a30c7e 0x192c31886c70f8e))) (q (q (w 0x643ed86e10dba 0x2ca4415402b8056 0x159436a802b0347 0x11cc0c085988057) (w 0x135c26e828b104e 0x884593418189b6 0x11d4089816b0466 0x135c0c082fd0582)) (q (w 0x192c01581dd09b6 0x1b5c43586e10c62 0x60600c87db0aca 0x27c44cc84e30bf5) (w 0x1c3410a881f09fe 0xb1431f830301de 0x52c0ee84cd0586 0x1b5445c86e10c96)))) (q (q (q (w 0x1f6c2b286dd0d8e 0x20aa119c4910032 0x137416082330b62 0x109c2cd423389b2) (w 0x2cc2221c729104e 0x192c0ee84d70466 0x643ed85650dc2 0x60601581811026)) (q (w 0x964119c22704a1 0xac0c087b10f8e 0x67c0d284688057 0xc9c59088128303) (w 0x201c36f88ef069a 0xf0424e833d0ace 0x207c58e8531100e 0x135c26c802b0b82))) (q (q (w 0x15ba015c0190fb6 0x8ca31fc5930882 0x22c435642338ab2 0xac4968822908b) (w 0x216c17e402b8f8e 0x24e611188b490b7 0x135c1bb8475066d 0xac4d4497d89b6)) (q (w 0xc9c45d402b8032 0x2c6e08c815c9353 0x2c762ad82e712d1 0x136426e82c11659) (w 0x1f1c17387489643 0x14744c94b27965e 0x1a0c4d449119222 0xcf411987b107fe))))) (q (q (q (q (w 0x46c4a589608d07 0x136412d87b100a2 0x204c22d8799091a 0x14644ba833d0966) (w 0x63c00c818b0436 0x3e43a4494b8056 0x1f1c4a5842b08aa 0x86c29782190ada)) (q (w 0xac0c780190316 0x3e44ac84209297 0x1a0c2158749064e 0x1e64246894b0f8e) (w 0x12cc409852f0432 0x62c10d851912ea 0x14be015818f0032 0x23ca341c2330f61))) (q (q (w 0x21ac41380ff082a 0x201c24689810d5a 0x12ec409845b098a 0x14bc260881f09fe) (w 0x3fe593882b0056 0x2c5a297c54b0481 0x15a4370864b01d6 0x208c2de802b091a)) (q (w 0x20ac00c87db01fe 0x230c41348f3964e 0x23cc39484dd1297 0x854138824a91e7) (w 0xc0c16080ef0e1a 0x192c0ee89ad05fa 0x16f424685630dc2 0x3fc4118b271056)))) (q (q (q (w 0x23cc01580190fb6 0x5cc4cd85d891e7 0x23cc10f821b00fa 0x63c0c585630daa) (w 0x208c2de802b091a 0x20ac00c87db01fe 0x522015c7c7164e 0x235a01dc03b02c6)) (q (w 0xac26d84d702ca 0x58e2ad85ae81ff 0x1e6407fc0ff1025 0x110a0b9c49f0922) (w 0x135c36c87690516 0x643ed85bd03ba 0x14bc129421f82e6 0xa2c16087b10f8e))) (q (q (w 0x77436c8301043e 0x57c0b086e10c96 0x207c10a870d01de 0x4ec07f899909fe) (w 0x158436a88b90056 0x643ed85bd02e6 0x46c4a587b081ff 0x214036815509ba)) (q (w 0x4ec3cc874901f2 0x1584370860b03ba 0xfac3ed81730b7a 0x6410c803b0436) (w 0x1c0c58377007e 0xac0c780ff0292 0x12d44be847a8077 0x144403803b1026))))))) (q (q (q (q (q (q (w 0x56c0c5821b09ae 0x44c0c78149000e 0xac09d879902aa 0x1584370860b03ba) (w 0x643ed80ff0b7a 0x2c9c415400782e6 0xfba003c0070077 0x24b43e3406d8122)) (q (w 0xac0b280071046 0x26a448d88e081ff 0x123425989751026 0x208c015813b03ba) (w 0x86c28c8799000e 0x6407f818f0316 0x63c00c898682c3 0x660b0818b01fe))) (q (q (w 0x29a20b0c4a10841 0x137400c87b1044e 0x52400784db06fa 0x63c07f81470ab2) (w 0x1e00388230056 0x6647086ab1331 0xf04403840106b9 0x149c1918339068e)) (q (w 0x22e436588bb0eb6 0x1814301860b0d46 0x13fc2df849b03e2 0x13640038533103e) (w 0x250c403402b89ae 0x7c4015815d00a2 0x1c299881f0936 0xae08d84d709b2)))) (q (q (q (w 0xac106863f104d 0x97c3ed84d709ba 0x9843cc89290f62 0x24a413088c70ab2) (w 0x10ec2d7402b8f8e 0x3fe26c84dd0aae 0xac3e385590ae1 0x7142e785fe8057)) (q (w 0x105433f8800828f 0x44c11d41658e52 0x112458c831082e7 0x135c2c980070ae6) (w 0xfba10dc30509ba 0x8cc2aa8149001e 0xdf40c784dd044e 0x63e01584bb09b6))) (q (q (w 0x22fa10dc21b104d 0xdec10fca510882 0x135c2c9802b0982 0x174c356423389ba) (w 0x20ac27f84151326 0x135c26e85930466 0x201c25d8813091a 0xac260881f098a)) (q (w 0xc1604e88b08467 0x2602119c233104d 0x8cc3cc434790fe 0x26a409d86828467) (w 0x196430586a302b6 0x1f1c193834d0cc2 0xfac386804f03de 0x86c3ed848d067a))))) (q (q (q (q (w 0x12cc40989750466 0x136429b83c10056 0x13e00384d7103e 0x1d221bbc40106ad) (w 0x59432440ff81fe 0x164c14584270606 0x7c426b84dd163e 0x8cc10d87db009e)) (q (w 0xddc2644165904e 0x1464119814b0056 0x26744394377809e 0x20ac3e384ff0e66) (w 0x13c0f8833d01fe 0x12e4403821b0fb6 0x3fe119802b06ee 0x209c415821f0b25))) (q (q (w 0xdec26e80ff0b7e 0x146410d87db09ae 0x59440340ff809e 0x59640983570802) (w 0x16fc41585570419 0x87e027821b0fb6 0x2741bbc5e50605 0x1f1c0c787b1135a)) (q (w 0x201c02883570ad6 0x10ac10f81650972 0x13c0f8802b01fe 0xae119821b0fb6) (w 0x135c26e84270b25 0x257a07fc827009f 0x196c50c41659192 0x3ac07f8728831f)))) (q (q (q (w 0xae10d87db0056 0x3fe015825f0f8d 0x13c15e825b0f8d 0xac58f81930316) (w 0x24ca015c82701fe 0x13e26c84dd0ab6 0x1b7c477833d06a1 0x201c386804d0ace)) (q (w 0x12341e083e507d6 0x135c26c85330a6e 0xac411881f000e 0x27419388b081ff) (w 0x86e21683fe8327 0x57210fc8b50911 0x71208bc11703ce 0x11aa119c45b07fa))) (q (q (w 0x199a08ec11d065e 0xd5e2e4842d085e 0x164a1bdc42f06e5 0x2743bb437d882a) (w 0x4d423c832307df 0x62c4fc82b90f62 0x12bc26d84d709ba 0x3fc01588230f32)) (q (w 0x183416185a68317 0xe8c09e83cd0ce6 0x204c3ad875309c6 0x27c443183870316) (w 0x212445c84cd09fe 0x15a436e86c70daa 0xac41185bb095e 0x15c07f879903e2)))))) (q (q (q (q (q (w 0x39c0758729000e 0x3bc386880707ce 0x13843bc85288317 0x158e1d183fe8887) (w 0xf142b5c2b913f1 0x15aa1e2c4d709ba 0xf122b5c4d709ba 0x1ec408d88130996)) (q (w 0xd14028815d0ad6 0x146407587290316 0x12bc2b486e10c16 0x7c401588230b76) (w 0x22ca0c5c0ff0f32 0x16643948415012e 0x208c26b84dd13f2 0x62c181828b0056))) (q (q (w 0x12bc2b486e10c96 0x7c401588230b76 0x62e41380ff0f32 0x2541e2c9d90b25) (w 0x1ec458f82b30e52 0x132e26b84dd164a 0x209a1a9c05106a5 0x21ac0c587db0996)) (q (w 0x1e6425785690dae 0xac41180ff0b76 0x1ca42b587b08317 0x176613a883e8ba7) (w 0xb042e081f105f9 0x21ac2658b2f0fb6 0x1b8436b828b0c96 0x3fc2578567163e)))) (q (q (q (w 0x20ac01588230f32 0x149a0c5c8270316 0x1b1c265c0ff09fe 0xac41185690dba) (w 0x18362bd895e8bcb 0x8ea31fc84901fe 0x22144668099023e 0x27c204cc7ef099a)) (q (w 0x158c04c811f870e 0x1ca42b587b10bca 0xb1407f80eb05e2 0x210437086310586) (w 0x1b5431f86dd0d8e 0x26601588230ad2 0x15ae14882950ba5 0x158c2b5811f1109))) (q (q (w 0x18fc04c83030996 0x1b7432588410d8e 0x13342b486e10daa 0xac41180ff0fde) (w 0x208c24b82c3058a 0x20aa04cc0ff0056 0x29d204cc0991642 0x3fc2b286d51092)) (q (w 0x26401d802b1046 0x21ac04e83c48133 0x2c943d885650dae 0x137404c811f8fb6) (w 0x209c015882309ae 0xac24b88228133 0x17ec24343c581fe 0x284c27f895f0a7a))))) (q (q (q (q (w 0x22e40a580ff099a 0x159436a83c51092 0xec01588230316 0x47c07f81ed03ca) (w 0xac41184d709ba 0x1f1a01dc099104e 0x170441587db009e 0xac411803b0b76)) (q (w 0x25c2e9403b81fe 0x974188404f813a 0x39c07587db0133 0x1742003c18b000e) (w 0x106c00380b30042 0x10b431183730d2a 0xec3f784cd085e 0x2cbc41540078712))) (q (q (w 0x1e413804f000e 0x15ac14781e51571 0x1f6c07582ff0602 0x1d2434a82d30836) (w 0x1fbc266842f0c46 0xb04413803b01fe 0x136426e8162823f 0xe2408f800682c7)) (q (w 0x192c02788b71166 0x208c2b486e10bd6 0x58c415842d0056 0x1f1c01d842b104e) (w 0x16ec0d1820c800f 0x3fc0158823000e 0x24d2003c03b0856 0x11d43d88113013a)))) (q (q (q (w 0x123425188130cf6 0x135c26e8827000e 0x3fc015882309b6 0xf9c20140078316) (w 0x14a2015c45308a2 0xe14290403b870a 0xb141618614809f 0x266169809881ff)) (q (w 0x2aca08fc3a906e5 0x180409f4163884e 0x257c29e84868317 0x71c24341a389fe) (w 0x1a4420d41c78386 0xa3e217820d8c3a 0xe9429343c5953a 0xa5407f44a3875a))) (q (q (w 0xb7414444cb8dc6 0x65400b80bb0b1a 0x1d403b866d0546 0x1c3aa822700e2) (w 0x135e21d897e899b 0x185226cc36d0835 0x173c0e18275033e 0x26fc371815b02ba)) (q (w 0x182c26dc0ab015a 0x82c04d84dd8dc2 0x1b7436385c103e2 0xfc53d45698ace) (w 0x3dc30782e701c6 0x9ec13b82fc8ad7 0x13742b3458d8c3e 0x163436684d50136)))))))) (q (q (q (q (q (q (q (w 0x1b54370864b0b9e 0x137622d809b0ace 0x26fc3718275139d 0x1c5c0558117027a) (w 0x137418b87ed153e 0x1b5445c86e10c16 0x5b226ec0970ace 0x1b8c2e782750302)) (q (w 0x5b622d80ab137e 0xfc413fc27f081d 0x139c2bf84670d9a 0x174435d845b13ba) (w 0xfca2bfc8410136 0x22d22e9c32b142a 0x2b408b815b0afe 0x15ac3a7457f8136))) (q (q (w 0x179639787cd0fce 0x1c7c398860f0e29 0x4ec2f284270c47 0x39c058845302b6) (w 0x187c13d827705f6 0x16f4305864b0442 0x9e405582fa8163 0x9f6205858104fa)) (q (w 0x9f436683e50161 0x182c325857f0856 0x116c2e9822d0dc2 0x173c36b886b0d46) (w 0x159c36a809b0b92 0x1b32058c0970b7a 0x60e26a81830c26 0x26c11680050162)))) (q (q (q (w 0x2c62b386d508b6 0x1cac4698abd1385 0x1c5c1d4850a84fb 0x27b43af814d1332) (w 0x16060e086bb0d7e 0x105426f82b90b35 0x279455587230ff6 0xdcc2168a128bcb)) (q (w 0x266426885070c2a 0x16044f6875f029a 0x79c2e885cf0d76 0x22e42f2814d83be) (w 0x26c04b86d51092 0x21ac351845b0ba6 0x29120efc5670dae 0x10ec3f341e7884e))) (q (q (w 0x10e44eb45818e9e 0xae4429889d0ea2 0xf9422985810c27 0x266409d86230b7a) (w 0x5fc17d850b01ce 0x88430f827b04ee 0xdb420284090d9a 0x173c34c86bf0836)) (q (w 0x105411688b90ba2 0x1b8432585bd08b6 0xfdc1c483150daa 0x1b5c43583f9065e) (w 0x102436645818ace 0x173c34c858d0836 0x53c4cc458d8ba2 0x163231fc4d113e6))))) (q (q (q (q (w 0x8b4370864b0b02 0xcbc1fb8389062a 0x116c36b886b07f2 0x27722c0c5670daa) (w 0x140c1837313fa 0x160420b865b8ba2 0x1b5445c884108b6 0xfdc1c48315045a)) (q (w 0x1b5c43583f9065e 0x10ec2b545818ace 0x227421c8a728ad7 0x3dc15c80c112f2) (w 0x157c3cf8667800e 0x1b5c43583f7082a 0x53233dc7370ace 0xc5436a88491172))) (q (q (w 0xfe419783f70712 0x1a0e2b386d710d6 0x196e45c88410cb5 0x16322c0c5190b01) (w 0x8b432d841704fa 0x159c370864b0daa 0x196c20b858c8d2b 0x160434a85c10b1b)) (q (w 0x1b84325822d08b6 0xfdc1c483150daa 0x1b5c43583f9065e 0x7c434145818ace) (w 0x1a6420d45818b02 0xffc2e88a9d0d2b 0xe2418a86d51082 0x1b5c43583f707f2)))) (q (q (q (w 0x1b8e1f283608d57 0x1d2a13ec5c104f9 0x270c386c7c909ae 0x1c9238bc5c111a6) (w 0x10142de89790c26 0x196c2c680e701d6 0x1b54116855f0166 0x105437085eb0c96)) (q (w 0xfdc1fc8389062a 0x184e2b386d710d6 0x1c241f580f908ad 0x146434185b70c26) (w 0xcbc1fb841508be 0xc9c3a1855f0806 0x116c36b886b07f2 0x7c42c646138ace))) (q (q (w 0x116c30987171012 0x1b54370864b045a 0xcbc1fb8389062a 0x1b5c43583f9064e) (w 0x196a2c0c5810ace 0xe2418a86d5082e 0x1b5c43583f707f2 0x19ec38d458d8ace)) (q (w 0xfe4197845b0b1a 0x8b42b386d710d6 0x2a0c10646138b02 0x22e43ad84ff067e) (w 0x1e7a33dc6d51092 0x1e84341c43b12fe 0x1e6c38b867b0e53 0x8b422d858d0c26)))))) (q (q (q (q (q (w 0xcbc1fb8389062a 0x21ac1fc87370f2e 0x16043c585670dae 0x188c0f385b68b03) (w 0x25c049845f0162 0x4ec2de85190b02 0x142c3af89990226 0x187c0be817f09ce)) (q (w 0x102c1f986cd0442 0x1b84305857f080e 0x1aec2e785bd0a32 0xdc41b685d10d7e) (w 0x25c26e85e50cb6 0x174c2c0809b1172 0x116c36b886b0d46 0x2c62b386d5045a))) (q (q (w 0x2c2205c05114dd 0x2c62c0851903be 0x13740f887f30299 0x116c2e980b104fa) (w 0x1b5c351886b045a 0x159c36a88491172 0x2c62c0809b012e 0x1ff20a6c4d30305)) (q (w 0x1cda0c1c2b9084e 0xbb42af818301ee 0x1c6c049845f0f3e 0x2c60588581012e) (w 0xb4c12581dd15c9 0x1d3c12b89ff13be 0x1f3a0efc7cd0fc2 0x16b412087e304ae)))) (q (q (q (w 0x56c0ae84830226 0x227421c89d282b7 0x65226ec7dd12f2 0x1b2416b89cb0022) (w 0x1374502830f0f92 0x1cea285c0070572 0x29c052850b1412 0x1d7c08982470482)) (q (w 0x56c0ee81f313da 0x1aec2af82b910a6 0x95c498415b8442 0x7ce38f872113fe) (w 0x3c40ef845f02b6 0x2a620adc0b301ce 0x54c0fb89990a3e 0x25bc26e415182a2))) (q (q (w 0x214c49882570fc6 0x24c450480f70572 0x29428541538572 0x283c36883e700ae) (w 0x1f3c381811301f6 0x1eec39d87c103fe 0x166c26f81530ebe 0x117c2af82b910a6)) (q (w 0xd8202bc45f03e6 0x277c1f38217098e 0x1c443a785b713fe 0x15c3e6884f0fc2) (w 0x10402583cd02a2 0x9cc0be817f02b6 0xc8c366861f04f6 0xfe420a8409082e))))) (q (q (q (q (w 0x117c116855f07ee 0x1b8430585eb0162 0x102c19c88491172 0xffc19f86df11de) (w 0x116c2e986d51082 0x159c36b886b0d46 0x2be202bc4050cea 0x24943664151855a)) (q (w 0x1b541f8840908d6 0x54e04986d70d46 0x56e29f827f0c3d 0x1cc438f89450e41) (w 0x44c51c860e82ff 0x1cf44f487e3044e 0x230c0bf41f38f76 0x56c36685790af6))) (q (q (w 0x1b54116815102a6 0x3d40ef41538ace 0x56e3f0874f0e5e 0x15c04b80ad02a6) (w 0x173c32d85f30c36 0x4742e985d10b8e 0x1b54058822d08b6 0x1a8c43586e10c16)) (q (w 0x1f8a02bc5670dae 0x54e3dd873d09ae 0x2a20bfc8c30e3d 0xd65008a05006a) (w 0x1c0c0efc3e708a5 0x2a7432d41f78f82 0x47436a8057045a 0x21ac351845b0ba6)))) (q (q (q (w 0x1f3a0ffc5670dae 0x54c4f7871f157a 0x213c186427b82a2 0x26ac3e6825713fe) (w 0x196c216827b0fc2 0x174c0ff8093012e 0x2c4116845b023a 0x1b5436b86a310d6)) (q (w 0x187202bc0570ace 0x106c3558691074e 0xfdc1fc8389153a 0x54a08ec6d710d6) (w 0x5444f441ff885e 0x102e561824684ff 0x131e50081510e3e 0x25c08988d50491))) (q (q (w 0x95c1fc846b0126 0x1ef418a83190fa2 0x1b5c02b86a310d6 0x1e7a02bc0b10ace) (w 0xab4498450b9112 0x117c1fb84150f3e 0x95c2b386d710d6 0x2c402b878d0f16)) (q (w 0x147c0498a788a3f 0x15c058878d0f16 0x109c4bc864c80af 0x16ec26e40b181fa) (w 0x8342af84051506 0x147e39087d9082a 0x19634b805300c9 0x120c307851f0fc5))))))) (q (q (q (q (q (q (w 0x27dc0ac80e70276 0xcfc3278021004e 0x1b8430585eb067a 0x21041ff83171092) (w 0xfdc1fc83890daa 0x1eec2b386d710d6 0x1eec11381510e7a 0x6762dd819c8aff)) (q (w 0x1f742c0c4b51615 0x19c41f383cd033a 0x105c074861d0e0a 0x1f5c36e86c70afe) (w 0x27dc3ea833f0fb2 0x5740ee84830bd6 0x56409d860f0fc6 0xcf43278021004e))) (q (q (w 0xfdc1c486e10c16 0x1b5442083ff062e 0x159c36b886b07f2 0x1f843dd82270e7a) (w 0x206c46d8830833b 0x15fe113862310a6 0x1c7c3e48ae10f9d 0xae4311458d8f86)) (q (w 0x16ac2c682270afe 0x120c0f882f305f2 0x5640ae80eb0276 0x193c010802713ee) (w 0x106a2f2c317067a 0x21242f2461381d6 0xe2420a884107fe 0x20dc113860e8bcb)))) (q (q (q (w 0x16ac30dc7cd0e9e 0x4ec24182f305f2 0x9c4fb815902ba 0xc5c19e864f0042) (w 0xfe40ce85e50712 0x1b8430585eb07ee 0xffc42486d710d6 0x6762b386d51082)) (q (w 0x1f7428f85bb009d 0x166c26f84eb01ee 0x1b743638849082a 0x1b5442083ff062e) (w 0x2ec032404f8e42 0x274421383e701a6 0xe0c1c680810e0a 0x1bc02783f30c9e))) (q (q (w 0xcf419f81dd0faa 0x5640ae813d0906 0x544089813303e6 0x177c305855f04fe) (w 0x176c36b886b0dc2 0x21041ff83170b8e 0x1c8439e85670daa 0x136a027c7e10fae)) (q (w 0x173c2de8a131462 0x67c16482fa80cb 0x664093817d02f6 0xae4213857e80df) (w 0x2062c682270c46 0x1bc0ac813b0c36 0x534027856900ca 0x173c00286390bee))))) (q (q (q (q (w 0x26c05580ad0b8e 0x8b40ce8093012e 0x1b84305864b00ae 0x21041ff83171092) (w 0xc4a027c5670daa 0x257a093c2ad04ae 0x5f63e485790b76 0x1f0c38f84eb1186)) (q (w 0x277c3e7419d824e 0x5f444441f38ea2 0x166c09387c309d6 0x57407381dd03e6) (w 0x193c010802713ee 0x1b8430585eb067a 0x21041ff83171092 0xab41fc83890daa))) (q (q (w 0x21ac1fb841510ba 0x193a0bec5670dae 0xffc18b82c9867a 0x26f21c6c3891082) (w 0x147e3e6874f04ae 0x8401381590276 0xfdc1fc817d071a 0x1b5c43586e10c16)) (q (w 0x102a0bec5670daa 0x58a205c2ad0226 0x5740ee827b033a 0x1cec38f80f50816) (w 0x182c17688491402 0x56c2b386d50dc2 0x5f40498097015a 0x182c02b804f05da)))) (q (q (q (w 0xdca027c5670dc2 0x193c0a68a19074a 0xff418a85d1000a 0x1f640ff861c82fb) (w 0x10bc4f3861c833b 0x7c417982f90102 0x20620d8691033a 0x9dc2d384810d99)) (q (w 0x834217861a833b 0x4ec4248081104a 0x1f540ef87048103 0x10ac04080eb01d2) (w 0x5641948315082a 0x84305802702ba 0xe240be89f701ce 0x1b7c47783f9153a))) (q (q (w 0x17ac11680570daa 0x1b5c43583f70dc2 0x1872040c04f0ace 0x7cc3e28691085e) (w 0xab442e81270836 0x4ec073851f082a 0x182c0ae81dd02b2 0x7da0efc5670dc2)) (q (w 0x77c074851f024e 0x39c09d81dd0102 0x9c4fb815902ba 0x8b40be83290042) (w 0x23bc30586d500ae 0x13c54e842b0dbe 0xc5420a86e10bd6 0x21ac1fb83f90712)))))) (q (q (q (w 0x106a040c5670dae 0x26c2e18691012e 0x1cc0354127880e 0x2ec05e8697032a) (w 0x9fc06980310362 0x1f8407b82b901ae 0x1d843dd873d0e42 0x67417f4031800e)) (q (w 0x28c40ac82c30afa 0x1ce2de84db0332 0xda41c084310062 0x157c20a8407024e) (w 0x13c21588490c96 0x1a6c05580970126 0x17dc36a8005029a 0x26c05685c70b9e))) (w 0x159c370860b0102 0x93c22d00ae 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6247244621162532862840330510303236),(2,26911195140),(3,235),(4,37887460549781589250162963966414004372),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,33249297417062336535273510),(20,515044718053547161499015979150),(21,1117014768143827089),(22,8560118009301034123397),(24,41210571109019682317584770407932100636),(26,9334921796642577547410),(28,112163609419941),(29,911162558709718157058307104816),(30,13826056329),(39,6678478025947689500713),(43,815243899651817573),(46,11400556238304780255240),(50,4259845248345732278296368028176028767399092228),(54,14631461013),(55,53175570360645663942968616304689545220),(57,11403046599366458903462846625317030395673222162203585442643366655924699140),(61,113260906021007),(64,6678478025947689066516),(67,9335097462319832539309),(68,4219246330294769081509776649846929),(70,11806492703664571260945),(76,7121267467952061677727),(88,626472621691933728952110260372),(96,139102919237789),(103,121506840617095),(106,187473511129126),(108,9408979025200283902107),(121,1860056472676327497),(127,14905541226988472623148),(128,75564874335441879278198931),(129,62870599741582824055120008),(130,120960776265888),(131,1878070870179274802),(132,8191178623676855869582),(139,89464348029149190027550728),(142,113945169636300676504125444),(143,123314529255307582965866562),(146,10773348923201055662084),(147,475423685177574589033586638889),(154,810742502202318980),(155,1026915284316102788),(156,1026919682631049348),(159,161631296618535),(163,108202698219667893541732356),(164,95668787273862),(166,227075995557940),(168,1139514621720789020),(169,139101106847808),(171,71335183677961894102401192),(173,732936672261770608609516027912),(176,454914144798801961),(177,139104060186781),(178,4722938507100114632774),(182,3969706890016997496616121061705985778291744772),(185,1387199398966370324),(190,562200970610835738695223679804465477918724),(191,1139548156893503516),(192,13134550210374361653293),(193,5132063716899214248877074236547220),(194,1806001728584532012),(196,5132029054578151165235470724776096),(197,224853215215655),(198,864795044384989340),(199,13614165544744260255785),(200,631420150387174527681011482786),(201,229254952984629),(209,945894393597824541485775437862),(211,130870204740245898366582796),(214,1067459227310989472),(220,71333560125763489279221905),(223,14093889002893576904751),(224,1612345847981678639),(226,13209192872247667769384),(227,1612345847780466735),(229,70124745022643199228035236),(231,1107986675685302447),(232,1121531563320213673),(236,16108085391),(243,1139510222534189204),(245,74355948497810652570968233),(253,75564874335441879613825181),(256,8892384591956164354210),(257,72845455265533977341075596),(261,13577380161132121882672),(262,32039965719552235623956508),(263,9335137996364538290321),(269,188025011920966),(270,136904567234744),(271,59485103004314121826291399733513887748),(274,213858904342579),(281,13209192872247869300776),(284,139104999669917),(287,828762948495548575),(293,104465954168998),(297,1107989974287311029),(318,8855252377839759532060),(323,74357276694911356073320595),(327,314468810018006635750791594012),(333,130305551278212),(334,1031430430090764457),(337,8633927506343123763357),(339,9335106447525364908189),(351,623979815286658158755778363540),(356,3689691127350884319236),(358,8633945526239057166495),(359,9408893426020367302818),(364,631425893227580087885358186656),(367,9408893424920318804130),(386,27984953397),(397,8634058124478226407589),(398,13826056326),(399,63777626210742465494925444),(400,124804368744580),(408,11953940561512800755716),(410,112163609419908),(411,125358017388676),(416,136903761911942),(417,131957436039342),(419,1661888742619365449),(425,12101532530700077006889),(427,4685950428514630516740),(433,574469467639158575650642927781),(441,15053020595190753755202),(443,38688024574640083901251592),(445,123315119551120691390152770),(446,139105000063069),(447,119860593524899),(454,15237461016530114879492),(456,1139529466739392672),(458,139101979844796),(459,887303695062114436),(460,76473782543651419803058348),(469,38690312209621295655534630),(471,1544795152307732550),(472,20737392660),(473,8191327260058758414495),(474,8634049118378147750048),(475,8818588621107931717828),(482,6896333734051585950770118976045076),(490,71939277553794800009076881),(500,66527433556021),(503,66527433359413),(506,186923755470853),(509,27807802878564067291856908),(518,576527279736995913),(519,15237560095721850101786),(520,9335137996364538290345),(528,3837377681476385538089),(545,1032553218662287141958863921200),(558,1868003),(566,13134824933800324931652),(567,626473226339342499452137414834),(568,13135149190774271000612),(593,111225898279992692591681584),(598,139102985756733),(611,76471679349079449627263004),(613,549917575168334748804420467714146749906973),(614,277700821169431406551924067374575217836072),(619,140204712583327),(620,1567303802917847068),(621,402915592536757736159289190986529080778756),(622,344406965854528970112867077745346689761344),(626,1639371844329701452),(627,1639371844329504812),(628,32946918338680239438708780),(636,1080994217999302828),(637,623994323983129723818510745796),(645,9224362934887817478184),(647,9408979023553701380196),(650,136901949841589),(651,139654017433774),(655,138551418593446),(663,1112492474403037348),(673,38690312250155892734410802),(681,9335178533160573698252),(686,1612349146718290015),(689,188022797246543),(693,9408663734191490588829),(704,9335137994715271078064),(730,140203706269886),(731,138553767559237),(732,5172633493308538258687149508755618),(738,27985149972),(739,26374324228),(740,26642759684),(741,228700566224904),(742,1751958533056086060),(743,27179630596),(744,27448066052),(745,13135613061535890161741),(746,2810165),(747,97021019899522999416127536),(748,169329019019317),(750,3481873),(756,3514649),(757,3547417),(759,140204713017532),(760,3547421),(765,3910970977696532987943),(766,8590925891),(768,3350823),(771,3481897),(772,1139543212446818480),(773,3547433),(774,14093889002892973293659),(775,1148518522240155807),(776,1783483730447679532),(777,12839352759550317436961),(778,1819512527466643500),(779,1842030525603495980),(780,216057927598131),(782,14352044320389790793794),(783,222105241550899),(784,14499618272979467206722),(786,14942340130748496445506),(788,2531609),(789,160950945671151468505186172948),(792,3547445),(798,15090008677071349866542),(799,108211995419232133848571913),(802,1148557009711120574),(805,3547457),(806,626470203840285489743847989396),(807,3689691127900640133124),(808,2150183033198643116711202311913476),(809,3318109),(813,1022569908137001291624625897476),(814,3481929),(815,2941257),(817,229256362475570),(818,1139543210634780829),(819,5132063720829256180292746722123816),(820,1837537925454839866),(821,1261023839924658184),(822,756685010740740136),(823,1026940575633997924),(828,103065648997597245069918256),(831,3514709),(833,1148518521569009704),(835,3449175),(837,3514711),(839,900800198816596040),(842,1837519781298274332),(843,864771401797632064),(846,138548264091780),(847,1143994578694602878),(849,3416421),(850,3481957),(853,1697895544304861188),(855,609137228278080628430688477332),(856,3481959),(857,2941269),(860,846777347407683732),(862,1080983771162443888),(864,124524082295756912652320816),(866,12544925484194662359108),(867,3481969),(868,100065357119620),(870,227057339220018),(871,810728206269186100),(873,76473192036147686804832401),(876,4722911454162711871520),(877,881506399244266231986032812052),(881,8892375589155761586312),(882,579421832443704351003906179112),(883,6247244621162532862840330510475284),(884,1117012568181407864),(885,5132046386041928847735396098187420),(886,125359158239381),(887,2596462900193605457090606491222064),(888,63477898356985087765374372843675754590),(893,9076653871010986516646),(894,30528771416412520993398789),(899,4464580473187864035348),(900,109960826789897),(901,1026899887998705680),(902,140204713050224),(907,131950053367873),(916,824251101456875560),(928,86871217586308),(939,15053034108739421585474),(941,1612358493171130438),(943,66527702065188),(945,1031424932129874068),(946,77077654905422054654574754),(949,72846414577303249390682272),(951,1477236208484032553),(953,631425893781167077472576381090),(958,76473745654667421699965096),(960,9150490359409638965264),(962,497706605884873588310320414736),(968,8892303531561723437192),(980,109963242954804),(991,1080962875139153972),(1001,1144039663100477509),(1011,1144052852475240513),(1013,11400574283493642354724),(1016,7121271975400449630368),(1018,846777897163571333),(1020,1116972980930379896),(1052,131953610137705),(1053,6936804533563372576901),(1054,107901352276055761768742960),(1055,169328817692725),(1056,3383639),(1057,12654934849062871531528),(1058,24092639252),(1059,140204713017564),(1060,3383679),(1061,1067452075250319412),(1062,626472924403049034315885772984),(1063,16912752704),(1064,1612349146718314566),(1065,140204712886460),(1066,1121515067961442473),(1067,22884892742),(1068,136350247354432),(1069,11400664334043095466032),(1070,1148557007965921461),(1071,115457101795697489711996990),(1072,1148557007965823149),(1074,2941271),(1075,1148519072331514015),(1076,1148519072331612319),(1077,3416405),(1078,8597047495454515265576),(1079,8597047484457519939624),(1080,864792295471300672),(1081,316951037510537185169835950112),(1082,136905372541112),(1083,1112492474403037332),(1084,8633945523490613698722),(1085,8892199941622327484576),(1086,414368551261077512),(1088,1139543212245614780),(1089,828761849185280148),(1090,262470492037476332793191841836),(1091,136903694680247),(1092,1139548159443738805),(1093,139104998891581),(1094,76473671863186975331123381),(1095,1148522370933645490),(1096,855785096552456327),(1097,140200685854862),(1098,1139548159443640477),(1099,76473192157747075364536482),(1100,76471679362599595298521236),(1101,3416373),(1102,1139543210634739869),(1103,1535760461839237140),(1104,1535756613347213332),(1105,306273915075067924),(1106,2924885),(1107,3837377684774584614932),(1108,9334881264245931221140),(1109,855785096552505513),(1110,1121531562716209321),(1111,9334921796642577686697),(1112,27984953364),(1113,576527279736979476),(1114,32038969451238373185609732),(1115,70376864907284),(1116,3383655),(1118,1148519072331612326),(1120,118761215754333),(1121,139104999612573),(1122,2793769),(1125,1148557009711120606),(1126,3911115110478942584836),(1127,1148557009710989502),(1128,9335106447525834768546),(1129,1144046255405473857),(1132,62871706505693199774892168),(1133,1139543212245295261),(1134,4722938502149627576337),(1135,12544848947193273139292),(1136,89464348029142593159110694),(1137,89464680070535919931039782),(1138,631420149206582906963197501602),(1139,596757828217272723707608170653),(1140,1026930679088717888),(1141,316932297389292598356305248276),(1142,109962438058089),(1143,3514697),(1144,238046415061000),(1146,12080873493),(1147,31433842382078812738453512),(1148,869298093920936096),(1149,12101519016052702871593),(1150,8191210155471317229725),(1151,1026930678283411508),(1152,125357748830277),(1153,846777897297813668),(1154,9076816013242425368754),(1155,8449437548707872874653),(1156,1121496924677243028),(1157,12101532526851584983081),(1158,1080989261941514281),(1159,11363649242107861958661),(1160,886464204214995786619224137798),(1161,9408830389920510238877),(1162,153940822065172),(1163,267426484283635815526437519368),(1164,89464680070542517336350758),(1166,1121499673590669445),(1167,3837251568591855321096),(1168,169328347856932),(1169,22079373332),(1171,1121499673590669476),(1172,136904768413877),(1173,9335097462319832473764),(1174,136904768413865),(1175,14093889002891697963059),(1176,76472970796818191319736488),(1178,9335178530949804883988),(1179,136903694672053),(1180,262463237560108839246212947972),(1181,106115019333653),(1182,1261037034869424133),(1183,7221164273386175812283920135528516),(1184,2596462902913799258717260348112944),(1185,136905708339401),(1186,140200686051509),(1187,267426484283635801780595769380),(1188,1022420481855627428),(1190,34154847844943360432537620),(1191,10920940906132697063462),(1192,10920981438529343397926),(1193,945894393560854487196217425982),(1194,12215091221),(1195,76473745600617077198487733),(1197,1139511872942645421),(1198,136905372393641),(1199,14093889002893577429086),(1201,186923755315220),(1202,869298644079460514),(1203,8633945525139679756445),(1204,1148555360443285663),(1205,7084401004151521427520),(1206,316946806270231605805400326182),(1208,579414275845580449135289696413),(1209,1139529466739499168),(1211,12581165904211053658180),(1212,1117025213639000224),(1213,12544812889798481444884),(1215,1148557008100057247),(1216,1612349146718289993),(1217,9408708773487305965734),(1218,1139548160853319868),(1220,9335115476717939490980),(1221,8191210148874247463057),(1222,5152341176556097520720912282042516),(1223,9076874545743393079471),(1224,631425893227562073486848860322),(1225,1612349146718314569),(1226,626473528607488226524638052514),(1227,22817767453),(1228,1612349146718314534),(1230,101167351193639),(1231,139100838273117),(1232,8191183131675536392351),(1233,869295895434616992),(1234,77077654905422054855901346),(1235,1144052859924390009),(1237,12953575550),(1239,344404972296493977741264959513837593444509),(1240,136905708085432),(1241,70729281719427358610702495),(1242,10470203527),(1243,9335106449725394895010),(1244,911162558709727164258098479149),(1245,22952001609),(1247,4722911454162846089248),(1248,77078097884006443725979810),(1250,1148519072331636895),(1251,631423777607526361175199858847),(1252,9408979012556504359090),(1253,1139543211641315501),(1254,139102986404027),(1257,981897982156210240),(1258,1387163114612752404),(1259,1144034165945630846),(1261,1612358493171155011),(1262,103367068710182268959211524),(1263,58337607596435821894566047),(1264,38085074455495893286748226),(1265,111225898343048036049813584),(1266,22817767491),(1269,33853944758301934177763377),(1270,1639371844329504817),(1271,869298094457921684),(1272,111225861422538290866487344),(1273,1603340298196131876),(1274,3910993498993674534956),(1275,153934379614213),(1276,1139548160517439645),(1277,13208337185019731238982),(1278,1612345847780728911),(1279,106115557138460),(1280,1139516820879220884),(1281,1085489569745600669),(1282,1139516820879220900),(1283,13134550210374026240036),(1285,139102986404019),(1286,9335043396581295685780),(1288,1720445434923409502),(1289,14093884495993535733819),(1291,881489781753121847771413585988),(1292,12101532530700077023273),(1293,1261048030589878292),(1294,76473671809121789301661864),(1295,10920940921525859852293),(1296,1261030437799755793),(1297,106115557138606),(1298,14094172730220193202270),(1299,869295344739205279),(1300,1603340298196131908),(1301,1148557009711145167),(1302,1148557009375109293),(1303,76471568700152851159310493),(1304,14905446628855839596585),(1305,22817562677),(1306,7121289989799294664863),(1307,1148555360443310239),(1309,42041906548524034904347471845721915551),(1310,626472622171531067616874700920),(1311,1139543212245352635),(1312,75264044833085625088704680),(1313,626473226634512921529914081442),(1315,1878059875465732164),(1316,103366442524835),(1317,869295895300300828),(1318,8560262142083443769477),(1319,70126110225837986101665990),(1320,9408965514404019552462),(1321,9408965512754818834591),(1322,5172640921855320734684142732902562),(1323,140204444549336),(1324,8560262142083443261511),(1325,74961444515344891086233720),(1326,23958618180),(1327,1032535084037082625523725967380),(1328,104465954168871),(1329,972891332455694495),(1330,77078356124919273377595554),(1331,1139548160853319900),(1332,9224480046622554079378),(1333,626470506292979722898237571232),(1334,128457112667268170233217104),(1336,8892375604549595537584),(1338,14093889002892973293630),(1339,4464598511778850578473),(1342,1053962173599522951),(1343,1121531563320582328),(1344,6678478045741919027240),(1345,1720445434923434075),(1346,227055929729062),(1347,999886538786611342),(1348,1148557009912316094),(1349,85840706476247293465100300),(1350,3837377684774920159252),(1351,55530236444692),(1352,85839452097665674579779604),(1353,15200585535083281694728),(1354,1085497268139270320),(1355,3984965149814424109076),(1356,1603343596999450660),(1357,1085489570484134048),(1358,186923352809492),(1360,70376864899125),(1361,306277763567206420),(1362,1148550411030347951),(1363,9408839381174497575071),(1364,23019331688),(1366,1085489570752233617),(1367,8191286718315256610975),(1368,1387144422915194909),(1370,1139548159443738781),(1371,8449478083853298245780),(1372,314468810017930061361778638892),(1373,932349588215693471),(1375,13134550210372281212969),(1376,1148557009911931039),(1377,139100369084573),(1378,9335178533160036696237),(1379,4501446939737518915604),(1380,1148536666195222673),(1381,9335137996365948010660),(1382,999920078052122781),(1383,71335183677961894706487477),(1384,120960776274015),(1385,71637415128356456089854150),(1386,8892393620597372231855),(1387,1148557009375502556),(1388,8117540284314816872607),(1389,911162558709727164256689332265),(1390,1121531562716307637),(1391,3911007013090755969028),(1393,1062977070777794597),(1395,8892375597402300121224),(1396,15975456864322929950752),(1397,38688024583653881635291168),(1398,901327947130241644524191711273),(1399,626473528607488226524034048162),(1400,3689646076509257244676),(1401,887308094182588581),(1402,71335183677961894706446504),(1403,1148557009912447198),(1405,76473782516625421978943650),(1406,1121527163998617726),(1407,14093889002892771844158),(1408,136902688039093),(1409,74356059178275094828277929),(1410,468429891482976276),(1411,9335137999664684048585),(1412,81921737293916),(1414,9335137996365947805872),(1415,70124486763722567666942116),(1416,139104060407987),(1417,846777347407683748),(1418,32039854985041848589369348),(1421,89464347812967061796225029),(1422,140204511256735),(1425,71335183677961896585732297)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c843f182270ad5 0xf3a0ccc7bb0e7a 0x1bc0ae81ef03e2 0xdb42168a190332) (w 0x18e41fe817d0c9e 0x171c2e785f70ce6 0x109c3f0406f845a 0x10c403987210062)) (q (w 0x24c21588490abe 0x140a6869b0156 0x2b42e385cf0bee 0xda41b58381045a) (w 0x15c09383f300de 0x1b84305864b0daa 0x1b7c47786d710d6 0x26c04b804f0ace))) (q (q (w 0x1604080ad0156 0x57416681dd061d 0x42c089813101ea 0x131c3e1873b0e3e) (w 0xbb44ff815b1402 0x159c370860b000e 0x25c0498057000a 0x17f2002c081015a)) (q (w 0x1ffa018c7d10b7a 0x89c39f80310ad6 0x14391893b0f7a 0x113a002c081012e) (w 0xb22018c3c101ce 0x2364009404f8712 0x1bfc540878500e2 0x1a4372406f800e)))) (q (q (q (w 0x1bc06980d70176 0xf9c07b84350872 0x212037c0070dfe 0x1ce03880dd019a) (w 0x20637f8a810f0a 0x1a40ca84cd0211 0x34c06b8131017a 0x1bc04080bb848e)) (q (w 0x2cc07786ff07ce 0x6c19480210f26 0x1e3c3cf82b9009e 0x89c20a87950eaa) (w 0x1c38d80f70f16 0xfe437085eb00ae 0x1cdc36b886b07ee 0x159c36a884107fe))) (q (q (w 0x15ac3d0404f800a 0x841a4864e80df 0x2cc075804e81bb 0x1e3c02b83ff01ba) (w 0x1b5442086e10bd6 0x21ac1fb83f90712 0x13e00285670dae 0x17441b9842f00dd)) (q (w 0xfe41c487970f1e 0x1b5c4358a9d07ee 0x89c02787370ace 0x2ea037c0050f16) (w 0x2ee00382270eaa 0x2ec15182e31315 0x3bc37f83e70102 0xca401087930166))))) (q (q (q (q (w 0x1d543c5806f0036 0x1b842f580570f2a 0x21ac1fb841507f2 0x13c21585670dae) (w 0x1c002873701ee 0x20601080b280df 0x135c2e8837b0f41 0x3ac059879f0042)) (q (w 0x2a743c5806f0e36 0x1e5c3c78737009e 0xfe41c486e10bd6 0x159c36b886b07ee) (w 0x2f406d404f800a 0x2a040e4803f032a 0xb4c4ef824b120e 0x1e2c39b825713de))) (q (q (w 0x3d400382ab0eaa 0x1514285403f8e6e 0x1cdc12b82d304a6 0x1054027878d0f16) (w 0x159c36b886b07ee 0x278c3cd404f800a 0x16f43cf84270cce 0xe0c1c5856b0f42)) (q (w 0xcf4113855f0662 0x19543c586dd0d8e 0x159c36a884107fe 0x10244af879a80df) (w 0x1c6c3cf841b0cce 0x1ca42af85bd082a 0x36e2b386d51092 0x1e843cd827d13c5)))) (q (q (q (w 0xe3c3cf84d70cce 0x1b1c2af80db070a 0x10542b3871b0dba 0x1b5c435806f07e6) (w 0x1c6c34c878b0ace 0x4c405d806a80df 0xae412380d70266 0xe043cf84270177)) (q (w 0x10ac39b80f7044e 0x113c213879e81b7 0xd141a884030782 0x1e542af80db0c9e) (w 0x24c2b386df11de 0x1c6c39b80f70f1e 0x101c34a40db8856 0xe0405d879e81eb))) (q (q (w 0x36c1f9841501ea 0x3dc037842b07fa 0x159c36b886b0f2a 0x89c39b871b0126) (w 0xfc2e8878d0f16 0x15c3ca878f015a 0x13c04b871b0136 0x7d42944005800a)) (q (w 0x13e2dd89e2807f 0x8ec11181810531 0x238202bc7a50236 0x28c430f8a830906) (w 0x1be1b88a130b7a 0x46c11d829115d9 0x1ce443487b8815b 0x36e45a89188177)))))) (q (q (q (q (q (w 0x8ec11180ad0522 0x2ec3d140ad8236 0x88402b806f015a 0xdc4204845b0d9a) (w 0x173c31b88490836 0x1f644ee4057862e 0xdca037c3ff062e 0x22e436b86a30c7e)) (q (w 0x26fa056c3170daa 0x284c2de8a310996 0x1edc26b87b881eb 0x8ea084c7a30e72) (w 0x3d4084811b0526 0x3ac05980ad06de 0x182c02b841700de 0xe2442486a30c62))) (q (q (w 0x1aec34c85cf07ee 0x21041ff83170ba2 0xfe437085eb0daa 0xe342b386d710d6) (w 0x21ac1fb83f90daa 0x18d202bc5670dae 0x88c0cd8299030a 0x1f643d289210476)) (q (w 0x42424185aa80df 0xbe417982f50476 0x2b642083ff1092 0x1bc07ac0c50475) (w 0x18c436a80ad0f4a 0x1b5c43583f70dc2 0x5640ae81bd0ace 0x15c010802713ee)))) (q (q (q (w 0x1b8430585eb07f2 0x15e2b386d710d6 0x1ebc3d280650211 0x9c402b809d0136) (w 0xc5c42486e10c16 0x159c36a884107fe 0xdfa02bc55f000a 0x19944bc82010872)) (q (w 0x27c430f87b304e6 0x137c22d81dd0d9a 0x10241598163061e 0x157c20d871d080a) (w 0xb4c20a83170b9e 0x1c3db80fb0f46 0x1be00b86ce80cb 0x194056c41713b9))) (q (q (w 0x1b1c3d787390212 0xc5c2e886990dba 0xe2436a884107fe 0x1b5c43583f907ee) (w 0x183c41b40658ace 0x49e2cd87cd0e9e 0x69411180ad0531 0x46c490823b099e)) (q (w 0x1b84318806514ee 0xc5c2e7863705da 0xe2436a884107fe 0x1b5c43583f707f2) (w 0xfe436a838d0ace 0x159c36b886b07ee 0x137c4f8884a80cb 0x804005806a815b))))) (q (q (q (q (w 0x2b422f864d042e 0x35c0ee80bd073a 0xacc0d6830f01a6 0x1edc084842702c6) (w 0x1ce43d182d301fa 0x24c04e88f5000e 0x159c36e86c700ca 0x1c421a806e80cb)) (q (w 0xf9c01484530776 0x3a44c4870109ea 0xacc158871d026a 0x1eb43db82d3061e) (w 0x39c3d187390f56 0xdc420d406f800e 0x18cc31b85cd0ca6 0x88c062819b0532))) (q (q (w 0xbb403789210476 0x5740de81dd082a 0xca4197802702b2 0xfdc1fc83230712) (w 0x6c04d804513ee 0x182c2f5805700ca 0x1b5c43586e10c62 0x2ca02bc0050ace)) (q (w 0x14450c84030062 0x10ac1fe864f068a 0xfe41c48415062a 0xdec084403187ee) (w 0x2a74032c7af0ba2 0xfdc1fc8389062a 0x2b62b386d710d6 0x784471813b024d)))) (q (q (q (w 0x1aec1b984e7085e 0x6042e885cf0c2a 0x8ec11082230516 0x133c26f84611242) (w 0x182c0568a770236 0x105454e86a30c62 0xfdc1fc8389062a 0x21ac36f88ef0062)) (q (w 0x159c37085eb0dae 0xc602b80050abe 0x194056c45b0ba5 0x1a8c4358109085a) (w 0x2743d385670dae 0x49e2e7861e818b 0x1eca058c2b30161 0x7bc0f88701155a))) (q (q (w 0x42407b85bd09b6 0x109c3d787a70e72 0x27421588f50f6e 0x1e942b386e10c16) (w 0xc4002809d00ae 0xf9c006806a8267 0x13d42c2840307a2 0x114c06b8451036e)) (q (w 0x109c0b182b30b2e 0x4cc3db800701fa 0x27447a80c50f5a 0x157c00280310126) (w 0x1ee2018c0570856 0x1e9443380eb051e 0x1ce403787af04e2 0x2a74001801b0f46))))))) (q (q (q (q (q (q (w 0xc8c20a805713ee 0xcbc19483f70712 0x5740ee813b0bd6 0x26c1fc802702b2) (w 0x1b8430586d710d6 0x1142af80050ace 0x27ec442406f8062 0x3160ac815d037a)) (q (w 0x66c06284d10909 0x248411d85410446 0x9c1fe815d00de 0xfdc1fc8a9d0712) (w 0xc4001809b008a 0x1b84318860b00ae 0x1b5445c86d710d6 0xcec1b940038ace))) (q (q (w 0xc618b85d10c9e 0x15e14881210475 0x217c2d58409023d 0x17442e785bd01fe) (w 0xe2404e832f00ae 0xe243c782c880df 0x8ec178892e818b 0x2cc06280271242)) (q (w 0x1e842de806f01ba 0x18c42f5878d0d06 0x1e5c3c788490dc2 0x2741fb83f90712) (w 0xffc36b886b0f12 0x1e2c2b386d51082 0x31600180050e6e 0x27c43cd8a2f0401)))) (q (q (q (w 0xc3c26f822103ba 0x116c0b182b30d9a 0x102420b871b0f3e 0xfdc3aa86dd0d8e) (w 0x31416980fb0daa 0x1e2404e87370f16 0x159c36b886b0006 0x1e5c4ee8007000a)) (q (w 0x1b5442083f70712 0x1e2404e83f9065e 0x142b386d710d6 0x1e2c39480030f1e) (w 0xfb206bc0030e6e 0x115c082839109d6 0x100c0b182b300fa 0xd1438d80f10f3e))) (q (q (w 0x171c32784170be6 0x10543cb878f0062 0x1cdc07d82ed0712 0x23e412a407d8f2a) (w 0x165c1878545112e 0xa2c3cf811f800e 0x9c490823b0442 0x35c06e80b300fa)) (q (w 0x1cdc06280fb05a6 0x18c42f583ff0f16 0x1e3c36a88410dc2 0xfe41c484150eaa) (w 0x21ac3c4809d07ee 0x157c00285670dae 0x10bc394407d8006 0xcbc3c585d106e6))))) (q (q (q (q (w 0xfe41c487970f1e 0x21ac03e8a9d07ee 0x27439b85670dae 0x31600180050f12) (w 0x1a4401086131279 0x10bc1b9861d0ba2 0x1cdc3c586830f42 0x1e3c37085eb0f1a)) (q (w 0xfdc1fc83890f2e 0x1e2404e807d153a 0x159c36b886b0006 0x15040e240d7800a) (w 0x18042e880271242 0xd6c27d41338f1e 0x25e42a6840307b6 0x135c2d9845108a6))) (q (q (w 0xdcc21787a10ab6 0x1cdc07d82d30266 0x3143ca83fd0f16 0x1f42158a9d01ae) (w 0x1b5445c86e10c62 0xc8c20a87970f1e 0x2741fb83f90712 0x1b5c43580030f12)) (q (w 0x1c2af80050ace 0x1f619f83fe800b 0x3162e8833f06e5 0x1f043a184d7101d) (w 0x2a0c23f86cc81af 0x2332099c8490812 0xc4a0a6c3290676 0x4f4163415b855a)))) (q (q (q (w 0x68c4ce8a7482c7 0x606003899482fb 0x15142bc8a25049d 0xb440868194830b) (w 0x1c12782510596 0x283426f846c8333 0x1064466419b8b36 0x5fa04fc09f082e)) (q (w 0xea4290417f8b06 0x21044dd419d8746 0x454148823a835b 0xea42bd83728363) (w 0x8320dbc5ab0b52 0x217c2d5857b0752 0x69427341bd8b7a 0x77e08d86db0476))) (q (q (w 0x1d1208fca0b023d 0x7ce3e1881b09ae 0x7860f481e10c21 0x1c920f4c4270e4d) (w 0xda426c41f7884e 0xfe41c4864e83ff 0x9e4334421787ee 0xb7c46742738812)) (q (w 0x1dec3e484f70ab6 0x1c2c18a670b26 0xa2c0b9898884f3 0x53213dc4eb1102) (w 0x3dc4bc427d864a 0x8341c7803a84ff 0x16d201dc4a3080e 0xb54467428f83b2)))))) (q (q (q (q (q (w 0x8bc36642998ab6 0x43c086824c858f 0x45414b823a8593 0xbe6216837a852f) (w 0xc3e2ad82d50b65 0xb3a1a4c54d08e5 0x1c0ca42cf800e 0xd4600383b4832b)) (q (w 0x1aba166c0070599 0x1c153435b800e 0xa8e00382a2854f 0x25c21b7c00712cd) (w 0x1c3b54371800e 0xb7e00382de86f7 0x26da1bfc0071365 0x1c468438d800e))) (q (q (w 0xe8e00389c6873b 0x26421dac0071319 0x1c4d243bb800e 0x102e00387648813) (w 0x622006c0070019 0x1c44b4189800e 0x4e00380128863 0x290a00bc007002d)) (q (w 0x1c1004461800e 0x11b60038a548403 0x29aa240c0070ee5 0x1c16c4483800e) (w 0x128e00388e685b3 0x1b4a0c8c0070321 0x1c51d44c7800e 0x13360038afa8997)))) (q (q (q (w 0x21e226cc00714c9 0x1c53e44db800e 0xc6e003831a89f7 0x16e2285c007135d) (w 0x1c4724529800e 0x1e0038aee8ad3 0x14a22bec00d0d9d 0x27c1fc4529931e)) (q (w 0xf941ed84f8813f 0x160c430844d0b26 0x3400b86c88aff 0x6422d3c4fb0b1b) (w 0x3dc0c145ab8216 0x1a8c43580ac8307 0x79e0f3871e815b 0x342dcc0170d39))) (q (q (w 0x13ee1ed83d109f6 0x170e1ed83d113ad 0x2332001c14b0005 0xfd41f989e50656) (w 0x1736109809887eb 0xfdc2e9c09d0f6d 0x176e2b386d710d6 0xc4418982a9059d)) (q (w 0x2594167830c8bbf 0x177e2ef81f9040a 0x179607e80fb0e29 0x15f600b80130af9) (w 0xc341898205059d 0x43c08582448be7 0x4ac277847a8bfb 0x153c2d94601896e))))) (q (q (q (q (w 0x184e2ad82e710d2 0x186e16684db0611 0x1d444d580fb0619 0x187e36385228c3b) (w 0x19b2311c2a109b5 0xc42319c00d002e 0xa84167c2cf09b6 0xe62188c5f30562)) (q (w 0x136c218829d0b0e 0x56c43d81f912b6 0xb2c26d429d855a 0x1fc21ccc313061a) (w 0xe64150838d09b6 0x18d652983a28863 0x18de1ce82e91549 0x28b431a854b0486))) (q (q (w 0x116c23446358b06 0x18fe1dd86b88c73 0x1e8a326c2e9154d 0x9640024653813a) (w 0x91c2a884768ccb 0x199e02c8360848f 0x16e600680130b71 0x19a614682910c29)) (q (w 0x20dc336c9c50e9d 0x176e2ed87cd0cca 0x176a338c1bb0739 0x21ac1fb809702fe) (w 0x11ea33dc5670dae 0x91a341c4b709d6 0x8843314247897a 0x19ee33d87ce8d23)))) (q (q (q (w 0x91444185ab0e61 0xfdc04980971152 0x19942b386d710d6 0x176c215867b044e) (w 0x16d40ec80e28b57 0x14a2170c19505c2 0x1eca294c5830ab6 0x2743d645db813a)) (q (w 0xb8632682e08cf7 0x214a326c3e90211 0x2c3a04695854e 0x16ac326400b802a) (w 0x18de31b88528b57 0x17f444185290739 0x29b2294c2270d72 0x1f2436e83a5075a))) (q (q (w 0x159c4f085930e2e 0x1cec3ae84190c6e 0x101c215815302fe 0x1f3442e85830f7a) (w 0x7aa31bc5ab082a 0x1ae415a82a305be 0xad62ad822703d7 0x214a326c10d04a1)) (q (w 0x21a43a7469b8776 0x218432681908d3b 0x89c34e855b044e 0x10ac2d584150cca) (w 0xabc16746378c6e 0xa7e12e85f3053e 0xabe2d5840713c1 0x16cc167c2e50999)))))))) (q (q (q (q (q (q (q (w 0x1e8c2ad87b70b06 0x105421586370eb2 0x8240ca45f38b56 0x3f439e463783fa) (w 0xb2414f469d81ee 0xa7e16a855b04ba 0x9c10689d513f9 0x28cc1fc811d0712)) (q (w 0x1b54318886b1172 0x2742b386e10dae 0x1abe2f985ab080e 0xc3c35fc0fb0e75) (w 0xc3e427858302a6 0xb6c147c28f1125 0xa3a16dc73b0f76 0xa3e3a787e105ce))) (q (q (w 0xb6c147829902a5 0x1212147c30f12f2 0xa3c16dcab10a82 0x28cc4f083a7075a) (w 0x1b54318886b1172 0x157c2b386e10dae 0x17cc20384150856 0xc3e2d586af0832)) (q (w 0x1e7c3c584d70e6d 0x1eec18887cc8be7 0x4bc58943118eba 0x21dc09481988d5f) (w 0xb740ca46c98492 0x92c48382dd85c6 0x122c428813b1036 0x1e1c1d383ad0ea2)))) (q (q (q (w 0x3f415983988d9f 0x188c04c46d184ba 0x1d4430e80fb0133 0xc3d087e304ba) (w 0x188e3e788370f0e 0xe241fc46d3861e 0x22a43678093041a 0x1ffc2d584070186)) (q (w 0x1b3e332830f106e 0x206c09f86710d5d 0x171c2fc82330916 0x2cc1d383ad0042) (w 0x25c07582af07f2 0x1e8436787310832 0x1f3c41b87870006 0x1b5c43586e10bd6))) (q (q (w 0x1b4c2b386d51172 0x19c62d5830f0ffe 0xbd417b803b1061 0x206c059823b04f6) (w 0x4741978021004e 0x18c42f58837082a 0x1ffc36e86c70dc2 0xfe4191830f0b56)) (q (w 0x159c36b886b013a 0xabc1d383ad05b6 0x1ee404e83f90712 0x18c443588b90ce2) (w 0x159c37086d70daa 0xc3c3ff85ab0da6 0xabe4228980823b 0x1eea16dc66d0f99))))) (q (q (q (q (w 0x21c217ac66504c6 0x9743d242f7928a 0x15a217ac2f50f46 0xc3e16a830b040a) (w 0x27721d3c02713b9 0x15a21d6c86f065e 0x9cc366456985be 0xe72139c5d108c6)) (q (w 0x2c1c2ca853b039a 0x9ca2d5c4f107ba 0xfe411b8235121e 0x19b60948b1284e7) (w 0x177a17bc22705ed 0x1d743dd87a30d7e 0x1ce42a789688bbf 0xbdc3d282d50176))) (q (q (w 0x1417a85df0ab6 0x5044b2830e8177 0x156c16a89830592 0x6b433b42f7844e) (w 0x1c522efc3f7061f 0x22cc049873b056a 0xb6c26b817e856b 0x22cc04b8005056a)) (q (w 0x43445e875c856b 0xad615a82db821e 0x1f2439d843b0c69 0x1d3a31ac2db0f9a) (w 0x18d411388690c7e 0xad42e08b0905b6 0x9fa15ac0bb000a 0x9fe38f873b0876)))) (q (q (q (w 0x2cc31ac02113b9 0x25c07583f90ce3 0x1f340bf8419082e 0x1d3a367c3ff062e) (w 0x89c2b4886910c2 0x21ac42082db0d9e 0x1b8436b86d50bd6 0x47415a84150ace)) (q (w 0xad608480050176 0x5fa369c3e70ccd 0x19943e686cf132e 0x1b5c43586e10bd6) (w 0x4242b386d51082 0x2ee05d811d056a 0xad61f284c30a71 0x105c19d814d013d))) (q (q (w 0x9c10b409f8832 0xfdc11b8273029b 0x26ac447427387f2 0x179414f46cf90e2) (w 0x10ec39e873b0e2a 0x1afc188429f851e 0x88413943118f76 0xfdc18b86cf013e)) (q (w 0x1cea04fc09d0622 0xa3c21d873d04ba 0xfdc20a829f013e 0x1b5c36a863110d6) (w 0x2742af85670dc2 0xffa04fc0bb000a 0x27e08e809f1552 0x121a147c09d0175)))))) (q (q (q (q (q (w 0x95427e829f8276 0xfa188c2df09b2 0xf9c2cd870309be 0x114c15d84030782) (w 0x1f2438b82e108a2 0x157c38f827f01ee 0xfe39d843b0eba 0xa4c20b83a70475)) (q (w 0x18c43e6803f04ff 0x28cc36e86c70dc2 0xe2420a86d51082 0x1b5c43583f907ee) (w 0x59c1b0403f8ace 0x13ec434860f02d2 0x28cc139880d0442 0x2fc19e83f90646))) (q (q (w 0x3dc21d82e701be 0x59e19c872f0e9e 0x1504110855b0621 0x794280852282d3) (w 0x7cc19785cf0c2a 0x13dc0cb87170e96 0x9cc111816909e6 0x1cd41fc8a331172)) (q (w 0x135c423833d09be 0x1b84318800502ce 0x21041ff86dd0d8e 0x21ac1fb84150daa) (w 0xa3c01f85670dae 0x9fc08e80bb013e 0xa3c1fb83f90712 0x21ac51986e10c62)))) (q (q (q (w 0x159c36a88410dae 0xfe08e80bb013e 0x163204fc0130c65 0xa4457840bb8026) (w 0xb2c0ca4167804e 0xa3e01f862282d3 0x18d2165c32f1199 0xfdc0598389082e)) (q (w 0x3dc398809707f2 0x1cc2170c7ff01ce 0xc4604980971152 0x4a43af84df0a15) (w 0x1abc120881b0226 0xd8611387870572 0x1cc407584170ce1 0xfdc20a838906c2))) (q (q (w 0x199441b831107f2 0x1ffc00187a10f72 0x17ac08e803f0f9e 0x210436b886b0dc2) (w 0xd8614785670daa 0x1d7c27385010a4d 0xbf4077822f079a 0x18540e081c7137e)) (q (w 0x173c33a86bb00ae 0x22e432585d1042e 0xfe41c486dd0d8e 0x9cc111854107d2) (w 0x18c404e86d710d6 0xcfc1b087ff0dc2 0x159c36a884107fe 0x70608e828f007e))))) (q (q (q (q (w 0x3bc25e86670e25 0x8419780b31036 0x22744eb41c78646 0x6ec22982a70872) (w 0x70402b861511a6 0x170c0e382170b9e 0x1e1c398820d080a 0x20dc1c484150672)) (q (w 0xcf41398223101e 0x27400187a107f2 0x1ffc17083ff067e 0x1d44318836107d2) (w 0x1b5c43586d51082 0xa3c2b386e10bd6 0x1ffc13f811d007e 0x21043708631023a))) (q (q (w 0xfe41f483890daa 0x1b5c4358361013a 0xfe147803f0ace 0x34c05ec0bd0c35) (w 0xe6c108806a81a7 0xb3406980d10612 0x2c43a7406b817a 0x1cba035c42b00d6)) (q (w 0x4a4096806b1132 0x179455b82490216 0x1ae049809713fe 0x1c84058cac30485) (w 0x1ac3f0809702a2 0x280435f406b8126 0x89c0cc40bd909e 0x42c09488990f9a)))) (q (q (q (w 0x147a068c24910ee 0x288c3e680d38282 0x2f605e80d1055a 0x289c14481410329) (w 0xedc15a40d1859a 0x1bb43a182130986 0x2c14446844b0892 0x1c06887451112)) (q (w 0x1abc089808f0332 0x89c50288af006a 0x1afc1568a4901fa 0xa743e64035909e) (w 0x110c16540d18eba 0x1b7443586c707f2 0x277c2b081dd0dae 0x1d3c40c882f134e))) (q (q (w 0x167414e837b0ff6 0x1abc01f842f085a 0x42c5028782823b 0x4740698a22825b) (w 0xd4068812d053a 0x142af806b017a 0x47611f839c81a7 0xb2a0a8c7610d72)) (q (w 0x116c45381c18656 0x1abc58987d70226 0x1eec01f842f085a 0x1eec3b0811d0fa2) (w 0xb7445541c78e7a 0x71c3f04211873a 0x142af806b01a6 0x26604c839880d7))))))) (q (q (q (q (q (q (w 0x34e39c80fb0f46 0x1d643d281c78f6e 0x1417a800500d6 0x1cbc500871e80d7) (w 0x3f41cc80d0845f 0x27fc124810b045e 0x140498263012e 0x289c09d81a2845f)) (q (w 0x158436a88b91092 0xa74417874f134e 0xd4068812d06f6 0x98c01f859d017a) (w 0xd6035822f000a 0x23c035c2890329 0x224412586970282 0x1fd409482dd000e))) (q (q (w 0x54411387611626 0x1f8439e8761023a 0x1401a82f50f76 0x26607d8098806b) (w 0x1d643d282f5038d 0x65201ac005006a 0xb3205ec5950b0e 0x136c1bf40d1840a)) (q (w 0x5a20a8c2b10542 0xca458a416985a2 0x81604d85d0838f 0xcac3e1812f048d) (w 0x220c108422f8646 0x22a439342118d72 0x66c3e6423f9032 0x1f0c09781e68337)))) (q (q (q (w 0x66e3e6819b03cf 0x66c0e3822f0f81 0x81421382b906e6 0x1f343de8955012e) (w 0x91e07580808337 0xdcc139c20d0ba2 0x22cc1fc827f8712 0x1b842f587bd0336)) (q (w 0x158436b86a310d6 0x10b400280350b7a 0x18620cdc03f085e 0x167c36682ff04ee) (w 0x214422d85f90b46 0x2ac04b823f0466 0x22e4370864b0006 0xff42de85610daa))) (q (q (w 0xc5413f40ab8cca 0x1d8c05588b307f2 0x21ac37085eb0336 0xd42de85610dae) (w 0xfc217842d000a 0x1b842f582728157 0x10b4459838906e6 0x24c1fc8315085e)) (q (w 0x16f42b086d710d6 0x2ae01a80ab007e 0x2ac01f85bd0819 0x4fc4cc419b806a) (w 0x119a09fc2c50b42 0x1bc422d813313d6 0x49c11f833f02da 0x1a8c3b1809b012e))))) (q (q (q (q (w 0xc5c4248a131172 0xfcc36a884107fe 0x1b5c43583f90126 0x79a0b6c5bd0ac2) (w 0x1a64099841b015a 0x26c04b8205024e 0x158436a86d70f9a 0x5b20f3c093062e)) (q (w 0x284c00281e70cca 0x1b5442083ff1092 0x1b5c43583f907e6 0x2ac01f85bd0ac2) (w 0x41c1fa416d806a 0x1d8c11f833f08b6 0x2c2083c6d710d6 0x1f344aa80b18572))) (q (q (w 0x41e0498097020e 0x277409fc13f081d 0xae4117864f036e 0x19943e687c112aa) (w 0x24c45c8003020e 0x171c2fc85d107e2 0x17242f68097016e 0x21041ff8317004a)) (q (w 0x158436a88491426 0x94093803f0b7a 0xc5c4248a13000a 0x158436a884107fe) (w 0x5b401f80350b7a 0x2772083c0ab0336 0x13940d3419b8266 0x198c11289f50d6e)))) (q (q (q (w 0x15ec541895f08fe 0x83416282f105e6 0xcfc05980eb037a 0x8419780270046) (w 0xe2418b8a130bd6 0x49c0cd40238b7a 0xc5c4248a130b7a 0x66e36a884107fe)) (q (w 0x212437080230dad 0x66c36a884107fe 0x2ac08388b30712 0xfc01a85bd0ac2) (w 0x15ec106402382da 0x1eca055c33f12be 0x1efc290410792f2 0x69e083851902db))) (q (q (w 0x3dc106838f070a 0xfcc20a88f5012e 0x1b5c435855f07f2 0x16f42b086dd0d8e) (w 0x10b421587a7006a 0x8c01f8739085e 0x8963d381c683cf 0x5b2117c6d30e01)) (q (w 0xfd432883830716 0x1b7436386d710d6 0x10b421782250f4e 0xd42de85610046) (w 0x3dc0838519007e 0x941f888f5084e 0x79c39c842b0abe 0x1920b6c0230f6e)))))) (q (q (q (q (q (w 0x22cc1c4820d048e 0x10b421781e702da 0x16f42b086e10bd6 0x8c3d3803f006a) (w 0x10d421c857c82db 0x79c027810683cf 0x27741c0838f070a 0x1ce409380f70266)) (q (w 0xfcc20a88f50136 0x1b5c435855f07f2 0x8c3d386dd0d8e 0x21041ff88491426) (w 0x16f40b685610daa 0x8ba027c03f006a 0x2cc3d680ef097a 0x17ac0cd8021065e))) (q (q (w 0x1ea419183390dc2 0x1e2436a884107fe 0xdca083c38907e2 0x171c2fc88b9027e) (w 0x81419581b7067e 0x942e485ed016e 0x1e9c08383f7012e 0xc027884107fe)) (q (w 0x284c01186d710d6 0x158436a884902da 0x2de01f80350b7a 0xe0c1c581e7034d) (w 0x195405b83310702 0x23d4102842701ee 0x1ce408383f7004a 0x13c3d483450f6e)))) (q (q (q (w 0x21ac2af816d07fe 0x1b1c36a88410dae 0xd42de85610dba 0xc01187a7007e) (w 0x114a012c3ef0047 0x23f40ca403587ae 0x10b40e3404f85ba 0x6fc17e40b7885e)) (q (w 0x49e2828522820f 0x8401380f51279 0xdcc1f880230ba2 0xfc217842d0712) (w 0x1b8431885eb062a 0x10b41c4820d0ace 0x9418a803f085e 0x83207ac02307d2))) (q (q (w 0xe34186413f8712 0xcf442183fe82db 0x120c368872a8337 0x12dc2758348834f) (w 0x3d420641bf94ce 0x9c178823a844b 0x1bc06e82170166 0x1be1c483f1062a)) (q (w 0x6f61c48315037a 0x6f4558806f125d 0x17ac011803f044a 0x1b5c43586e10c62) (w 0x1b5442083ff1092 0x2c1a037c0f50ac2 0x6f61538609039a 0x10d421c84dd13a6))))) (q (q (q (q (w 0x1a74261873d12f2 0x1d843ee87210faa 0x1a7425142258fc2 0x8be3978783105e) (w 0x43c38c81851569 0x6142f281a6830b 0x157c112825d045e 0xc5420a803f0156)) (q (w 0x21041ff88490712 0x1c120c2c5610daa 0x10402c80b301d2 0x1f743ea83ad0dc6) (w 0xffc19c83150646 0x1d3c42785cc834f 0x289c005422f905e 0x1b8a005c011021a))) (q (q (w 0x39c26180b30082 0x26421887430e96 0x69c12e822f0016 0x461ff83390646) (w 0x257c1b981c30c79 0xfc53a833f0346 0x22e40128389062a 0x1b5442083ff1092)) (q (w 0x105c00880f50ac2 0x210403789bb030a 0x158437086d50bd6 0xe241f880f50006) (w 0xcf43554185804a 0xc41ff41a78ace 0x105c2b386d51082 0xfc41948327034e)))) (q (q (q (w 0x4e40ba40318712 0x2104008402d805a 0x105c37086d50bd6 0xc2af82250ace) (w 0x4e61c483f1082a 0x26438a84170021 0x2c2f588410da2 0x159c37086d5045e)) (q (w 0x16ec018813904ba 0xfc00181850b7a 0x941c483f101ea 0x16ec0df87c88017) (w 0xc60e1818a8023 0x10d421c80550b19 0x130c4bc86090dc6 0xfa02ac0fb0426))) (q (q (w 0x21241c483150156 0x4e607a884107fe 0x14fc2cd828b0e0d 0xea40ce85a509be) (w 0x1b7436386d51092 0xc40d141858ace 0x105c0c2837314ea 0x1f0402a87c90272)) (q (w 0x157c03787bb067a 0xc8c20a803f0006 0x941c483f1062a 0x1cec42488b90f9a) (w 0x1b5442083ff0672 0x3d4011800b0ace 0x1f2402a89008063 0x16f42dd80110f76))))))))) (q (q (q (q (q (q (q (q (w 0x105401f855f0062 0x1cec3e680250646 0x1b5442083ff0672 0xfa407a800b0ace) (w 0x193a002c0050046 0x8dc1c4802708c6 0x134414f400b87f2 0x22e4128801189a6)) (q (w 0x13442ae40238daa 0x158426986d51172 0x183c4144025800a 0x443a380250b4a) (w 0x22e442482210f8a 0x158436b86d50cc6 0x1426984d109aa 0xdc40fc836e8023))) (q (q (w 0x25fc3a340258732 0x442de8829104a 0x8a018c0050f8a 0x159c2ad86d70d22) (w 0x134c26a85bd1052 0x8e00287c50022 0x1dd441280990e8d 0x1e5c3e280230fb2)) (q (w 0x20a2011c0050006 0x16f401887470876 0x1f14011825d0fb2 0xc00287970022) (w 0x1d64484877e8007 0xb7412940058216 0xa8c124812910ee 0x10042ba40119342)))) (q (q (q (w 0x25c3964023898a 0xd3432f875a8063 0xf043d487ad11fe 0x24b422987ab0976) (w 0x257421380230f66 0x443da87b70ab2 0x46001800501ee 0x4439c88a90e9d)) (q (w 0xb7428a80308023 0xfe04982271106 0x23d401f80970e29 0xc0088093000a) (w 0x7aa008c42b0126 0xfe11388350ab6 0x20da02ac40110a9 0x89c45488830322))) (q (q (w 0x160c21382ce80df 0x1ed43dc87b71512 0x1be001800500de 0x14a441940f58856) (w 0x4e60498003106a 0x61611382bf0a29 0x4e40c285290621 0xed209cc2ed0126)) (q (w 0x10ac09c41858126 0x24c00880f511ea 0x3d645488328023 0xc01880030126) (w 0x142ce83b48273 0xbb404985590006 0x21943ad41398272 0x12ec3d487ad07fe))))) (q (q (q (q (w 0x8c4ae87b3125a 0x4e43da85590022 0xb9441b40118006 0x4e61518141049a) (w 0x22a401f85590486 0x20d201fc2270006 0x24c11388830812 0x220c20481848317)) (q (w 0xc113818b0ab2 0x1ce20c2c2ed0126 0x1ee4049806f0876 0x24c0028011030a) (w 0x440c288f50006 0x460018093000a 0x1f7c037ca011065 0xaac3f041858126))) (q (q (w 0x62e11382431152 0x89c44181990769 0x140c285590323 0x920c2c59d0126) (w 0x1314496402581fa 0x23d401287a481fb 0x24c0028185033b 0x20d44a287de830b)) (q (w 0x70e20487e2834f 0x70c0f5cb0312c9 0x69c2ac82431106 0x6140ce8093044e) (w 0xc04980050022 0x3d600180f48023 0xb8c16e82a30cd9 0x15144618832830b)))) (q (q (q (w 0x50c001822704a2 0x3d405280a70ff2 0x84441940f58006 0xc3a6877f044e) (w 0xcac03083fa833b 0x22ac03540618832 0x4a404782dd0302 0x4743fa8b130152)) (q (w 0xc419877f044e 0xc07a819d0e9a 0xc7c190890480d7 0x61405280a705d6) (w 0x94408681430322 0x89c2ce8515039e 0x3d6035855905da 0xfe0018005007d))) (q (q (w 0x61649381290811 0x4340a182a30d3e 0x29405381cf04a2 0x156411380f5007e) (w 0x71c1fc403f80d6 0x10bc24586ad10d6 0xcf41d584ff085a 0x8c4ae880d105e)) (q (w 0x155207ac5590ff6 0x4a422e80910302 0x247449386af0152 0x4340c880f5073a) (w 0x73c12882c10276 0x89c008859d0a2a 0x3d601f806b0ab2 0x676121839d057d)))))) (q (q (q (q (q (w 0xe7441b82e70e9d 0x15640e78251021a 0x1a7a0d3c2270a2a 0x11742b48195050e) (w 0x247449386af0252 0x4340a1819d034e 0x3d428a81cf04a2 0xbb40358559007e)) (q (w 0x89c364403f844e 0x3d6094816880d7 0x50c128824b0a5e 0x20ec03580a50ff2) (w 0xc3bf87df0556 0x292c3b0406b844e 0x249c07a8696834f 0x73c12882a30286))) (q (q (w 0x29405381a70a2a 0x30c03585590316 0x22aa035c03f044e 0xaa44b280f582d2) (w 0xa2404787f88317 0x22ac12581950286 0x4a40cc81690a8a 0x1bc0c587f51626)) (q (w 0x89c001877f0fbe 0x23e11381ea80df 0x117404889050329 0x249c35786970252) (w 0x14540ce896b123a 0x9440a1810d039e 0x246113806f0ab2 0x23c0cc8129124d)))) (q (q (q (w 0x1564128810d0122 0x89c01f806b00de 0x1eb406a897a807f 0x1be25d892c80d7) (w 0xc3da87ab00d6 0x25ec359875a80d7 0x1eac25d87a90f5a 0x2574011892d0f66)) (q (w 0x219c39c40918ab2 0x4ec03541438f72 0xc3da80910286 0xfc00187b501fa) (w 0x12f458740118022 0x24a201fc141025e 0xeec0c2406b8976 0x1ac40c87711036))) (q (q (w 0x1abc01f839c80d7 0x1dfc41988171016 0x246095892a807f 0x4413082590f69) (w 0x24c45340118006 0x3f612082430226 0xf5c0a1c41f0dd1 0x61622a84511406)) (q (w 0x28f20c5c3eb08ad 0x1ba20cec5850872 0x6744bc41a78872 0x3dc41982b91186) (w 0x70e195820c833b 0x14da01ac4390069 0xe742c881fd0a22 0x7e600187ca83d7))))) (q (q (q (q (w 0x7e2108c43d0dd1 0xcec54941f98022 0x12dc23a422181e6 0x13dc0ca422589d6) (w 0x17bc21184f88467 0x14741a6424190a6 0x24fc45286c4848f 0x9ce52e846a8493)) (q (w 0x245213bc0110f99 0x1a0407581790bd6 0xfe43dd86370226 0x1c7c15682a5160a) (w 0x152c46180fd12aa 0xc9c26081d10a8a 0x9220bcc45b0eba 0x74604989550572))) (q (q (w 0x19f445c865d1221 0x74454b83f90cee 0x116c19e81790f92 0x7e40088179864e) (w 0x2c439241d184ee 0x1f02124c093012e 0x443e1801103a2 0x11d401b829a83a3)) (q (w 0x152c122803788ee 0x12ec09788ad0a8e 0x1540fc81d1048b 0x25dc1f941d183f2) (w 0x4600887a284ef 0x285c1f941d183a2 0x1ba428882b484ff 0x16142788637032a)))) (q (q (q (w 0x1dfc2cb859b0b0e 0xa1e26183e50822 0x1ba20cec4270339 0x99c0fc4289817e) (w 0x244c37441d183a2 0x460e8801083f3 0xe720e8c4271599 0xc9c07e828f839e)) (q (w 0x6042cb429b88b6 0x4743a6429f84b2 0xa7c151c2590efe 0x1dfc2df882d1396) (w 0xa7a152c0031066 0x20d214fc2ad115e 0xa7c3ef82a50d36 0xc41982590efe))) (q (q (w 0x1a9422d8470854b 0xfdc0c0867d0b2a 0x2c4c40b81130252 0xc412c877f0d5e) (w 0x7ae1eb81ea8553 0xab441685bf0fbd 0xaa41dd883503d6 0x109c20e84230dd2)) (q (w 0x96441982a5082a 0xa9600187cb0efe 0xaa622d832701f9 0x1f7440a8809011e) (w 0xa6c40a408f844e 0x16fc417877b1012 0x1564113895d04ce 0xa6e49484c50976))))))) (q (q (q (q (q (q (w 0x20bc40483bb0551 0x4e2154c2271062 0x1f4a09cc2270572 0x3f409485b70482) (w 0x99c22d8139124e 0x12ec2ac822712ba 0x2142094c929098a 0xfe428d86771172)) (q (w 0xcf422d8097152e 0x4e640685b70e5e 0x2a5c45c851b1325 0x1f4c1fc845b0cee) (w 0x1b2120c311101e 0x120431f89c9083a 0xaa409481390482 0x12ec22e822712ba))) (q (q (w 0xa6c0358929098a 0x89c133864d04ce 0x116c07e406d8ab2 0x1f84474886d0572) (w 0x89c133814b004a 0x2112012c4c50976 0x1c8419e875b012e 0xa7a07ec7d511d2)) (q (w 0x3f4094c29d0892 0x4a440c40fd8272 0x23c01280fd10da 0x12ec4ae814b0006) (w 0x15642b98929098a 0x4b43b040fd84ce 0x90417b88708253 0x9407e806b0272)))) (q (q (q (w 0x13140368129011e 0x257411385590976 0x9613380031252 0x1f040bc82450f85) (w 0x99c01287cd00aa 0xa1a012c011054a 0x1ae41982b9084e 0x11ea036c4250285)) (q (w 0x842047c4ed0666 0x252401b40fd887e 0x99c1224037956e 0x4b601287b68253) (w 0xc3da895d0f45 0x2c8c29d4139804a 0x13142008a568287 0x1ecc2df810882f3))) (q (q (w 0x9a43ac80d28423 0x8443d280030f6a 0x1074211857c81a7 0xc3427b82cc8423) (w 0x4e406942418b2a 0x460088025025a 0x198c1fc823108d5 0x41a069c86b0d46)) (q (w 0x15c0918001058a 0x1bcc34086310476 0x41e1fc88b10c86 0x49a096c0031065) (w 0xb1c33b412783ca 0x71a09cc3f9114e 0x151c23b4231885e 0xa1e1048534848b))))) (q (q (q (q (w 0x184a14dc53d075d 0x7d41bb429d8876 0x1c3c14fc0ef009a 0x1ba41f083e3105a) (w 0x115c2288105086a 0x115a152c3450806 0x10e4374806d07c2 0x2a6a036c185086a)) (q (w 0x23c434041858802 0x4b44ae87cc8553 0xad621d8acc8557 0xcf44c98247152d) (w 0x19f445c865d08b6 0x16dc40683f90cee 0x98403780551032 0xaac04e882f0f9a))) (q (q (w 0x5d2096c12d0022 0x200a0bac10b021a 0x1543e0424780aa 0x85c01383f88557) (w 0xafe44d886b046e 0xfda163c5d705f9 0xa4409242cb882e 0xfda092c235046e)) (q (w 0x21ac55883f90386 0x4e408341c39136 0x70409cc5410a7e 0x18442708126859f) (w 0x243c2e885c906e6 0x1a04148828d0c62 0x1b0c0e083f91546 0x274093c2cf0386)))) (q (q (q (w 0x4fc1fb41c18022 0x81c0dc41c387f2 0xf9c081804f09ee 0x1dfc0a5870f0f02) (w 0x173c07f41b981ee 0x8d40b38920840f 0x11c4664167813a 0x19741a6834f078e)) (q (w 0xb460e383f90cfa 0x6e41f38103054d 0x2cc077870f0f02 0x1dfc0a58113003e) (w 0x7b4181410381ee 0x23ac44d80ff0c86 0x106c14980eb1562 0xcbc2e885cf0d32))) (q (q (w 0x6e604e83f907ee 0x158c57f82ef0a4d 0x210442486c7046a 0x1a0433b867d0c62) (w 0x49c28183690372 0x27720dcc011013a 0x169419786f50d0e 0x140c0dc853f0272)) (q (w 0x4404e812706d2 0x2c07f85428373 0x173c19383f700ae 0xffa005c3f9065e) (w 0x2c31388410266 0x2e2bd809d07ee 0x15c48782070b51 0x1a0433b86311092)))))) (q (q (q (q (q (w 0x2e2bd809d0016 0x21cc37780ef0799 0x185407f81e50a0a 0x48427187ea8267) (w 0x173c33a813300ae 0x4e4193832f0ba2 0xdac00585410446 0x4404e81b906da)) (q (w 0x1944075893c8017 0x37419f8389027e 0xfe41fb827d0712 0x21042f4867f07fe) (w 0x2743fb86270c5e 0x107421186e881bb 0x4ce21386948243 0x14c416e83bd01c5))) (q (q (w 0x12dc27583d70822 0x299c2a682248273 0x2841d88ab0827f 0x6e620a84270e5a) (w 0x16d42a4851303f1 0x13d415382e90b66 0x160c3bf85930b2e 0xb8627b85ee83f3)) (q (w 0x7e42c984f501f9 0x16fc0e040fd8b06 0x10bc2168979105a 0x4b421387f70856) (w 0x22720fcc00301ee 0x10d426186e9037a 0xd403689790806 0x1b607b84270efe)))) (q (q (q (w 0x20b4005c5bf0015 0x135c41a81f900da 0x1d3400187f7025a 0x78c17d41bd8006) (w 0x15c41f80ff0c2e 0x178c2f4889b0c92 0x78e0758293013a 0x78c05980430ba1)) (q (w 0x27403083730c4a 0x10bc021c0eb0526 0x2a445434061885a 0x1ba434080770be2) (w 0x105420e842307ee 0x18438780f90056 0xa4c04e87f70856 0x2c1a0f1c72d01d6))) (q (q (w 0x100c0c684c30a2e 0xf8427884570b36 0x25e401a84350dd2 0x104416e41f989ae) (w 0x100c05a84c301be 0xf5c2f884550192 0xfdc37486810872 0x7e420a841d0846)) (q (w 0x172a0fcc72d0efe 0x2741938305009a 0x1ec12a42e781d6 0xa1420980e50a92) (w 0x16142cb82bd0456 0x7f428b407b85ba 0x8ae2618b070c12 0x8ac374843500f5))))) (q (q (q (q (w 0xf94261841109ae 0x3fc17d422b8efe 0x15c065807f05d7 0x17ac31885f10166) (w 0x1bf434085cf0c96 0x3ac149809d07ee 0x8ac1d0804280ff 0x202c03f8415082e)) (q (w 0x7e407c870f05ce 0x20d40f1800b105a 0x1fdc096822d09ae 0x4414982ed013a) (w 0xc0de872d01d6 0xc3e580030e9a 0xa2c57486ca837b 0x161427f85970a4e))) (q (q (w 0xf6c07781f50dd2 0x100c38783c107a2 0x109c0e8802b08a6 0x1b441685bf01ee) (w 0x952115c4d7106a 0xa9c2a282dd0282 0x166c58885930576 0x10e421a86e909ea)) (q (w 0x205c3e5877f0456 0xc0968427037a 0xc6a115c0030e9a 0x6fc2c283d707c2) (w 0x6fe533813f0dd6 0x1ba42c28ac500f5 0xac22983d107b6 0x53411d407b8efe)))) (q (q (q (w 0x53644d886b1162 0x7d415dc3030c86 0x202c03d80f90e1e 0x6fc41685bf05a2) (w 0xbb404e87f7045a 0x1cb40758293102e 0x10bc21683fd0856 0x8ac09684d7106a)) (q (w 0xc00887cb037a 0x2e42e485ec80f7 0x2cc06580c9003a 0x88c34085eb0be2) (w 0x1ec20a81b907ee 0xa4c04e87f7085a 0x8ac39680eb0022 0x1f2c09684d7106a))) (q (q (w 0x3e4387401d8006 0x164a03dc2a5053e 0x2e627a83330692 0x374000801f0475) (w 0x2cc30682c503da 0x178c37982ff0606 0x16fc03d814d0c86 0x1fdc11681bf105a)) (q (w 0x20d4149881705da 0x27439680eb09ae 0x7c0d08af080f7 0x17c4059823b0196) (w 0xfdc34085eb0c62 0x52c00e807b082a 0x1f2c04e87f7025a 0x3ac0088293037a)))))))) (q (q (q (q (q (w 0x1d34001822b0e5a 0x2643a6401d8006 0x1f7c3bf812d04ba 0xc3e58003003a) (w 0x13cc0b4830a803f 0x4203dc25d0426 0x1ac424240cb813a 0x59414d83fe8343)) (q (w 0x9ea0dec4ff067a 0xfdc1918901082a 0x8ae44d886b07f2 0x7142a0845b0249) (w 0x11c2e785f70bfe 0x18c445c865d069e 0xfe434086770cfa 0x25743f94047838e))) (q (q (w 0xcf402341258f7a 0x49406580110296 0xa6e216842f003e 0xa7e4ae806f1029) (w 0xc9c14f822b0f91 0xffc342886b07f2 0x441a2829b067a 0xa6e065801f025a)) (q (w 0x5c41128609066d 0x1e44526835d02de 0x8c404416f87ca 0x8e130895d0ab2) (w 0x1f0c31881730449 0xa4c1fb80610d02 0x3e438f84150e06 0x10ac0c281d1089a)))) (q (q (q (w 0x15bc2a383e50e76 0x14e2030c4c10802 0xc8c1b383b702e2 0xffc342886b07f2) (w 0x151c0b7833900c2 0x13041f284010ade 0x4943e482ab0f82 0x4414d80238046)) (q (w 0x186096801f0196 0x11c51986b313b5 0x52c217842d067a 0x6f403080cb0022) (w 0x221a023c0610b7e 0x1f940e0416f84c2 0x1bc4968247098a 0x1842df801f04c2))) (q (q (w 0x17ea0b8c42d085e 0x122c16182c503da 0x190c35682ff0606 0x3ac0e083fd029a) (w 0x10040e8871f0526 0x5c43de87c10e76 0x52c215842f085a 0x13fc00880cb0b7e)) (q (w 0x18400f812d008e 0x13143f2800a82e3 0x984037892d048e 0x9120b9c061003e) (w 0xa4455141c186c6 0xb0c162853f0bf6 0x21240d18a7512be 0x16fc1fc86771172))))) (q (q (q (w 0x14fc15f86848347 0x70419c816507fe 0x1f0c2b781a30646 0x1f040058401098a) (w 0x5c40b987bd0556 0x32c00f80110296 0x2e02380610b7e 0x1a8c069857904fd)) (q (w 0x1ab4488404790d6 0x116c54b80470cb2 0x108c05d4061864e 0x17fc0e240cb883a) (w 0x48c02385cf0d5a 0x274582832708b6 0x28ac0654047867a 0x1f3c3e482790aae))) (q (q (w 0x494023829f0f86 0x116415740d38296 0x4ac23d84750646 0x13f456083a309ee) (w 0x1d7457e873b0aae 0x7cc25d806f0f9e 0x10ac19e80d300c2 0x4b400f800b013a)) (q (w 0x13344b440618022 0x1cec2ab85831582 0x7cc03787cf0eba 0x28cc1fb8047082a) (w 0xcf41ff868510d6 0x440a5809d00c2 0x186005812d003e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6247244621162532862840330510303236),(1,991336),(2,824248351939559476),(3,76473819184913245789298850),(4,37887460549781589250162963966414004372),(5,761178163128369217),(6,119860593524869),(8,92915846938676),(9,119860593524871),(11,119860593524883),(12,33249297417062336535273510),(14,1116985623434821697),(15,136350784110696),(17,42041886105151394552297852197358968852),(18,815244448400998452),(20,515044718053547161499015979150),(21,1117014768143827089),(22,574473093789347045242760929446),(24,136349911810069),(26,1085488470368190623),(27,4706086065038592513243473882980516),(28,112163609419941),(29,61147084234341886817455780249299451932),(30,13826056329),(31,614073876825574464719038480456),(33,21103644618594618203990368988422184977),(35,76468395468296325855354920),(39,549700692219197857197966221469),(42,136902688047273),(43,11363649248705133256724),(46,11400556238304780255240),(48,761166618121805889),(50,54405167169398070011396100),(53,74962293052073579082129528),(54,76473708761146284838199416),(55,136904567087273),(57,4503209963429913108658319292170375),(61,626470506403660189539518193826),(62,22952001615),(63,2576128493480862087911841837850641),(64,1261045830962544645),(67,9335097462319832539309),(68,4219246330294769081509776649846929),(70,11806492703664571260945),(71,8892375604549394178212),(72,9335097462319832473769),(76,76471679362600695279927455),(79,981897982156013608),(85,519972726879272356978646127402216506015772),(86,229255154540621),(88,1139511872942481556),(91,4685950428514429214786),(92,9335097462319430082761),(93,119860593524918),(94,9335115454174863917218),(96,139102919237789),(98,3911115109379095412740),(101,139103053660342),(103,121506840617095),(104,7121303497298836471967),(106,187473511129126),(107,139101643718728),(108,9408979025200283902107),(109,402913099930017104502027374836760304754692),(110,6267878622059537458210198103007285),(121,1860056472676327497),(122,58337460022479933414908066),(126,631425893744251071325409615992),(127,14905541226988472623148),(128,75564874335441879278198931),(129,1716584345501717933360130482720538597846480465191904641029),(130,120960776265888),(131,174245675832670024294448439018715267637268),(132,12080627764),(139,89464348029149190027550728),(142,626454788412605287701530558623),(143,626464157919780223451028275360),(144,1139547059999326328),(147,1427420574925851351199706014650900502309937172),(148,1121522214719889577),(150,138549807366248),(153,1148557004878659741),(154,810742502202318980),(155,1026915284316102788),(156,42041723994456085546624145559089578143),(159,9335137994716076122276),(161,596758434119231254397963542704),(163,108202698219667893541732356),(164,95668787273862),(166,126034206367935294454800404),(168,76471679385119243172593823),(169,139101106847808),(171,71335183677961894102401192),(173,9334921797192333525152),(176,454914144798801961),(177,11732417495893935464487),(178,4722938507100114632774),(179,762601289891232570552237834280),(180,869299743725289634),(182,76471679389622843135508640),(183,136903694672041),(186,1044936280432255139),(188,140204444295337),(190,7748766889280406221359176372519006),(191,1148557005415686172),(192,76473819184913246393303202),(193,5132063716899214248877074169438356),(194,1121528813266215072),(196,626466575771392427262316134560),(197,1085488470972170385),(198,864795044384989340),(199,13614165544744260255785),(200,76775866172376166591381652),(201,229254952984629),(202,102266259734690),(204,9076667380160534036652),(205,468426043192541192),(206,76473708761152881907966072),(208,1914090321752113222),(211,9150589483137300160632),(214,27716730953),(216,11363487112520941248532),(219,67798375982450341819159346552366448702),(220,76473708671047347946823730),(222,4722938502151708328009),(223,626470506108633883748926300316),(225,102762605782353958121209876),(227,3911115110478741282882),(229,70124745022643199228035236),(231,1107986675685302447),(232,1139532766012235933),(236,16108085391),(239,60487095108637490171915278097915912212),(240,14610330271413866733609),(241,344406964617148460077690225572458405568565),(243,1004414879170551860),(244,1139536064882180124),(245,626470505813427430125217325218),(249,139103522766948),(251,1139532215181967388),(252,189339732056175633098141700681341534534848752566665236),(253,75564874335441879613825181),(255,191321265004572),(256,1085473625552068770),(257,72845455265533977341075596),(258,27448066069),(259,38387305779781416484438020),(261,13577380161132121882672),(262,32039965719552235623956508),(263,9335137996364538290321),(264,1139532215585505332),(267,12544236369672080097284),(269,188025011920966),(270,136904567234744),(271,59485103004314121826291399733513887748),(272,38387564205343481669427208),(274,9335137994716478775460),(277,126039851832803862069551124),(279,9298028308494352777280),(280,38387305910399550244823106),(281,9335119980315284979874),(284,139104999669917),(287,68915560944111235617292316),(288,5132068668961639770323972164681887),(290,1112516666678870180),(292,9334953322389724266517),(293,104465954168998),(297,1107989974287311029),(313,3837377684776195489828),(315,3984965149814424305732),(316,9408979014206577410160),(317,762647537650246963435265237012),(318,3911115107729827995714),(323,72846562344937562890936489),(324,74961001793487122862399608),(327,76473634739991057324744866),(331,11363433064927097757716),(332,1148557008100139191),(334,140200082071711),(337,76473708526966802272821368),(339,1139514621251829917),(340,187468880183304),(341,1121497474500206664),(346,1148538865755349149),(349,21269676351802334464968683356634218516),(351,126034206367935293985013780),(355,2596428236361126722893403149271088),(356,1107989974287311011),(357,186923083866132),(358,869299742987010207),(359,1427420573762736282637732098027098035318054932),(360,2292174759936359333758852078780436),(364,77078355922229802355146912),(365,17114267811),(366,860288145685758111),(367,1148522920622260386),(368,1148557008569860269),(373,8194885799887723269925692030418976),(380,15053115179580162408514),(391,22884892745),(397,981897982156251301),(398,13826056326),(400,124804368744580),(410,112163609419908),(416,136903761911942),(417,131957436039342),(419,1661888742619365449),(420,1130533264413204676),(424,972891882077593760),(425,12101532530700077006889),(427,4685950428514630516740),(429,74355727132377067843477652),(441,15053020595190753755202),(446,139105000063069),(447,7121271971551890391199),(454,1139516821281816738),(456,1139529466739392672),(458,139101979844796),(459,887303695062114436),(462,1139514621721690274),(465,77078097798411661318832287),(472,20737392660),(473,8191327260058758414495),(474,628947895979257966596365500564),(477,77078355904215403845820578),(482,6896333734051585950770118976045076),(490,71939277553794800009076881),(509,27807802878564067291856908),(517,9408668240540568223906),(520,9335137996364538290345),(528,3837377681476385538089),(536,76471679362600695279927456),(560,76473782548131927001776290),(566,631425893781140035533712720034),(567,626473226339342499452137414834),(577,76473450290564718738555040),(598,139102985756733),(611,9334921797192467628177),(613,5132068668962635908014202881851551),(614,9335178522162974015650),(619,140204712583327),(621,869296994543542434),(628,32946918338680239438708780),(647,9408979023553701380196),(650,136901949841589),(651,139654017433774),(681,9335178533160573698252),(693,9408663734191490588829),(703,631425893006349783183461523637),(704,9335137994715271078064),(723,8043721781722874454198),(725,626473226634503924777362038946),(731,138553767559237),(732,138553096519884),(737,1144034166146932862),(738,27985149972),(740,26642759684),(743,27179630596),(744,27448066052),(745,16912908309),(746,2810165),(748,169329019019317),(749,131953475846165),(750,3481873),(751,51683221118996),(756,3514649),(757,3547417),(759,140204713017532),(760,3547421),(761,17114136616),(766,101167217795220),(768,1085493417432424617),(771,3481897),(772,1139543212446818480),(773,3547433),(774,14093889002892973293659),(778,1819512527466643500),(782,1144020420842160254),(783,128453091209504457738747952),(784,14499618272979467206722),(786,14942340130748496445506),(788,2531609),(789,160950945671151468505186172948),(792,3547445),(795,1085469776657326242),(796,1603340847951945764),(802,1148557009711120574),(805,3547457),(807,3689691127900640133124),(809,12215287829),(813,1022569908137001291624625897476),(814,3481929),(820,14905446628856040955950),(821,1261023839924658184),(823,1026940575633997924),(828,103065648997597245069918256),(829,125356405981205),(831,3514709),(833,9335137994714465509540),(837,3514711),(839,900800198816596040),(849,3416421),(850,3481957),(855,1031427681043259561),(856,3481959),(860,846777347407683732),(862,1080983771162443888),(863,12953501857),(864,124524082295756912652320816),(867,3481969),(870,227057339220018),(876,4722911454162711871520),(877,881506399244266231986032812052),(881,8892375589155761586312),(883,6247244621162532862840330510475284),(884,1117012568181407864),(893,9076653871010986516646),(900,109960826789897),(901,1026899887998705680),(902,140204713050224),(907,131950053367873),(939,15053034108739421585474),(941,1612358493171130438),(945,1031424932129874068),(951,1477236208484032553),(958,76473745654667421699965096),(980,109963242954804),(991,1080962875139153972),(1001,1144039663100477509),(1011,1144052852475240513),(1018,846777897163571333),(1020,1116972980930379896),(1052,131953610137705),(1054,107901352276055761768742960),(1056,3383639),(1060,3383679),(1062,626472924403049034315885772984),(1065,140204712886460),(1067,22884892742),(1068,136350247354432),(1069,11400664334043095466032),(1077,3416405),(1078,8597047495454515265576),(1081,316951037510537185169835950112),(1082,136905372541112),(1086,414368551261077512),(1088,1139543212245614780),(1089,828761849185280148),(1092,1139548159443738805),(1093,139104998891581),(1098,1139548159443640477),(1101,3416373),(1103,1535760461839237140),(1104,1535756613347213332),(1105,306273915075067924),(1107,3837377684774584614932),(1109,855785096552505513),(1110,1121531562716209321),(1112,27984953364),(1114,32038969451238373185609732),(1115,70376864907284),(1116,3383655),(1120,118761215754333),(1121,139104999612573),(1122,2793769),(1125,1148557009711120606),(1127,1148557009710989502),(1129,1144046255405473857),(1133,1139543212245295261),(1134,4722938502149627576337),(1135,12544848947193273139292),(1142,109962438058089),(1146,12080873493),(1147,31433842382078812738453512),(1149,12101519016052702871593),(1151,1026930678283411508),(1152,125357748830277),(1153,846777897297813668),(1155,8449437548707872874653),(1157,12101532526851584983081),(1158,1080989261941514281),(1159,11363649242107861958661),(1163,267426484283635815526437519368),(1164,89464680070542517336350758),(1166,1121499673590669445),(1167,3837251568591855321096),(1168,169328347856932),(1169,22079373332),(1172,136904768413877),(1174,136904768413865),(1175,14093889002891697963059),(1176,76472970796818191319736488),(1178,9335178530949804883988),(1179,136903694672053),(1180,262463237560108839246212947972),(1184,2596462902913799258717260348112944),(1185,136905708339401),(1187,267426484283635801780595769380),(1190,34154847844943360432537620),(1191,10920940906132697063462),(1192,10920981438529343397926),(1193,945894393560854487196217425982),(1194,12215091221),(1195,76473745600617077198487733),(1197,1139511872942645421),(1199,14093889002893577429086),(1201,186923755315220),(1204,1148555360443285663),(1206,316946806270231605805400326182),(1209,1139529466739499168),(1212,1117025213639000224),(1216,1612349146718289993),(1218,1139548160853319868),(1220,9335115476717939490980),(1221,8191210148874247463057),(1225,1612349146718314569),(1228,1612349146718314534),(1231,139100838273117),(1232,8191183131675536392351),(1233,869295895434616992),(1237,12953575550),(1240,136905708085432),(1242,10470203527),(1244,911162558709727164258098479149),(1245,22952001609),(1248,77078097884006443725979810),(1253,1139543211641315501),(1254,139102986404027),(1257,981897982156210240),(1262,103367068710182268959211524),(1270,1639371844329504817),(1273,1603340298196131876),(1275,153934379614213),(1276,1139548160517439645),(1279,106115557138460),(1280,1139516820879220884),(1282,1139516820879220900),(1283,13134550210374026240036),(1286,9335043396581295685780),(1288,1720445434923409502),(1292,12101532530700077023273),(1293,1261048030589878292),(1294,76473671809121789301661864),(1295,10920940921525859852293),(1296,1261030437799755793),(1300,1603340298196131908),(1301,1148557009711145167),(1304,14905446628855839596585),(1305,22817562677),(1306,7121289989799294664863),(1307,1148555360443310239),(1311,1139543212245352635),(1312,75264044833085625088704680),(1315,1878059875465732164),(1316,103366442524835),(1319,70126110225837986101665990),(1320,9408965514404019552462),(1323,140204444549336),(1324,8560262142083443261511),(1325,74961444515344891086233720),(1327,1032535084037082625523725967380),(1328,104465954168871),(1329,972891332455694495),(1331,1139548160853319900),(1332,9224480046622554079378),(1336,8892375604549595537584),(1343,1121531563320582328),(1345,1720445434923434075),(1346,227055929729062),(1347,999886538786611342),(1348,1148557009912316094),(1349,85840706476247293465100300),(1350,3837377684774920159252),(1351,55530236444692),(1354,1085497268139270320),(1355,3984965149814424109076),(1356,1603343596999450660),(1358,186923352809492),(1360,70376864899125),(1361,306277763567206420),(1367,8191286718315256610975),(1372,314468810017930061361778638892),(1373,932349588215693471),(1375,13134550210372281212969),(1376,1148557009911931039),(1378,9335178533160036696237),(1379,4501446939737518915604),(1380,1148536666195222673),(1381,9335137996365948010660),(1383,71335183677961894706487477),(1384,120960776274015),(1385,71637415128356456089854150),(1386,8892393620597372231855),(1387,1148557009375502556),(1388,8117540284314816872607),(1389,911162558709727164256689332265),(1390,1121531562716307637),(1391,3911007013090755969028),(1393,1062977070777794597),(1395,8892375597402300121224),(1396,15975456864322929950752),(1397,38688024583653881635291168),(1398,901327947130241644524191711273),(1401,887308094182588581),(1402,71335183677961894706446504),(1403,1148557009912447198),(1408,136902688039093),(1410,468429891482976276),(1414,9335137996365947805872),(1416,139104060407987),(1421,89464347812967061796225029),(1422,140204511256735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34e49684c501ad 0x34c3e781790f81 0x4b400f806101a7 0x8943bd400b8016) (w 0x34418640618216 0x34607d81510626 0x5bc200876d0e86 0x1bc3a241258556)) (q (w 0x1bc3b8412b8e76 0x11c095406f8eba 0x1ba095c14b0e7e 0x3440a58767008e) (w 0x1be00881250256 0x1f54496804710d9 0x157c03787bb0fa2 0x1be00880550296))) (q (q (w 0x1bc13482610f75 0x34645083f680df 0x49645c884902f9 0x4ae29f80c502c9) (w 0x5b2096c11b1609 0x12cc3e441659346 0x12e43e1416f8f86 0xee446741718f82)) (q (w 0x10820b9c5830b62 0x5e61a287ad11fe 0xab40c484491261 0x161c114846e82fb) (w 0x68e524895b032a 0x61c0e0c14904a1 0x6245208931019e 0xab452482271402)))) (q (q (q (w 0x150445340cf84be 0x7161fe82d08313 0x144384876d098d 0x10d4009831c8453) (w 0x1c0c1f3845506be 0x91e53180410096 0x574490822303c1 0x2ea0f0c60b0c62)) (q (w 0x78434689dd080a 0x1cec4b98a63048e 0xcac19785c90d7e 0x46c22d88a70646) (w 0x1ef404e81710f92 0x5c625f8401068a 0x1154531841d0b4d 0x1afc39d897308a2))) (q (q (w 0x15bc0b8842b048f 0x4b43e041718802 0x260422c847684ff 0x1f240f084ff0226) (w 0xca411586b10b92 0x1a3434286890646 0x1ef404e83ff0336 0xa6e3e08051067a)) (q (w 0x122c4a985d91169 0x1ac437b84ff022a 0x1a2c0b7863103c2 0xffc14d868d0d12) (w 0x247c19485c90f86 0x1ef43e08051067a 0x14448f80b7013a 0x9fc05bc7c1067a))))) (q (q (q (q (w 0x1e2c3de809d02e2 0x5c612f89b082df 0x1d0c13fc0fb0905 0x117c09684c90eda) (w 0xb4c07d81648537 0x1dc413f874482cb 0x5943a1427f8992 0xb240b641658eda)) (q (w 0x254c27f874a82db 0x268c0b682c105a6 0x1ac437b80b301ce 0x1a34344868b0bd6) (w 0xa7e0b2833d07fe 0x247c152c315038d 0x10b41fe8165055f 0x9fc53f829f085e))) (q (q (w 0x2740b882290536 0x5960b7825f0ae2 0xb4c07d89a302d9 0x97c0b2873702db) (w 0xb5c0d1416582de 0xab407d815b061a 0x2b742b9817d0e76 0x1e8c13282ad1492)) (q (w 0x5b439c40fb82ca 0x33c098819882b7 0x97c0ad8227140a 0x33e037816501f6) (w 0x11cc23a82b115e5 0xfda07dc4eb130a 0x18c433f823b1116 0x137c23486a90d4e)))) (q (q (q (w 0x1f0c08d845b126a 0x298c39d415b813a 0x10d405d41658d7e 0x1cec0b2824702df) (w 0x27405b416592e6 0x10040b240b78f7a 0x56c22f80b70d7e 0x1e2c06785590a8a)) (q (w 0x2de067855900de 0x56e13282ad1439 0x255c22482410e75 0x994156888902b6) (w 0x151403787a30eba 0x2de05b80cf0ab2 0x19f431886a50db5 0xa5c37340cf8d02))) (q (q (w 0x5c64d8880e82cb 0x160c12f8a370e75 0xb2422282d882fb 0xdfa0ccc29905aa) (w 0x92c158838d0392 0x97c4d5861d0ea2 0x1cea0d1c7870f9e 0x5f42b98a370332)) (q (w 0x5f605b81a30b06 0x5f42ab85590f9d 0x18c411d40b7816e 0x138c49c899882fb) (w 0x19dc06788b90d9a 0x88c0b1419988b6 0x212436689990b5a 0x1b6a0b1c45b1172)))))) (q (q (q (q (q (w 0x189c350823b095a 0x6641fb841502c6 0x46c22d88a7065e 0x17544ee416389fe) (w 0x58c29f857b1242 0xcbc2e7863b0656 0x27408d845b114e 0xcac19785d105f2)) (q (w 0x116c25f88a70fba 0x4b43ea84010ade 0x2743e8878d0236 0x1f520b1c0b700de) (w 0x12e44a141998802 0x8a620a85de8347 0x1f52120c1a30faa 0x8d2123c1a3061e))) (q (q (w 0x254c2a088b504ea 0x1bdc08a84850916 0x1a2c31881e10d62 0xcf41ff868d0d12) (w 0xfe419485c909fe 0x9043be87dd048e 0x1f5402887d1045a 0x1e340b187d70346)) (q (w 0x78605b809d00de 0x10b41fe81c7123d 0x1f5402881e1085e 0x1e340b187d70346) (w 0x2dc037809d0fa2 0x6620a9c0b702a6 0x1a04305815900a2 0x6cc2cd841507ee)))) (q (q (q (w 0x4ec1ce89030226 0x9440e782dd0126 0x89c28a835b0ae6 0x1e343dd873d04b6) (w 0x54c3d2876100de 0xb841d1406f816e 0x54e46782e9073a 0x2dc03785590f75)) (q (w 0x20441938a9680df 0x1d1c12f816c816f 0x56603787d90f8a 0x1bc0ac85590f89) (w 0x56620087c080df 0x9a42b7878b0942 0x1bc246857104be 0x1e3449687ba82c7))) (q (q (w 0x58c20087d50942 0x58e037848d0ade 0x50e27582130285 0x5b62ac82690f15) (w 0x6663d988750f55 0x12540b681590aed 0x1564037848d0926 0x3ec3e4416d82c6)) (q (w 0x151c2a280fb8f86 0x126c13482650ab2 0x1564134878b091a 0x123411680fa838f) (w 0x100440440fb8296 0x664156815b130a 0x3ec0a585770a8a 0x1514246849b0942))))) (q (q (q (q (w 0x3ee0e385590a8e 0x50e2bb81431099 0x50c3e4849902b1 0x15642a3878b0f86) (w 0x3ec24681c70aee 0x1eec037816302da 0x243a037c1630ab2 0xcbc0c480a30762)) (q (w 0xf4c29d40a38146 0x161410083330636 0x1dc207dc47508e6 0x4443aa84a91596) (w 0x3ea085c48d0216 0x13ac4c28a3f0a9a 0x1d543cd879501f7 0x2c343ca41438f26))) (q (q (w 0x153446f415b8f26 0x13ac4408985082a 0x5b624e800282c7 0x1a8c1fb899f0db5) (w 0x1d320e3c89b10d6 0x216418687cb05a6 0x108c52d808a83c3 0x1c3c01583e7083a)) (q (w 0x1d32045c0410096 0x281409b895b146a 0x90612e87ca826f 0x1dc387804b0cd5) (w 0x1a0421c85eb01c6 0x109c1fb86e90e5a 0x47c20a841d0846 0x2743bf874d05a6)))) (q (q (q (w 0x1ed40f0826d10b2 0x3ea03bc06f0296 0x216418640fb896a 0x1dfc09b813102d2) (w 0x1fd40378a050296 0x47e3e58257044e 0x10c209bc07700de 0x1dfc3e5825d10b2)) (q (w 0x97404c416980de 0x5a60b4879c8133 0x277209bc06f026e 0x18bc420867f0596) (w 0x8ec197832b0c4e 0x78622d811b114e 0x222123c3e50b01 0x262438784f507ce))) (q (q (w 0x1054191813501d2 0xfdc1fc801b13ee 0x594317867f042e 0x78440b814d0bc6) (w 0xac440589a3060e 0xe340dd87cb0296 0x1fdc14587b50efe 0x1cb447a874d1042)) (q (w 0x91a00dc2ad0566 0x125441688170402 0x19aa044c77f0936 0x18bc045870f0bd2) (w 0x38c0b2830700ea 0xb3400d842b1346 0x1f2c15888590e9a 0x1dfc1c681bb0112))))))) (q (q (q (q (q (q (w 0xacc47a872d0f6a 0x20843fb828b055a 0x1bc40581370542 0x9040a8874c8037) (w 0x22aa044c06f0efe 0x2243ce40e984ba 0x6e03781370036 0x1f043e480fb0f85)) (q (w 0x42c3bd40898eba 0xa07dc4af0296 0x12440a14135893e 0x4de09a8003091a) (w 0x123454a807b0111 0x1a3a03dc2130006 0x22600b800d0026 0x220429d841d07ae))) (q (q (w 0x1ec304880309d6 0x123409b82130922 0x2643a5407b8006 0x4d403d879b0f92) (w 0x26624887ac80f7 0x84c0ba825d0eb9 0x123403d87550ef6 0x20203dc1350006)) (q (w 0x22dc370864f0bd6 0x10642e240818aca 0x4de2b280810dae 0x1ee001849700f5) (w 0x4da0a1c4910005 0x6a09bc8b7062a 0x504016407b80f6 0x8040ad402d84ba)))) (q (q (q (w 0x54424b879a82a3 0x1f0a0a8c003091a 0x91c3e0402d805a 0x13ac29981d701d2) (w 0xb6001848d005a 0xa074c25d01e9 0x3a607480f59072 0x3a20adc6290475)) (q (w 0x50c0a884db005a 0xab415082b1071a 0x1dc424b8060805b 0xb408887550286) (w 0x6c03d81350006 0xb624b88148037 0x59203dc4ab0259 0xeca074c6310376))) (q (q (w 0x107421186e90872 0xd14201842b08a2 0x3a439641358e9a 0xa2c159838d0d1a) (w 0x4d419e807707fe 0x21643a687cb05a6 0x1dfc3fb88210036 0x5a403787b5013a)) (q (w 0x1de00d816d00de 0x1bc03b82ad023d 0x98c097803681d3 0xdc2498816806f) (w 0x3a43ce801f091a 0x1dc156801b068a 0x6c0b6806f1042 0x7e24b87dc8037))))) (q (q (q (q (w 0x1f5c51f8637048d 0x1e343b087dd0286 0x1f7c001849f0faa 0xc24b801b00de) (w 0xde00d806f0fbe 0x1de20e842313a5 0x6c03781430fbd 0xc24e803681d3)) (q (w 0xde00d806f0fbe 0x18c445884650475 0x14ea08fc68d0d0a 0x39439e4135842a) (w 0x299c03b83b9077a 0x14c42c38281050a 0x13ac12383e50c6e 0x1f7c001848d0ec2))) (q (q (w 0x1f5c00f806f0036 0x127c3c687d501d2 0x6c03787df0006 0x1f7c001849d006e) (w 0x227a00dc01b00de 0x10540fb83f70526 0xde0fd8194803f 0x14e2037c401101d)) (q (w 0xb7412a81d30392 0x1aec0ef4077832a 0x19f431886a50ba2 0xcac19783f70d02) (w 0x27408d845b114e 0x88c56f40e9892a 0x6ec31886cd0362 0x11a40ca86a90d42)))) (q (q (q (w 0x137c27985790b0e 0x229c2cd8597065e 0x125422d801f803e 0x1db43f288030236) (w 0x15bc04e8401100a 0x7a0a8c5590036 0x200c08d845b013a 0x12fc402876d0fca)) (q (w 0x7e00d8151091a 0x2741fb8495019d 0x16542cb84df082a 0x5a6135857082a3) (w 0x5a42a281510f85 0xbb400f87c1097e 0x15644a1401f8036 0x9ac0cc4151897e))) (q (q (w 0x7c0a8c7ab02a2 0x7e28c801b05da 0x1a940b6c4950c71 0x8ec49a862d09be) (w 0x144429841758236 0x954160862a8333 0x5740aa813b015e 0x88c4f985cf1462)) (q (w 0xcbc56386070d4a 0x153c2bc862d062a 0x116c0ba823b114e 0x6c145811b092a) (w 0x100440141c9813a 0x200a0e9c5590392 0x74c2b784bf0392 0x5d20e9c01f0ab2)))))) (q (q (q (q (q (w 0x5a42a287c3013a 0xbb40e987c1097e 0x54400f828b0036 0x7e28c801b05da) (w 0x173c45a8a31128d 0x18c411d81b1051a 0x166c26f816d0d52 0x229c19780e9082a)) (q (w 0x125400d811b08b6 0x1fdc410851901d3 0xb745304151813a 0x2bb44f6819702aa) (w 0x125408d85d10d76 0x146417682710e9a 0xcbc00d877f0fee 0x125422d88a70656))) (q (q (w 0x1a943da811b02da 0x46c11d862d0c0e 0x1ed440b81510516 0x7c3da809d003e) (w 0x261200fc01f0f96 0x13ac2a2854715ea 0x68c06b41518966 0x5a60a881a282ab)) (q (w 0x145c1de8a870e11 0x14c405980b50376 0xa4c07580c902ca 0x7dc3a184470882) (w 0x16740b488050fca 0x17ac31885f102aa 0x1df420a83f70d02 0x12cc0a8856f09d6)))) (q (q (q (w 0x2d604e801f0036 0x54405a81a30f55 0x6a423a40b5803e 0x9c412740c982ae) (w 0x109c0d582bd0502 0x15342a88a67130a 0x13ac12380c90a8e 0x6c176880b096a)) (q (w 0x2d43e5801f016a 0x2d62ac826a803f 0xbb443a84010ade 0x1e743c984bf0036) (w 0x274096401f803e 0xd5c1ff412d8956 0xaa20aac6771082 0x10540f483f701d6))) (q (q (w 0x1dc403b41698036 0xd0203bc5870a9e 0x14b422681db028a 0x144403c83bf00ee) (w 0x65416e83d70872 0x161c27984f10cde 0x5a42cb859b0b0a 0x1dc433d80510e8a)) (q (w 0xa9a03bc559025a 0x3ac37387270376 0x17ac31880b30362 0x1dc4408828b0d02) (w 0x8c41ff41458fd2 0x178442081a984fa 0x74e07584170166 0x13c430483e115a9))))) (q (q (q (q (w 0x1a6420d84050cde 0x1dc415387e90ba2 0x76e39380f7006a 0x2c4422b856d049d) (w 0x101433784f107c2 0x76c2e886990836 0xa9c07b82e3006a 0xe2419481d30e4e)) (q (w 0x5a40a283f707f2 0x206c33d80510e8a 0x20443b887e90a1e 0x6c2ac8077025a) (w 0x1f0c096801e806b 0x1d5a01ac01f006a 0x247c48b842f040a 0x1ea40bc845b0336))) (q (q (w 0x23fc3d380510212 0xd43d684ab068a 0xe5401c4035803e 0x26142a6847308ea) (w 0x21201cc4b309d6 0xcc017800d077a 0x864089847b066a 0x14c429d89350356)) (q (w 0x111c22488f5031a 0xbb4211841d084e 0x12cc2b784eb0036 0x1df401c858f02a2) (w 0x38a03bc345005f 0xef40d5873905ba 0x112422085310a76 0x1d642b78211088e)))) (q (q (q (w 0x15c401c807704d6 0x13ac259877d02a2 0xd1400d82ed006a 0x124c0234035803e) (w 0x1e52023c7890f1e 0xd43c48047005e 0x2602017c01f068a 0x11d424686e70a12)) (q (w 0x22e414b823b0226 0xfdc34086770c62 0x150439680a10526 0x10540dc8427106a) (w 0x261444085ef0a9a 0x13ac00d87f71042 0xfda01ac12d102e 0x210433f83ff078a))) (q (q (w 0xc9413d86270c5e 0x6c437340478646 0xfe4340863100ef 0xcf404e801b008e) (w 0xa9c56b81bb106a 0x1fdc41080c3084e 0xa2c09688170efe 0xbc3da879d006a)) (q (w 0xcf410f4047803e 0x45408c88b90942 0x150411189350cee 0x10540dc858f07ee) (w 0x13ac00d87f71042 0x51601a812d102e 0x122448f80491169 0xcf435685410446)))))))) (q (q (q (q (q (q (q (w 0xc8c24688b11546 0x65c0d7898908ea 0x299c2a68587057a 0x1fdc41082ed028a) (w 0x4b440b84eb0036 0x1cb405080350516 0xbc3ce80470f6a 0x20a406d401f803e)) (q (w 0x5b2017c8310ffe 0xa3401785ef09be 0x1a94305811b0476 0x1a0431881b10cfa) (w 0x1254051403587ee 0x5f201ac11b006a 0xfdc01a86810516 0x1b0c29140358236))) (q (q (w 0x137c2bc8940808f 0x29a2024c59b0b2e 0x5600a810f0222 0x129c2f784df019d) (w 0xa2c149872b0e62 0x1a04318811b0476 0x214c14581748143 0x43e41880db8b06)) (q (w 0x170c3a880f708ad 0x203c21385970b0a 0x138c45a414580de 0x1a94111891902da) (w 0x18b42bc86cd0c0e 0xa2c11d81750c4e 0x116c453832f028a 0x129c08d87ff1052)))) (q (q (q (w 0x36c00d8427021e 0xad43a240db884e 0x36c401881b0802 0x15640e440db884e) (w 0x20743f980e90f92 0x71c26f804681d3 0x312023c4a70b36 0x1a943ad8a8313e6)) (q (w 0x189c31688b91092 0xcac023828b0476 0x13fc4538315065e 0x129c0f8811b08b6) (w 0x3a4023c01b0b7e 0x19ba06dc0db084e 0x7445318973086a 0x200c200874501ee))) (q (q (w 0x191206dc01f01b6 0x2b444ee41458686 0x1bc34285c3082e 0x161440787311052) (w 0x10542cb8853038e 0x88c0cb802e80df 0x18b456382bd0c0e 0x8ec2bc85830b0e)) (q (w 0x116c037828b02ea 0xcbc519811b05da 0x129c05083f90656 0x6c01a8415021e) (w 0x2afc45a402f83e6 0x1a9426784e31232 0x19f406782230c16 0xfdc06880a30d02))))) (q (q (q (q (w 0x11a01ac4a70236 0x6c0748035082a 0xa4c07582ba806b 0x1c9c0f885bf008f) (w 0xbc01a87e9102a 0xbe00d801f01b6 0xba01ac83d1531 0x10d404f402f813a)) (q (w 0x3dc0e88973020a 0x1be2008737084e 0xe844248a83024d 0x10741fb809f0cee) (w 0x1e3c3cb84150846 0x25b2050c01b0b7e 0x9540fa80a38276 0xaf407c82830dfe))) (q (q (w 0x137c0da8973099a 0x165c2c98553031a 0x123c22d875505da 0x1132067c79b0f2a) (w 0x1fa06dc3d10872 0x10ac37f812b082e 0xf6c4b9844d01f2 0xcbc19580db013e)) (q (w 0x15e42c28ac7020e 0x1cdc2ac80a1019e 0x10043c787970f16 0x16fc149848f08b6) (w 0x17cc3d084ff0036 0x1e6c3ca806f0e36 0x7c017809d0f26 0x12c07788f6805f)))) (q (q (q (w 0x287c46283f880df 0xb3c06840a1865e 0x281a067c42d085e 0xec10686c30d46) (w 0x6c217842d019e 0xe4c57189348077 0x68a05cc0b909ea 0x22c432140cf8aae)) (q (w 0x34615d8303062a 0x68a074c5870465 0x35c06787cf0ab2 0xb7401b40cf805e) (w 0x55a01bc59909ee 0x81a082c5930a9a 0x16fc0f8830113ee 0x872083c5eb0c96))) (q (q (w 0x1b9a05ac1a3016a 0x18c417e81b1058a 0x3ac0e186810c96 0xbb405a410f81a2) (w 0xb7455d41278036 0x13d427b8089032a 0x8e42cd85850b0e 0xa4c39281f701ee)) (q (w 0x2263b6801b0516 0xfdc1fc83890155 0xb1403b862f0cfe 0x1a1437982fd07fe) (w 0x201422f814d0c86 0x6c2df81f10fca 0x1d0c04480d101d6 0x117c3e085bf03e2)))))) (q (q (q (q (q (w 0x13fc29240898036 0x19f41e084df0d8e 0x70c07b84530b36 0xa2c149872503ee) (w 0x16fc0f887e5100a 0x10ac217842d021e 0x1d0c0f885bf0112 0x49c40287e51012)) (q (w 0xbc067845f0036 0x2d43c94089803e 0xbc00d82ed0112 0x28c12a402f813a) (w 0x148c1c384e88113 0xbc08440a395b6 0x3ac14a81068157 0x109c1fb871d0d02))) (q (q (w 0x1ebc1458049082a 0x6c2df81f10f4e 0x1a040758ae8819f 0x105421383f70e3a) (w 0x191c271861e821f 0x16fc439830301fe 0x11444b981e6824f 0x39c2e781268257)) (q (w 0x284067810f0256 0xbb405a87ad0e72 0x10040f887a70f5e 0x1e2400d85bf0936) (w 0x41c35a8484819f 0x3ac14a849b07fa 0x192087c45b0036 0x43c1818643015a)))) (q (q (q (w 0x2d407587ad0142 0x7c43d387af05da 0x1e2424d801b0b7e 0x1ce40e8871d085a) (w 0x196067842b0802 0x49c073812b0e71 0x1eb42e780490516 0x23d405a809b084e)) (q (w 0x7c43d387af05da 0x1e2424d84010b7e 0x74447a40498036 0x194024842b0e72) (w 0x1eac05584010f7e 0xbe017801f0f66 0x206a024c6310361 0x3a42cd4065825a))) (q (q (w 0x22d204dc2a70b2e 0x7c44a886e7051a 0x1a3431881b10c16 0x1a1443583f90652) (w 0x6c055c33d07fe 0x41205ac8290ffe 0x1e42b683ed09ea 0x38c4d0845300ea)) (q (w 0x1d440e880f705ba 0x10ac0c383450f9e 0x109c04d81bb016a 0x196418878700ca) (w 0x4f42f1889b02c9 0x144075894d0166 0x1cc405ac29303e2 0x20c441487ff00ca))))) (q (q (q (q (w 0x1d2a032c09d0036 0x33e3bd81331582 0x3a63ae84d70e69 0x2b0439f87470155) (w 0x6c07481330376 0xde400a81328157 0x232c5448a5103ae 0x160c06780ab0856)) (q (w 0x5cc0a240158aae 0x3a411484cc8157 0x2ae2ab80ab0b06 0x2ac0c6822910a5) (w 0x22d2055c01b05da 0x8d411b828d0232 0x122c2a084d30632 0x18c445c81b11302))) (q (q (w 0xcf41fb86810cee 0x2b1414082bc819f 0x33a074c58310a6 0x13f41ba80e9082a) (w 0x10ac4658a8914a2 0x5438684b10156 0x155c2c1801b05da 0x1e8200ac065013a)) (q (w 0x205200ac0150be6 0x28a032c90d037a 0x19f431886c70362 0xfda051c1f10d02) (w 0x178c43588b103a6 0x1cac02880eb0166 0x70a055c81d0fe6 0x33e217842d0146)))) (q (q (q (w 0x205427f85bf00ca 0x6c48688110fd2 0x10b40d6406580f6 0xfdc03b841b0c4e) (w 0x17240aa86690d26 0x247c19283290b9e 0x128419e80510376 0x1dec40e87f30136)) (q (w 0x19606180650036 0x6f4217842d05a1 0xbf2074c33d00ef 0x1a04051864b0b46) (w 0x82a051c5bf03e2 0x41626884d3068e 0x6c2df84b10379 0xc5c18a891e8233))) (q (q (w 0x464217842d038a 0x7c42df810500a2 0x109c03284b10036 0xcf402882ae80cb) (w 0x4140de842f085a 0x2ac25881f10b7e 0x27400a80650036 0xcf424c807680cb)) (q (w 0x1e6c2df878f0f2e 0x27400d801500ca 0x13a407f82c6802b 0x12436540658c4a) (w 0x1260f8852700ca 0xf0c07985030d81 0x1de0f2866880cb 0x7c01780150211))))))) (q (q (q (q (q (q (w 0xf1c07f81b68157 0x45c2e783fd0ba2 0x144050876f11f6 0xc9c25885bf03e2) (w 0x26e213809a81e7 0x12c43d387af05a1 0x4261a287a90f66 0x114c1e0818f15b5)) (q (w 0x1c0447a80f9084e 0x10b439c88dd0212 0x1efc3d481bd0856 0x7c405585bf00ca) (w 0x543d987890962 0x7c00d802f068a 0xbe034839e802b 0x13d4199842907be))) (q (q (w 0x42626b87ca8157 0x46641a81178e9a 0x216c11d412b802a 0x173c334823a825b) (w 0x4f42df81250c4e 0xcbc0f884ff0032 0x46c24d845b114e 0x3ac1618aea8267)) (q (w 0xec55c82cf0526 0x9c4099842f085a 0x20843fb87cb05da 0x13842718019027a) (w 0x13fc2df811b006a 0x126c3da801b03e2 0x7c00a882d0f3a 0x16fc067403b8256)))) (q (q (q (w 0x11458d40cf8036 0x4943018677042e 0x9c402387cb019e 0x7c43fb882105da) (w 0x126c3da801b0b7e 0x5441684ff0f3a 0xee01d812b003e 0x27e417184df0111)) (q (w 0x15342a88459006e 0xea022c4270a8e 0xee00a87b5013a 0x205c21380fd0e99) (w 0x2d4396404780f6 0x1fdc4108835008e 0x1ed43ce801f105a 0x11e00a803b0036))) (q (q (w 0x197419283c706a5 0x70c282867d1572 0x16fc032842d019e 0x1ec14682910526) (w 0x6f400d81f10962 0x12c43da87f71042 0x11c2df879d0076 0x6c00f8015105a)) (q (w 0x191c274861e8113 0x7c409682fd022a 0x45402e81b0816b 0x1241a580b501fe) (w 0x28c1fc83250c4a 0x22427f81bd085a 0x1ec02385bf00ca 0x7c43da87f71042))))) (q (q (q (q (w 0x1e7401d84b10036 0x7e00f8015105a 0xee00a87b5013a 0x23a019c033072d) (w 0x4440304047896a 0x17618a864e8093 0x8ba030c5fd06b5 0x96401f406585da)) (q (w 0x1ee18b80c4807f 0xed2044c4b31099 0x125400c408f8bfa 0x28e24c81bc8033) (w 0xd205ac3c30441 0xc5c0db4035891e 0x33e2498992818b 0x31207ec32702c1))) (q (q (w 0xa9c01b40c59422 0x4c416e824e806f 0x89c2ac825b1206 0x156412d8170822b) (w 0xeec17082de824b 0x96c12782db08da 0x2a12095c2270ab2 0x2a3c48f8677029e)) (q (w 0xd1440d87d312c6 0x452096c4a1067a 0x1e1c0e78751073a 0x494096855904b6) (w 0x49600a812b0f42 0x22653f85470111 0x12c0ec8a870e05 0x10ec06c80b315ee)))) (q (q (q (w 0xfdc340873b0bd6 0x15fc21d873a81b3 0x295c25f80d9082a 0x5fc0ac81a301d6) (w 0x1e2c2ab801b0f82 0x36600a81250f9e 0x13343e1841501f9 0x10ec560896902a6)) (q (w 0x1d742c185570e76 0x35606a896281fb 0x3643c580fd0f9d 0x24c206cc015024a) (w 0x70207ec2b9084e 0x29040548187001e 0x156412d891d0486 0x3f4147800f844e))) (q (q (w 0x96c2ac8b010eda 0x4561478114824b 0x4944d8876d0e86 0x49600a855904b6) (w 0x30406d83910175 0x4b615c842701ee 0xcac420821b0cb5 0x9dc19c8677065e)) (q (w 0x105426f8ad307ee 0x4ce22d85970b2a 0x4f606d816f0899 0x10742c881990175) (w 0x16ac099839d027a 0x12fc1f2856f0a8a 0x1cec3ae87bd045a 0xa5409341338f86)))))) (q (q (q (q (q (w 0xb0c16285cf0c2a 0x49e2df80eb10e6 0x190432180ad0cb5 0x49c216810f0606) (w 0x7c42df84ff0142 0x116c24a81330f92 0x1f143de822d0f86 0x1cec096871f01d6)) (q (w 0x2b3c4c2410f8036 0x2884381412789d6 0x298c36580f90bd6 0x108c26f80bb0a46) (w 0x2ee2cb8595083a 0x11d432384df0c3d 0x2ec145823d0606 0x126c0f885bf09fe))) (q (q (w 0x15142a381270f92 0x43c25c81a3043a 0x1cec096871f01d6 0x2ee3e081590036) (w 0x2ea087c42d0385 0x2ee00a80d9024a 0x2ec3c98b010f15 0x4341ce40bb802a)) (q (w 0x3f400781cf04a2 0x96c2ac82270112 0x240448f410d868a 0xdf443e4125868a) (w 0x11ec075854d0646 0x236c11e871f08ea 0x22427580390966 0x43419e84a1024a)))) (q (q (q (w 0xe6028801b068a 0x212432e8a1101e5 0x19f418b83fd0c16 0x258c48f86810cee) (w 0x1d2a079c051064e 0x156412d877b022a 0x1984305894e821b 0xa94128834f0276)) (q (w 0x41419e80a3085a 0x4340f885bf016a 0x89c494848d0992 0x1441a2825b0ab2) (w 0x3a205ac0390036 0x1f143e484b10b7e 0x6c01c80b50f7a 0x2d62df80a28073))) (q (q (w 0x4ec15b82dd0499 0x1e5407e80d5001e 0x89c2ac825b0eaa 0x96c2ac8737022a) (w 0x2ec01c87550f16 0x2a007c01501b2 0x34c0074039900a 0x123426280388177)) (q (w 0x74406d816e8073 0xd441b340d3884e 0x1641f380f906ca 0xa4c06881f50e06) (w 0x2e4069871f01d6 0x15142df848f0f86 0x1cec0ac856f0046 0x1e8c3e287c10016))))) (q (q (q (q (w 0x8e00d803904c2 0x15342c380910329 0x24b41554059806e 0x3c01c80230123) (w 0x242011c0bb0036 0x8c133801b0072 0x124c0054023801e 0x32c56b40398036)) (q (w 0x12643e440919456 0x133c26980b68177 0x28a400540b78016 0x3bc02680b28197) (w 0x1c0c1f58134809b 0x8ac27585e3009a 0x1e8c3e180bb068a 0xe400d800b04c2))) (q (q (w 0x126404487c88177 0xe405d892d0f86 0xe61a2801b0016 0xe601c892d0f89) (w 0x22624684bb016d 0x3c011801b0072 0x1a9424980ca8073 0x6c19389630cfa)) (q (w 0xe409489290f86 0x3c01183450112 0x105c021400f8036 0x7e407c870f00fe) (w 0x78c08f83ff067e 0x1f2c00e82ed0fee 0x1cb414980eb1042 0x6c00f874d00da)))) (q (q (q (w 0x392011c00f0f6a 0xef41dc8a3f050a 0x14c431b86e90073 0x13ac123841d0846) (w 0xb740118817037e 0xbb43bf874d00da 0x7424683e50822 0x7c410801b0f96)) (q (w 0x8e0078119001e 0x10e2a2854f04a9 0xa2203fc435034d 0x1fc07180df00f2) (w 0xb8c02189f909ea 0x109c07b80590282 0x1dfc14582930e5a 0x14fc06e82348087))) (q (q (w 0x534379895f0c1a 0x205c24687f70086 0x16fc410801d091e 0x3c00d874d0f96) (w 0x74246804280f3 0x1d343e588171042 0x2021c00f0036 0x1d4081870f011a)) (q (w 0xb8c31880e30476 0x70c02c86810376 0x2084061842701ee 0xfea02cc77f0fee) (w 0x173c20c832d00c6 0x79416180ff1572 0x3ac06882ff03da 0x190c2f180590e5a))))))))) (q (q (q (q (q (q (q (w 0x7424687f7029a 0x16fc40b83451042 0x3c00d874d0f96 0x10c217842d0856) (w 0x123c1a2883500f2 0x20b4410801b003a 0x1ed400f8117001e 0x72011c00f0046)) (q (w 0x3c410801b0926 0x3e4026870e8087 0x1ba434081390bd6 0x107421183f700fe) (w 0x20b403681bf082a 0x1dfc02188170932 0x6c00f801d05da 0x3c011880b1042))) (q (q (w 0x7e00787cb0e9a 0x105419183490b31 0x17ac4fb865a8047 0xf5202cc6810cee) (w 0x1104374808b0a56 0x3e41aa8423083a 0x2962031c04b0e1e 0x210405983ff0082)) (q (w 0x1b634086770bd6 0x36c573803d06b9 0xfdc1fc84150646 0x115201ec3e500da) (w 0x2f2036c97300fe 0x9dc10184df073a 0x3e410783230066 0x12c19c870f0dc6)))) (q (q (q (w 0x210405983ff0082 0xfdc34086770bd6 0x7c0ce83e50efe 0x141c0d04033801e) (w 0x277403d83730d12 0x1641fc832f0ba2 0xcc02cc419082e 0x1fdc410845b092a)) (q (w 0x674396879d045a 0x3c00f88350e9a 0x166c02d8a8a8067 0xac03f84f1073e) (w 0x12c031870f01f2 0x1a042f585f10166 0x1641ac83e507ee 0x2084019848d08b6))) (q (q (w 0x1cb43ce822d0fee 0x7c41a874d033a 0xb2c32d402b801e 0x178c2f0886b015a) (w 0x12c0f780b30142 0x123407c870f08b6 0x1cb4015803d00da 0x1fdc3ce874d033a)) (q (w 0xf9400f822d0036 0x404054402b801e 0x22ac35c87f508c2 0x1dfc15180338302) (w 0x1d3201ec259044e 0x1ac208803d05ba 0x7c3bf802b0986 0xae00783e50f96))))) (q (q (q (q (w 0x3ac3a6819d0e59 0xcac0a78272807b 0x116c24a865b0912 0x17ac45c89f70166) (w 0xfdc1fe86810cee 0x1e7400f822d0fee 0x17c1754059801e 0x17743248083018e)) (q (w 0x7bc05985e70bd2 0x19cc38783cb0096 0x114c310862501f2 0x1fdc41084150832) (w 0xd1428c80590f3a 0x10b4217842b07ca 0xac3a6819d0e5a 0x7c41a801b007a))) (q (q (w 0x1dfc08e402b801e 0x104416e803304b2 0x67401582590986 0x1f2c113877f0e9a) (w 0xae1f2801f001e 0x26140ca854d010d 0x14c40e6839d147e 0x91c27584b50067)) (q (w 0x1dfc1f2802b102e 0x1e72015c01f001e 0xf601e80599436 0x258c34085eb0086) (w 0xac405801f0036 0x6a41a74043801e 0x10b4028833d0942 0x179c420865d1376)))) (q (q (q (w 0x20843ce803d0bc2 0x20d400f801b0fee 0xae007802b1016 0x1abc09f81eb0241) (w 0x205c015877f025e 0x3c3e5801f0086 0x67c27f80348057 0x192c083830309c6)) (q (w 0x26e201ac1f10b7e 0xcac06280ff09fe 0x1b2c37c83f907fe 0x173c01a86810d1a) (w 0x7c405085bf0ba2 0x1fc072403d894e 0x19c03480cd05ba 0x1fe40298071010a))) (q (q (w 0x60c05283e7014e 0x3ac077872d0e1e 0x1fdc410803d01ce 0x1f2c00f82ed0efe) (w 0x1e7422f802b105a 0x3c41a801b0e9a 0xd434083f8807b 0x2842e883730656)) (q (w 0x1ca01ac4a703e2 0xf9c05387f900a6 0x1cb43878183014a 0xd407380eb01de) (w 0xf4215842f085a 0x1fdc410879d0e9a 0x20d400f801b05da 0x117c007802b105a)))))) (q (q (q (q (q (w 0xd4247801c806b 0xac416801b1042 0x3cc3ce4035801e 0xd440584a5004a) (w 0x16fc00f822d1042 0x20d400d802b105a 0x19e410b4025801e 0x41c18189f7034a)) (q (w 0x7c42df864b0bd6 0x23da01ac49b09fe 0xfe410b80270042 0x7c424d80350d02) (w 0xac41687f71042 0xfc3ce88350036 0x7c3e58025068a 0x262c0274027801e))) (q (q (w 0xd6423c403585ba 0xd409884f7010e 0x1dfc27f849b008a 0x2ac03f844f0572) (w 0x1cb4387842707ce 0x16fc07380eb01de 0x1e743a6802703e2 0x7c00d8345007e)) (q (w 0xac41687cb106a 0x9e0078025102e 0xd640580b51069 0x67c56d83c71571) (w 0xc0c16182c50b46 0x23dc36386490602 0x14425885e70bd2 0x20843ce805903e2)))) (q (q (q (w 0x7201ec5bf0fee 0x208401a803d0932 0xac41688350036 0x7600780271016) (w 0x20d401580b51059 0x3c013880b0036 0xdc03a80e08057 0x1ba42c280bf0996)) (q (w 0x10ac22783d907c6 0x1cb438784270056 0x39c07580ef0e9a 0x205c0138403003a) (w 0x7c00d877f004a 0x42200ec00f0f96 0x3c3a6801d001e 0x760198246801f))) (q (q (w 0x64200fc0970e31 0x24c2ac825b000a 0x1600a822d001e 0x28342c381b30011) (w 0x230c15c80c10b36 0x144aa4009884e 0x3c04980150012 0x1b2c27f8522800b)) (q (w 0x7c4258815d0c16 0x1e2c3e480510b7e 0x96c26f87c10f9e 0x90c2cd81130346) (w 0xae450685450a9e 0x9621388c311b6 0x25542ac825b0321 0x6c0498025003e))))) (q (q (q (q (w 0x160028015001e 0x160c00fc8c312a9 0x3c00a80050256 0x3c0498008800b) (w 0x3c00280310076 0xb7403f8aae8013 0x1ba4137874d01ee 0x166c2a784f50486)) (q (w 0xbb415c88950182 0x26c00d87b5030e 0x24c018809d084e 0x24002877f001e) (w 0x12344968652800b 0x3c04e87af0022 0x9240074009800a 0x14004826700aa))) (q (q (w 0x24b42a2801e802b 0x14004800f115a 0xc9c52386ac803f 0x2c2688811019e) (w 0x4a400a801f091a 0x24133801b00aa 0x2743da4009800a 0x1f2a005c009001e)) (q (w 0x2c004800504b2 0x3c04980b0800b 0x3c01880050016 0x12443ca40058012) (w 0x8c1fb4009893e 0x21ac001848d116e 0x2e00285650dae 0x3e24b849f0f35)))) (q (q (q (w 0x2600280090005 0x7200ac49f0f41 0x2427588ed07ca 0x9c4001848d0216) (w 0x142af801b05da 0x7e07d8754803b 0x14001801d001d 0x10cc20e8278803b)) (q (w 0xf4456c40238d7a 0x143424f809e804b 0x2b5c298841d0846 0x1234476801507ca) (w 0x24002800309d6 0x93c070873a802b 0xee416080e7050a 0x1b642a38551032a))) (q (q (w 0x73428b83bd05fa 0x14c40ee80c90356 0x123447683e5048e 0x192c2ce84eb003e) (w 0xa2c2de85650dc2 0xf9456a8246804f 0x58c013839d11da 0x16f42b286d710d6)) (q (w 0x123400484eb002a 0x14001801f0036 0x14001800f003a 0x3e0a180048013) (w 0x3c3e1401583e6 0x25e4215892e803b 0x59c0a680e705e2 0xfdc1c484150102))))))) (q (q (q (q (q (q (w 0x3c24e867b116e 0x2a84004814b0abe 0x1b5c43586e10c62 0x2642b286d51092) (w 0x6c00a85bd0006 0x23d409b400f800a 0x44c341401f8e3a 0xfe414583230476)) (q (w 0x18c427580090016 0x159436b886b0dc2 0x11f41ff400b800a 0xb7401c8516804f) (w 0x104429881fd0c6e 0x135c06b83e5048e 0x1d4428c804909d6 0x1234004800f093a))) (q (q (w 0x892015c0050006 0x3400980170642 0x10742118a2b0226 0x160c56b855b126a) (w 0x3c27580090056 0xc63e7802b813a 0x44c11285470121 0x23d42758583126a)) (q (w 0xac0188ad7084e 0x2a015c00f0012 0x6c01585bd013a 0x7a005c00f000a) (w 0x3b428687b90b7a 0x26c0df871d0422 0x14c410a81fd0e02 0x12743d583e5048e)))) (q (q (q (w 0x117c27580490016 0xbb4001848d001e 0x146400480050036 0x25c248823e8017) (w 0x27340ca400f8126 0x230c014401f873a 0x92c00383eb03aa 0x2cc07380ef0e16)) (q (w 0x7f430481770082 0x964246801f0282 0x12443b840079396 0xfdc20a80068053) (w 0x17ac435800f0052 0xc2b286e10dae 0x16f4004800b04b2 0x74002801b002a))) (q (q (w 0x5c0068320800f 0x15344c281eb0026 0x4fc112841d0846 0x2c003812f0092) (w 0x1592003c0090a32 0x2e43586d70e2e 0x1400184910059 0x125c3d9400d800e)) (q (w 0x24bc217810e801f 0x53441880eb05e2 0x1d2c26b82bf0102 0x2124550800d08be) (w 0x21ac1fb83890daa 0x6c45b85650dae 0x1274003881d000a 0x140018007001e))))) (q (q (q (q (w 0x3e0028003092e 0xc00784970bb5 0xfda007c007000a 0xb9426684150016) (w 0x6c05c802302e6 0x20243bd855b0b06 0xc246800d093a 0x1ecc2ed8007000a)) (q (w 0x6c00788d30b82 0x3d2007c007000a 0x3e002800f000e 0x7c0a081cb0499) (w 0x11ec12281110b22 0x964113812f08ee 0xfe2009c6af056e 0x6c00983230016))) (q (q (w 0x3c0068009091a 0x20e400280070006 0x2e00280070006 0x2c04987631071) (w 0xc004800d001e 0x2002c005000e 0x602b823b0246 0xc02003c89b14bd)) (q (w 0x2607f82ff00ee 0x2005c1ed01fd 0x2c18140018cd2 0x5ec334400b85fe) (w 0x2ca004c0090016 0x46c149809502b6 0x97c2b9400b81d6 0x9c541400d8ab2)))) (q (q (q (w 0x4e19e890a801f 0x2a3200ac33d028d 0x15da00bc11b0956 0x143c1401b84be) (w 0x7e0778a20803b 0x29c2011c0050f6d 0xf9c564402787ba 0x16bc2c586368053)) (q (w 0x10d42dc402b8a72 0x102c0474025804a 0x9a016c2271106 0x140324027896a) (w 0x4e25080128063 0x1ba016c5fd0059 0x16fc004403383de 0xd624e880c8013))) (q (q (w 0x20ba01bc4911031 0xe60018005092e 0x1e7a012c025089d 0x143e6403b893e) (w 0x2a54104803a807b 0x16cc00e82df09de 0x762ad85890866 0x1428c80310fc1)) (q (w 0xe24010805c8063 0x3ac1fb83f90166 0x13bc1434021812e 0x37c17182dd0a2e) (w 0x8439780f7017e 0x1b5c21a85eb10d6 0x1f9c2b2874f0dc2 0x1e0c24f879f0062)))))) (q (q (q (q (q (w 0xd14001848d000a 0xde422f803907ca 0x1401e801d007a 0x7601c8003091a) (w 0xccc30082df1381 0x1e0c015850d0b72 0xb7c37d402b8ab6 0x180431b816b02be)) (q (w 0x16e41998047004e 0xf942ad802b086e 0x10b400740278f06 0x24c3b185d2801f) (w 0x70c217807c8057 0x2124010800f0056 0x1b542f5886b1082 0x1f9c2b286e10dae))) (q (q (w 0x123401388370062 0x7422f8039068a 0x127c3cf87fb104a 0x143e680050006) (w 0x1401b8002801f 0xc0028035001e 0x3e04e8a8e8007 0x763cf892d0f99)) (q (w 0x64c09186ad0029 0x4422d87fb001e 0x2064406879f104a 0x7424684c50976) (w 0x1504451400f8f3e 0xe4c5274011802e 0x27fc016401586ba 0x156404980970486)))) (q (q (q (w 0x5e011822704b6 0x258c33e865d0025 0x203440c85b7002e 0x26d200bc7cd001e) (w 0x52403082dd120e 0x94c0e782510e9e 0x96c00b82270f06 0x1f342ac814b0046)) (q (w 0xe941524017801e 0xfe44dd8a19153a 0x179c43588410cba 0xcf425085e30bc2) (w 0x4e4918012803b 0x101c010c42f0549 0x21ac42083f71376 0x20ba013c6590cae))) (q (q (w 0xb2c078402b94fe 0x28c34285bf10d6 0xf24152842d07fe 0x9c50c802b0786) (w 0x1f342ac829d106e 0x2cc3a7833d0942 0x17d40288825003a 0x3c00983290b92)) (q (w 0x13fc1e7402b8ff6 0xfdc07f81ff12a6 0x21ac35886f70362 0x1a14344868b0c62) (w 0xcf425083ff0d1a 0xb42168020805b 0xcf425080271432 0x8604e8013064a))))) (q (q (q (q (w 0x20dc58e854f0ad5 0x134075872f0042 0x1a64015825f0fc2 0xca42e885cf0cea) (w 0x1d3c00e80b30026 0x1f340a587fb104a 0x203404e800f00a2 0x46c0084013802e)) (q (w 0x27400988190b6e 0x46406800f002e 0x1f82009c9370045 0x23041fb400d801a) (w 0x178c397886b01ee 0x3c025801f0016 0x1edc00d87e107ca 0x68c40c89370ba6))) (q (q (w 0x15644178401097e 0x215a005c0110f9a 0x5421583f70672 0x3e40c58185082a) (w 0x174c1f2800b0e22 0x20bc25f81a3126e 0x4420087cd0ab2 0x624451400b8e9e)) (q (w 0x10540178024802b 0x21ac00383f709be 0x46c00a83230802 0xf9c007800b094e) (w 0x2bc0ae40078022 0x1cbc3a780070c0a 0x1c440f880e701d6 0x2c08d84a70066)))) (q (q (q (w 0xa43a74007801e 0x20943218009106e 0x2600580110802 0x449c85010031) (w 0x173c004889b00ae 0x1c4400a832f104a 0x7c400387fb0066 0x3c08d800b094e)) (q (w 0x248444d80088003 0x1c4400380010b9e 0x5419787fb0066 0x3c00584a70236) (w 0x4420087cd001a 0x40d188188003 0x4c00887cd0ab2 0x174c00884010f9a))) (w 0x1f340088401126e 0x400188328003 0xa 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h12 h28 h42 h43 h44 h51 h58 h59 h62 h76 h112 h122 h128
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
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
  have u9 := (R u43 (R u12 (R u11 Z516 11) 12) 43)
  have u15 := (R u43 (R u12 (R u11 Z519 11) 12) 43)
  have u3 := (R u43 (R u12 (R u11 Z521 11) 12) 43)
  have u27 := (R u43 (R u12 (R u11 Z522 11) 12) 43)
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
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4102,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1217,(R u112 Z2266 112),Z3506⟩,⟨Z375,(R u85 Z1475 85),(R u51 Z2607 51),Z3715⟩,⟨Z830,(R Z1631 u28 28),(R u51 Z2813 51),Z3901⟩,⟨(R u21 Z1053 21),Z1905,(R Z3129 u62 62),(R Z4013 u62 62)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4156,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1235,Z2365,Z3557⟩,⟨(R u42 Z478 42),Z1530,(R u51 Z2657 51),Z3775⟩,⟨Z901,(R u101 (R u65 Z1704 65) 101),Z2880,Z3946⟩,⟨(R u21 Z1082 21),Z1958,Z3226,Z4033⟩⟩,⟨⟨Z141,(R Z1336 u122 122),(R u112 Z2462 112),Z3614⟩,⟨(R Z670 u69 69),Z1553,Z2691,Z3826⟩,⟨Z967,(R (R Z1815 u107 107) u115 115),(R u57 Z2927 57),(R Z3968 u15 15)⟩,⟨(R u21 Z1133 21),Z2011,Z3282,(R Z4053 u27 27)⟩⟩,⟨⟨Z262,Z1429,Z2547,Z3660⟩,⟨Z774,Z1595,Z2765,Z3864⟩,⟨Z1020,Z1867,(R (R (R Z3073 u44 44) u58 58) u59 59),Z3988⟩,⟨Z1189,(R u112 Z2051 112),Z3432,(R Z4077 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4110,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1221,(R u37 Z2284 37),Z3514⟩,⟨Z403,Z1496,(R (R u51 Z2618 51) u59 59),Z3721⟩,⟨(R u21 (R u1 Z849 1) 21),Z1653,(R u51 Z2824 51),Z3906⟩,⟨(R u85 Z1062 85),(R u37 Z1910 37),(R u121 Z3143 121),Z4017⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4160,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u121 Z1268 121),Z2375,Z3564⟩,⟨(R (R Z507 u76 76) u106 106),Z1537,Z2662,Z3783⟩,⟨Z920,(R u42 Z1727 42),Z2885,Z3956⟩,⟨(R u85 Z1103 85),(R u37 Z1970 37),(R Z3234 u59 59),Z4037⟩⟩,⟨⟨Z157,(R Z1340 u122 122),(R u112 Z2474 112),Z3618⟩,⟨Z694,(R (R Z1579 u15 15) u27 27),(R Z2696 u115 115),Z3830⟩,⟨(R Z985 u115 115),Z1822,(R u121 Z2937 121),(R Z3976 u15 15)⟩,⟨(R u85 Z1156 85),Z2030,Z3321,(R Z4061 u27 27)⟩⟩,⟨⟨Z288,Z1438,(R Z2563 u58 58),Z3666⟩,⟨(R u12 Z788 12),Z1599,(R Z2778 u62 62),Z3870⟩,⟨Z1024,(R u37 Z1873 37),(R (R (R Z3077 u28 28) u44 44) u59 59),Z3992⟩,⟨Z1195,Z2056,Z3437,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4142,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1225,(R u101 Z2304 101),Z3521⟩,⟨(R u65 Z441 65),Z1511,(R u51 Z2649 51),Z3742⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1657 u128 128),Z2842,(R Z3916 u62 62)⟩,⟨(R u85 Z1069 85),(R u101 Z1934 101),Z3204,Z4021⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4164,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1296,(R (R Z2406 u15 15) u48 48),Z3570⟩,⟨(R u12 Z576 12),Z1541,Z2666,Z3789⟩,⟨Z927,Z1735,(R Z2906 u128 128),Z3960⟩,⟨(R u85 Z1108 85),(R u101 Z1986 101),(R Z3259 u128 128),Z4045⟩⟩,⟨⟨(R u12 Z161 12),(R Z1391 u75 75),(R (R u112 Z2484 112) u128 128),Z3635⟩,⟨Z718,Z1584,(R u37 (R u21 Z2716 21) 37),Z3837⟩,⟨Z995,(R Z1843 u44 44),(R u121 Z2943 121),(R Z3980 u15 15)⟩,⟨(R u85 Z1167 85),(R u112 Z2042 112),Z3327,Z4065⟩⟩,⟨⟨Z331,(R Z1446 u76 76),Z2586,Z3689⟩,⟨(R (R Z801 u15 15) u48 48),Z1609,Z2793,Z3881⟩,⟨Z1032,(R u37 Z1885 37),(R (R Z3100 u122 122) u128 128),Z4002⟩,⟨Z1200,(R u42 Z2135 42),Z3458,Z4094⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4146 u62 62),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1229,(R u42 Z2347 42),Z3534⟩,⟨(R u12 Z473 12),(R Z1524 u62 62),(R u51 Z2653 51),Z3749⟩,⟨Z897,(R u37 (R u1 Z1678 1) 37),Z2859,Z3942⟩,⟨(R u21 Z1077 21),(R u101 Z1939 101),(R Z3209 u122 122),Z4029⟩⟩,⟨⟨(R u65 Z71 65),(R Z1313 u58 58),(R u112 Z2417 112),Z3608⟩,⟨(R (R (R Z644 u5 5) u9 9) u15 15),Z1545,Z2687,Z3816⟩,⟨Z934,Z1765,(R Z2910 u128 128),(R Z3964 u15 15)⟩,⟨Z1128,(R u101 Z1998 101),Z3263,Z4049⟩⟩,⟨⟨Z186,Z1422,Z2488,Z3653⟩,⟨Z753,Z1588,(R u101 (R u85 Z2742 85) 101),Z3860⟩,⟨(R Z1013 u28 28),Z1858,(R u121 Z3029 121),Z3984⟩,⟨(R u85 Z1171 85),(R u112 Z2046 112),Z3341,Z4073⟩⟩,⟨⟨Z346,(R u21 Z1456 21),(R Z2592 u122 122),Z3708⟩,⟨(R u112 Z812 112),Z1626,Z2802,Z3886⟩,⟨Z1041,(R u101 Z1895 101),Z3105,Z4009⟩,⟨Z1213,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3500,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4106,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1218,(R (R (R Z2273 u76 76) u106 106) u107 107),Z3508⟩,⟨Z379,(R u85 Z1478 85),(R u51 Z2613 51),Z3716⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1632 u28 28),Z2814,(R Z3902 u27 27)⟩,⟨(R u21 Z1057 21),(R u37 Z1906 37),(R u121 Z3132 121),(R Z4014 u62 62)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4157,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u57 Z1242 57),(R u112 Z2369 112),Z3559⟩,⟨(R u42 Z479 42),Z1532,Z2658,Z3776⟩,⟨Z903,Z1712,Z2881,Z3947⟩,⟨(R u21 Z1083 21),(R u37 Z1959 37),Z3231,(R Z4034 u27 27)⟩⟩,⟨⟨(R u12 Z152 12),(R Z1337 u122 122),(R u112 Z2466 112),Z3615⟩,⟨Z671,Z1557,Z2692,Z3827⟩,⟨Z970,(R (R Z1817 u107 107) u115 115),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),(R Z3969 u15 15)⟩,⟨(R u21 Z1140 21),Z2017,Z3317,(R Z4057 u27 27)⟩⟩,⟨⟨Z265,Z1431,Z2551,Z3661⟩,⟨(R Z775 u75 75),Z1596,Z2766,Z3866⟩,⟨Z1021,Z1868,(R (R (R Z3074 u28 28) u58 58) u59 59),Z3989⟩,⟨Z1190,(R u112 Z2052 112),Z3433,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4111,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1222,(R u37 Z2290 37),Z3515⟩,⟨Z404,Z1500,(R (R u51 Z2619 51) u59 59),Z3722⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1654 u128 128),Z2830,Z3910⟩,⟨(R u85 Z1064 85),(R u37 Z1911 37),(R u121 Z3144 121),(R Z4018 u27 27)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4161,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u121 Z1274 121),Z2382,Z3566⟩,⟨(R u12 (R u11 Z566 11) 12),Z1538,Z2663,Z3784⟩,⟨Z922,(R u42 Z1729 42),Z2892,Z3957⟩,⟨(R u85 Z1104 85),(R u37 Z1971 37),(R Z3236 u59 59),Z4038⟩⟩,⟨⟨(R u12 Z158 12),(R Z1388 u75 75),(R u112 Z2476 112),Z3619⟩,⟨Z697,Z1580,(R Z2698 u115 115),Z3832⟩,⟨Z989,Z1831,(R u121 Z2938 121),(R Z3977 u15 15)⟩,⟨(R u85 Z1157 85),(R Z2032 u48 48),Z3322,(R Z4062 u27 27)⟩⟩,⟨⟨(R Z296 u69 69),(R Z1441 u76 76),(R Z2565 u58 58),Z3668⟩,⟨(R u12 Z789 12),Z1603,Z2790,Z3872⟩,⟨Z1026,(R u37 Z1875 37),Z3086,Z3993⟩,⟨Z1196,(R u112 Z2057 112),Z3439,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4143,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1226,Z2325,Z3522⟩,⟨Z459,Z1512,(R u51 Z2650 51),Z3745⟩,⟨Z883,(R Z1658 u128 128),Z2852,Z3917⟩,⟨(R u85 Z1073 85),(R u101 Z1936 101),(R (R Z3205 u122 122) u128 128),Z4022⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4165 u62 62),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1310 u28 28) u58 58),(R u112 Z2411 112),Z3598⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),Z1542,Z2684,Z3791⟩,⟨Z929,Z1750,(R Z2907 u128 128),(R Z3961 u15 15)⟩,⟨(R u85 Z1109 85),(R u101 Z1988 101),(R Z3260 u128 128),Z4046⟩⟩,⟨⟨Z174,(R Z1392 u75 75),(R (R u112 Z2485 112) u128 128),Z3637⟩,⟨Z720,Z1585,(R u37 (R u21 Z2719 21) 37),Z3854⟩,⟨Z1001,(R Z1844 u44 44),(R u121 Z2944 121),Z3981⟩,⟨(R u85 Z1168 85),Z2043,Z3328,Z4066⟩⟩,⟨⟨Z332,Z1447,(R Z2588 u122 122),Z3690⟩,⟨Z805,Z1614,Z2794,Z3882⟩,⟨Z1033,(R u37 (R Z1888 u5 5) 37),(R (R Z3101 u122 122) u128 128),Z4006⟩,⟨Z1201,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3470,Z4095⟩⟩⟩,⟨⟨⟨⟨Z35,Z4147,Z35,Z35⟩,Z1230,(R (R Z2353 u48 48) u62 62),Z3546⟩,⟨(R u42 (R u12 Z474 12) 42),(R Z1525 u62 62),(R u51 Z2654 51),Z3752⟩,⟨Z898,(R u101 (R u65 Z1692 65) 101),Z2861,Z3943⟩,⟨(R u21 Z1078 21),(R u101 Z1940 101),(R (R Z3210 u122 122) u128 128),Z4030⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1314 u28 28) u58 58),(R u112 Z2418 112),Z3611⟩,⟨Z645,Z1546,Z2688,Z3817⟩,⟨Z936,(R u43 Z1770 43),(R Z2911 u128 128),(R (R Z3965 u15 15) u27 27)⟩,⟨Z1129,(R u101 Z1999 101),Z3269,(R Z4050 u27 27)⟩⟩,⟨⟨Z247,Z1424,(R u57 (R u51 Z2490 51) 57),Z3654⟩,⟨(R Z771 u75 75),Z1589,(R u101 (R u85 Z2745 85) 101),Z3861⟩,⟨(R Z1014 u28 28),Z1861,(R u121 Z3038 121),(R Z3985 u27 27)⟩,⟨Z1180,(R u112 Z2048 112),Z3384,Z4074⟩⟩,⟨⟨(R Z349 u69 69),(R u21 Z1458 21),(R Z2593 u122 122),Z3710⟩,⟨(R u112 Z813 112),(R Z1627 u28 28),Z2803,Z3898⟩,⟨(R u21 Z1044 21),(R u101 Z1896 101),(R u57 Z3117 57),Z4010⟩,⟨Z1214,(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3501,(R Z4099 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z4108,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,Z1219,Z2276,Z3509⟩,⟨Z401,(R u85 Z1481 85),(R (R u51 Z2615 51) u59 59),Z3718⟩,⟨(R u21 (R u1 Z842 1) 21),Z1634,Z2815,Z3903⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1907 37),(R u121 Z3137 121),Z4015⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4158 u62 62),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1256 u9 9) u27 27),(R u112 Z2370 112),Z3560⟩,⟨Z491,Z1533,Z2659,Z3780⟩,⟨Z906,(R u42 Z1723 42),Z2883,Z3949⟩,⟨(R u21 Z1085 21),(R u37 Z1960 37),(R Z3232 u59 59),Z4035⟩⟩,⟨⟨(R u12 Z155 12),(R Z1338 u122 122),(R u112 Z2468 112),Z3616⟩,⟨Z687,Z1562,Z2693,Z3828⟩,⟨Z979,Z1818,(R u121 Z2935 121),(R Z3973 u15 15)⟩,⟨(R u21 Z1142 21),Z2021,Z3318,(R Z4059 u27 27)⟩⟩,⟨⟨Z284,Z1433,Z2557,Z3663⟩,⟨(R Z776 u75 75),Z1597,(R Z2774 u62 62),Z3868⟩,⟨Z1022,Z1869,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59),Z3990⟩,⟨Z1191,(R u112 Z2054 112),Z3434,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4112 u62 62),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1223,(R u37 Z2291 37),Z3517⟩,⟨Z405,Z1501,Z2647,Z3724⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1655 u128 128),Z2840,Z3913⟩,⟨(R u85 Z1066 85),(R u37 Z1912 37),(R u121 Z3150 121),Z4019⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4162,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1288,(R u43 Z2394 43),Z3568⟩,⟨(R u12 (R u11 Z567 11) 12),Z1539,Z2664,Z3786⟩,⟨Z923,(R u42 Z1730 42),Z2898,Z3958⟩,⟨(R u85 Z1106 85),(R u37 Z1972 37),(R Z3237 u59 59),Z4042⟩⟩,⟨⟨(R u12 Z159 12),Z1389,(R (R u112 Z2482 112) u128 128),Z3620⟩,⟨Z702,Z1582,Z2700,Z3833⟩,⟨Z990,(R Z1839 u44 44),(R u121 Z2939 121),(R Z3978 u15 15)⟩,⟨(R u85 Z1159 85),(R Z2033 u48 48),Z3323,(R (R Z4063 u27 27) u62 62)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1444 u76 76),(R Z2567 u58 58),Z3670⟩,⟨Z791,Z1606,Z2791,Z3875⟩,⟨Z1028,(R u37 Z1879 37),Z3098,Z3994⟩,⟨Z1197,Z2060,Z3445,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4144,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1227,Z2329,Z3524⟩,⟨(R u12 Z471 12),Z1514,(R u51 Z2651 51),Z3746⟩,⟨Z894,(R u37 (R u1 Z1666 1) 37),(R Z2855 u115 115),(R Z3940 u15 15)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1937 101),(R (R Z3206 u122 122) u128 128),Z4026⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4166,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1311 u28 28) u58 58),(R u112 Z2412 112),Z3602⟩,⟨Z618,Z1543,Z2685,Z3792⟩,⟨Z930,(R Z1760 u106 106),Z2908,(R Z3962 u15 15)⟩,⟨(R u85 Z1111 85),(R u101 Z1995 101),(R Z3261 u128 128),Z4047⟩⟩,⟨⟨Z177,(R Z1393 u75 75),(R (R u112 Z2486 112) u128 128),Z3641⟩,⟨Z722,Z1586,(R u37 (R u21 Z2720 21) 37),Z3858⟩,⟨(R Z1011 u28 28),Z1852,(R (R u121 Z2945 121) u122 122),Z3982⟩,⟨(R u85 Z1169 85),Z2044,Z3331,Z4067⟩⟩,⟨⟨Z334,(R u21 Z1449 21),(R Z2589 u122 122),Z3696⟩,⟨Z806,Z1620,Z2796,Z3883⟩,⟨Z1037,(R u101 Z1889 101),(R Z3102 u122 122),Z4007⟩,⟨Z1202,(R (R u42 (R Z2139 u41 41) 42) u44 44),Z3471,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4154,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1231,(R u112 Z2358 112),Z3553⟩,⟨(R u42 (R u12 Z475 12) 42),Z1527,(R u51 Z2655 51),Z3756⟩,⟨Z899,(R u101 (R u65 Z1698 65) 101),Z2862,Z3944⟩,⟨(R u21 Z1080 21),(R u101 Z1941 101),Z3211,Z4031⟩⟩,⟨⟨(R u65 Z118 65),Z1325,Z2424,Z3612⟩,⟨Z647,Z1547,Z2689,Z3823⟩,⟨(R u51 Z943 51),(R u51 (R u43 Z1773 43) 51),(R u57 Z2923 57),(R Z3966 u15 15)⟩,⟨(R u21 Z1130 21),(R u101 Z2000 101),Z3271,(R Z4051 u27 27)⟩⟩,⟨⟨Z258,Z1425,(R Z2537 u115 115),Z3656⟩,⟨(R Z772 u75 75),Z1591,(R u101 (R u85 Z2746 85) 101),Z3862⟩,⟨(R Z1015 u28 28),Z1865,(R (R Z3050 u107 107) u115 115),(R Z3986 u27 27)⟩,⟨Z1182,Z2049,Z3395,Z4075⟩⟩,⟨⟨Z353,(R u21 Z1462 21),(R u51 Z2600 51),Z3712⟩,⟨(R u112 Z819 112),(R Z1628 u28 28),Z2806,Z3899⟩,⟨(R u21 Z1046 21),(R u101 Z1901 101),(R u57 Z3118 57),Z4011⟩,⟨Z1215,(R u43 (R u11 Z2188 11) 43),Z3503,(R Z4100 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4109,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1220,(R u37 Z2278 37),Z3512⟩,⟨Z402,(R u85 Z1488 85),(R (R u51 Z2616 51) u59 59),Z3719⟩,⟨(R u21 (R u1 Z847 1) 21),Z1643,(R u51 Z2823 51),Z3905⟩,⟨(R u85 Z1060 85),(R u37 Z1908 37),(R u121 Z3138 121),Z4016⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4159 u62 62),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u121 Z1265 121),(R u112 Z2371 112),Z3563⟩,⟨Z502,Z1536,Z2660,Z3782⟩,⟨Z908,(R u42 Z1726 42),Z2884,Z3953⟩,⟨Z1102,(R u37 Z1969 37),(R Z3233 u59 59),Z4036⟩⟩,⟨⟨(R u12 Z156 12),(R Z1339 u122 122),(R u112 Z2472 112),Z3617⟩,⟨Z691,(R (R Z1574 u15 15) u27 27),(R Z2695 u115 115),Z3829⟩,⟨(R Z984 u115 115),Z1819,(R u121 Z2936 121),(R Z3975 u15 15)⟩,⟨(R u21 Z1144 21),Z2023,Z3319,(R Z4060 u27 27)⟩⟩,⟨⟨Z287,Z1435,(R Z2562 u58 58),Z3665⟩,⟨Z777,Z1598,(R Z2777 u62 62),Z3869⟩,⟨Z1023,Z1870,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z3991⟩,⟨Z1193,(R u112 Z2055 112),Z3436,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4113,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1224,(R Z2299 u41 41),Z3519⟩,⟨(R u65 Z437 65),Z1503,(R u51 Z2648 51),Z3733⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1656 u128 128),Z2841,Z3915⟩,⟨(R u85 Z1068 85),(R u37 Z1913 37),Z3194,Z4020⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4163 u62 62),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1293,(R u43 Z2399 43),Z3569⟩,⟨(R u12 (R u11 Z570 11) 12),Z1540,Z2665,Z3787⟩,⟨Z924,(R u42 Z1732 42),Z2904,(R Z3959 u62 62)⟩,⟨(R u85 Z1107 85),Z1983,(R Z3258 u128 128),Z4044⟩⟩,⟨⟨Z160,(R Z1390 u75 75),(R u112 Z2483 112),Z3632⟩,⟨Z710,Z1583,(R u37 (R u21 Z2710 21) 37),Z3835⟩,⟨Z992,(R Z1842 u44 44),(R u121 Z2941 121),(R (R Z3979 u15 15) u62 62)⟩,⟨(R u85 Z1166 85),(R Z2035 u48 48),Z3325,(R Z4064 u27 27)⟩⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u15 15),(R Z1445 u76 76),Z2580,Z3680⟩,⟨(R u12 Z794 12),Z1608,Z2792,Z3880⟩,⟨Z1029,(R u37 Z1880 37),(R (R Z3099 u122 122) u128 128),Z4001⟩,⟨Z1199,(R (R Z2112 u106 106) u107 107),Z3454,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4145,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1228,(R u42 Z2336 42),Z3525⟩,⟨(R u42 (R u12 Z472 12) 42),Z1517,(R u51 Z2652 51),Z3747⟩,⟨Z896,(R u37 (R u1 Z1672 1) 37),(R Z2858 u115 115),Z3941⟩,⟨Z1076,(R u101 Z1938 101),(R (R Z3207 u122 122) u128 128),Z4028⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4167 u62 62),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1312 u28 28) u58 58),(R u112 Z2416 112),Z3603⟩,⟨(R (R (R Z639 u5 5) u9 9) u15 15),Z1544,Z2686,Z3810⟩,⟨Z932,(R Z1763 u106 106),(R Z2909 u128 128),(R Z3963 u15 15)⟩,⟨(R u85 Z1112 85),(R u101 Z1996 101),(R Z3262 u128 128),(R Z4048 u62 62)⟩⟩,⟨⟨Z180,Z1421,(R (R u112 Z2487 112) u128 128),Z3652⟩,⟨Z723,Z1587,(R u101 (R u85 Z2736 85) 101),Z3859⟩,⟨Z1012,Z1855,(R u121 Z3026 121),Z3983⟩,⟨(R u85 Z1170 85),(R u112 Z2045 112),Z3339,Z4071⟩⟩,⟨⟨Z335,(R u21 Z1452 21),(R Z2591 u122 122),Z3707⟩,⟨(R u112 Z807 112),Z1622,Z2797,Z3885⟩,⟨Z1040,(R u101 Z1892 101),(R (R Z3104 u122 122) u128 128),Z4008⟩,⟨Z1206,(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3495,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4155,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1232,(R u112 Z2359 112),Z3555⟩,⟨(R u42 Z477 42),Z1529,(R u51 Z2656 51),Z3763⟩,⟨Z900,(R u101 (R u65 Z1703 65) 101),Z2863,(R Z3945 u27 27)⟩,⟨(R u21 Z1081 21),Z1957,Z3225,(R Z4032 u62 62)⟩⟩,⟨⟨(R u65 Z126 65),Z1331,Z2428,Z3613⟩,⟨Z648,Z1550,Z2690,Z3825⟩,⟨(R (R Z957 u3 3) u27 27),(R u51 (R u43 Z1782 43) 51),(R u57 Z2925 57),(R Z3967 u15 15)⟩,⟨(R u21 Z1131 21),Z2009,Z3273,(R Z4052 u27 27)⟩⟩,⟨⟨Z261,Z1427,Z2541,Z3658⟩,⟨(R Z773 u75 75),Z1592,Z2753,Z3863⟩,⟨Z1016,Z1866,Z3052,Z3987⟩,⟨Z1187,Z2050,Z3399,Z4076⟩⟩,⟨⟨Z365,(R u21 Z1464 21),(R u51 Z2606 51),Z3713⟩,⟨(R u112 Z823 112),(R Z1629 u28 28),(R u51 Z2811 51),Z3900⟩,⟨(R u21 Z1050 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z3124 57),Z4012⟩,⟨Z1216,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3505,Z4101⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
