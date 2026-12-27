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
private def s1652298 : Store4 := (node (node (node (node (node (lf 57349) (lf 1387141674136125476) (lf 8121098345) (lf 3342685)) (node (lf 10403094675) (lf 35738356146207) (lf 70926084202605) (lf 13422362640)) (node (lf 99517413531813) (lf 876621) (lf 14093889002893577404478) (lf 17046986878)) (node (lf 7315234853) (lf 16711885001) (lf 3227955) (lf 16913072200))) (node (node (lf 1409359877) (lf 855785096552530086) (lf 132506789388489) (lf 3539303)) (node (lf 450591) (lf 11806492703664705601584) (lf 1085497268139327664) (lf 15301640220)) (node (lf 96218610196615) (lf 7315529805) (lf 3162371) (lf 12080144436)) (node (lf 4228243471) (lf 16980353229) (lf 3244349) (lf 136355548954736))) (node (node (lf 11208302727) (lf 4228358203) (lf 1941739) (lf 3391859)) (node (lf 51131384569883) (lf 4899512325) (lf 2039929) (lf 15301640222)) (node (lf 97318121824393) (lf 7449731143) (lf 3178765) (lf 15772074038)) (node (lf 35737416622097) (lf 122060556402896) (lf 3375433) (lf 35737416622097))) (node (node (lf 42333143965709) (lf 35738221977629) (lf 8855504637150434525356) (lf 3416479)) (node (lf 417827) (lf 113263053914246) (lf 17114833147) (lf 1335363)) (node (lf 10994736881380318609442) (lf 12396576851988690042896) (lf 3522847) (lf 15301640259)) (node (lf 1466419) (lf 1044961022799544484) (lf 3424597) (lf 1466419)))) (node (node (node (lf 155655) (lf 1387141674136010772) (lf 8121032745) (lf 3342687)) (node (lf 1946329107) (lf 69823216705567) (lf 70926084186161) (lf 16643981328)) (node (lf 125906229502117) (lf 745539) (lf 140203773386943) (lf 11274838056)) (node (lf 11879686309) (lf 6376104027) (lf 3391797) (lf 131956697071716))) (node (node (lf 2483200005) (lf 1107989974287311014) (lf 128108474212521) (lf 3342701)) (node (lf 1777813) (lf 1441222253865304112) (lf 203417839222834) (lf 16643981340)) (node (lf 1384489) (lf 7315628109) (lf 3252619) (lf 12080472116)) (node (lf 12819243183) (lf 8523604047) (lf 3350935) (lf 139654620758136))) (node (node (lf 40134925950983) (lf 4228341787) (lf 1941613) (lf 3375481)) (node (lf 10478164998020038606868) (lf 125907840344261) (lf 25233924200) (lf 16643981342)) (node (lf 6789194545579406164104) (lf 14966989007) (lf 3326223) (lf 139650191573046)) (node (lf 62125695672361) (lf 1876069) (lf 3490121) (lf 62125695672361))) (node (node (lf 9961593105863934074886) (lf 11658617006051033448476) (lf 69826572574799) (lf 3441023)) (node (lf 1466531) (lf 44535120437257) (lf 17114816699) (lf 15301640227)) (node (lf 1433763) (lf 132505178579145) (lf 3227943) (lf 16107724912)) (node (lf 3959873587) (lf 7449894951) (lf 3359063) (lf 3959873587)))) (node (node (node (lf 1106053) (lf 846777897163571348) (lf 62129454227497) (lf 3457381)) (node (lf 3556941829) (lf 96114251527134608856825886) (lf 111225898279995991730552880) (lf 286748)) (node (lf 1368103) (lf 1794253) (lf 1148555359906676926) (lf 11275165736)) (node (lf 15906349229) (lf 12765696389844770185242) (lf 3522869) (lf 16107044971))) (node (node (lf 13221568645) (lf 136901614297269) (lf 136904835670185) (lf 3342703)) (node (lf 50029859676187) (lf 811075) (lf 2023603) (lf 1335326)) (node (lf 26940786647049) (lf 15906513101) (lf 3326211) (lf 16912908340)) (node (lf 16040452263) (lf 17114587355) (lf 3473729) (lf 16040452263))) (node (node (lf 9740061023700435124228) (lf 12819341499) (lf 13429720636300764741676) (lf 3473785)) (node (lf 4228112411) (lf 1026932878448541828) (lf 136905708208312) (lf 11275624488)) (node (lf 8560118009301034123400) (lf 16040845519) (lf 3227927) (lf 15301640256)) (node (lf 62125695639569) (lf 59930162274341) (lf 3244363) (lf 62125695639569))) (node (node (lf 44533509398537) (lf 138551150198956) (lf 110621361578709332567638062) (lf 3342721)) (node (lf 55528357437477) (lf 114912455598217) (lf 139105000063164) (lf 1925283)) (node (lf 1925307) (lf 6241689621) (lf 3424553) (lf 2064579)) (node (lf 12148170899) (lf 1612349146718289958) (lf 3490135) (lf 12148170899)))) (node (node (node (lf 1597575) (lf 4228309043) (lf 66528037642313) (lf 3408231)) (node (lf 98966046916740) (lf 139650796044462) (lf 1085498367919587504) (lf 12214255644)) (node (lf 2751782919) (lf 1053962173398220994) (lf 70927023808577) (lf 16912810024)) (node (lf 7449485359) (lf 6241869853) (lf 3473719) (lf 2064491))) (node (node (lf 1105927) (lf 12416622761) (lf 893035) (lf 3457393)) (node (lf 14631256219) (lf 1859779) (lf 1126035161941164210) (lf 524318)) (node (lf 10920940892388331913224) (lf 1695823) (lf 3383707) (lf 13087719478)) (node (lf 1450033) (lf 1827037) (lf 3227973) (lf 1450033))) (node (node (lf 13490004103) (lf 35738222026805) (lf 139104396091597) (lf 3219847)) (node (lf 10551960982613777399822) (lf 4899528711) (lf 8523833435) (lf 12215148598)) (node (lf 876589) (lf 62127843418185) (lf 3277083) (lf 16643981376)) (node (lf 132503030833321) (lf 13134568226422339960868) (lf 3359055) (lf 132503030833321))) (node (node (lf 172051) (lf 69823350956091) (lf 140203773255855) (lf 11274616848)) (node (lf 55528894341157) (lf 8560262142083443769480) (lf 2089087) (lf 16644333688)) (node (lf 4094042157) (lf 22817570836) (lf 3244331) (lf 13422649416)) (node (lf 33538661834789) (lf 7584161893) (lf 3178845) (lf 33538661834789))))) (node (node (node (node (lf 155653) (lf 1387141674136125460) (lf 7584161865) (lf 3211615)) (node (lf 12013707411) (lf 69823350956079) (lf 62129856946257) (lf 15301640208)) (node (lf 125905692598437) (lf 647235) (lf 14093889002893577273406) (lf 98967321215016)) (node (lf 4094009357) (lf 1777865) (lf 3277107) (lf 139651399532616))) (node (node (lf 2483101701) (lf 9076653869361651925158) (lf 132506789388457) (lf 3178861)) (node (lf 450567) (lf 1441222253865320508) (lf 1007715) (lf 876572)) (node (lf 100616656707719) (lf 6241755205) (lf 3187075) (lf 13087703092)) (node (lf 7449600047) (lf 1826911) (lf 3309885) (lf 16913399920))) (node (node (lf 13356032135) (lf 4094124083) (lf 1958123) (lf 3424627)) (node (lf 51129237020685) (lf 6778626117) (lf 206716776947816) (lf 876574)) (node (lf 128104984289447) (lf 5302181903) (lf 3244301) (lf 131953610063926)) (node (lf 62126769446959) (lf 1859683) (lf 3408201) (lf 62126769446959))) (node (node (lf 9887797121270329483268) (lf 35738221912093) (lf 1957999) (lf 3359103)) (node (lf 811043) (lf 1646665) (lf 16980599003) (lf 1597603)) (node (lf 1433773) (lf 14027448521) (lf 3178789) (lf 15302418532)) (node (lf 3691421747) (lf 1062975421309026468) (lf 3473749) (lf 3691421747)))) (node (node (node (lf 548871) (lf 103916265447589) (lf 7047028777) (lf 3514795)) (node (lf 3556941843) (lf 69823216672815) (lf 111225898279995991999184976) (lf 2064400)) (node (lf 125906229436549) (lf 876635) (lf 1148555360443678942) (lf 13087604776)) (node (lf 12685025453) (lf 8255152219) (lf 3424565) (lf 136354743648356))) (node (node (lf 4630683653) (lf 1107989974220161190) (lf 136905372803273) (lf 3211631)) (node (lf 1515657) (lf 1597507) (lf 2056439) (lf 2064412)) (node (lf 26940786663461) (lf 6241755149) (lf 3260675) (lf 15772057652)) (node (lf 11879702671) (lf 6375989279) (lf 3375425) (lf 17047715966))) (node (node (lf 40133315338245) (lf 8254906427) (lf 62129722662989) (lf 3408249)) (node (lf 10478164998020038606860) (lf 125907571875973) (lf 206716776947816) (lf 2064414)) (node (lf 8560118009301034123428) (lf 16040730831) (lf 3522833) (lf 548928)) (node (lf 35737416605713) (lf 59930162520133) (lf 3539273) (lf 35737416605713))) (node (node (lf 9961593105864873598982) (lf 139100906021045) (lf 69826572574767) (lf 3473791)) (node (lf 1859747) (lf 12101532530700077023300) (lf 139105067049149) (lf 15302156388)) (node (lf 1532079) (lf 16174948557) (lf 3309863) (lf 16643981379)) (node (lf 92484965266054652776169490) (lf 6644359207) (lf 3408215) (lf 92484965266054652776169490)))) (node (node (node (lf 1597573) (lf 828761849185206420) (lf 66527500738633) (lf 3506533)) (node (lf 10182836931262867980292) (lf 140200551866551) (lf 111225898279994892218925104) (lf 1335324)) (node (lf 30239724216359) (lf 1925325) (lf 1148553160883421374) (lf 15771959336)) (node (lf 1433647) (lf 14832853203) (lf 3359031) (lf 16108052592))) (node (node (lf 11074183301) (lf 12416639145) (lf 1080992018976014504) (lf 3375473)) (node (lf 10404369013426501148690) (lf 1614019) (lf 2056419) (lf 11274616862)) (node (lf 10920940892388331929636) (lf 14832738501) (lf 3350935) (lf 139650057355316)) (node (lf 12819226767) (lf 17114587343) (lf 3522881) (lf 12819226767))) (node (node (lf 9740205138888510980100) (lf 12819325083) (lf 139104396091621) (lf 3506553)) (node (lf 6375596059) (lf 1630279) (lf 1121531562716496056) (lf 12080021539)) (node (lf 8560118009301034107016) (lf 16040714383) (lf 3277079) (lf 876608)) (node (lf 62126769446929) (lf 13134568226422340206660) (lf 3260747) (lf 62126769446929))) (node (node (lf 10035389073414974177288) (lf 1564735) (lf 140203907735759) (lf 229392)) (node (lf 29139809902597) (lf 8560262142083443769540) (lf 139104999932092) (lf 16107044899)) (node (lf 1053944579064430754) (lf 22817767492) (lf 3457321) (lf 17046683715)) (node (lf 12550856883) (lf 1612345847780524070) (lf 3539287) (lf 12550856883)))) (node (node (node (lf 1597587) (lf 3691405351) (lf 62129453998121) (lf 3424615)) (node (lf 253971) (lf 35738356260913) (lf 8892402629997261095088) (lf 524316)) (node (lf 3691372583) (lf 1679437) (lf 70927023743041) (lf 139649252048936)) (node (lf 4228243495) (lf 6241755165) (lf 3522871) (lf 2064619))) (node (node (lf 73735) (lf 136901614280873) (lf 909419) (lf 3482023)) (node (lf 15944730714125) (lf 1613893) (lf 17114800375) (lf 548894)) (node (lf 97318121824421) (lf 5436465223) (lf 3178761) (lf 109963377180726)) (node (lf 35737416622121) (lf 1827025) (lf 3260741) (lf 35737416622121))) (node (node (lf 11342520453) (lf 35738222026781) (lf 139104396091565) (lf 3277179)) (node (lf 1335331) (lf 647239) (lf 8523833403) (lf 524323)) (node (lf 483375) (lf 44535388905489) (lf 3375389) (lf 2064448)) (node (lf 97318457409704) (lf 130307766132901) (lf 3342673) (lf 97318457409704))) (node (node (lf 3422724115) (lf 35738356211759) (lf 1080995317913600174) (lf 12080021520)) (node (lf 55528894275589) (lf 8560262142083443753096) (lf 70927023824959) (lf 2064419)) (node (lf 7315267629) (lf 186923151294484) (lf 3309867) (lf 15772221512)) (node (lf 33538661834773) (lf 8121032805) (lf 3244381) (lf 33538661834773))))) (node (node (node (node (lf 286725) (lf 1387137825643986964) (lf 7584161833) (lf 3244383)) (node (lf 945853788618653843) (lf 69823350956063) (lf 62129856946225) (lf 1925136)) (node (lf 99517145063557) (lf 745551) (lf 14093889002892771967038) (lf 100066832859176)) (node (lf 7315365933) (lf 2040025) (lf 3309875) (lf 15301697636))) (node (node (lf 4630585349) (lf 1107989974287311026) (lf 136904835899593) (lf 3244397)) (node (lf 1252030385236361222) (lf 11806492703664705601584) (lf 1007667) (lf 1925148)) (node (lf 100617059360903) (lf 7315497029) (lf 3195139) (lf 109963242962996)) (node (lf 7449468943) (lf 8523604059) (lf 3277119) (lf 139654083887216))) (node (node (lf 891803995215036551) (lf 8254890043) (lf 1925347) (lf 3539315)) (node (lf 51131384569877) (lf 6778560517) (lf 206716776947816) (lf 1925150)) (node (lf 101716705222821) (lf 7449862223) (lf 3244303) (lf 136351656640566)) (node (lf 35737416605737) (lf 827491) (lf 3424585) (lf 35737416605737))) (node (node (lf 9887797121271134789636) (lf 33538661785629) (lf 8523751535) (lf 3383707)) (node (lf 1351843) (lf 44535120453701) (lf 16980598971) (lf 13422362659)) (node (lf 1532077) (lf 16174948559) (lf 3309861) (lf 1925187)) (node (lf 3959857203) (lf 1062977070777794724) (lf 3490133) (lf 3959857203)))) (node (node (node (lf 548883) (lf 103915996881045) (lf 66528037642341) (lf 3375461)) (node (lf 1946329093) (lf 69823216607263) (lf 111225898279995991999184944) (lf 17046683664)) (node (lf 6641602578041397330052) (lf 12175328519692063703106) (lf 1148555360443678910) (lf 109962437656616)) (node (lf 12684992677) (lf 6241869851) (lf 3473717) (lf 16913301604))) (node (node (lf 4630814725) (lf 101717107974313) (lf 136905372803241) (lf 3285391)) (node (lf 118759605043336) (lf 565315) (lf 2023651) (lf 17046683676)) (node (lf 22542605918217) (lf 14027432133) (lf 3293443) (lf 131953475846196)) (node (lf 16040468655) (lf 8523603999) (lf 3408193) (lf 16040468655))) (node (node (lf 40134925950981) (lf 3959840795) (lf 62129722662957) (lf 3424633)) (node (lf 10478164998020038557708) (lf 918844288368394372) (lf 136905708339416) (lf 17046683678)) (node (lf 8560081976655523119240) (lf 14966972615) (lf 3178773) (lf 1597504)) (node (lf 35737416572945) (lf 59930162520101) (lf 3162443) (lf 35737416572945))) (node (node (lf 13825851535) (lf 139100905971885) (lf 8523735119) (lf 3506559)) (node (lf 1351717) (lf 12101532526851584983048) (lf 139104127525053) (lf 1925155)) (node (lf 1925295) (lf 16174948553) (lf 3375401) (lf 16644595832)) (node (lf 12282405043) (lf 7449665575) (lf 3424599) (lf 12282405043)))) (node (node (node (lf 1204359) (lf 846777897163456660) (lf 66527500738601) (lf 3539301)) (node (lf 12147925139) (lf 140200551833775) (lf 132507192107241) (lf 11274616860)) (node (lf 3154452519) (lf 1794255) (lf 9408965512754617893054) (lf 131952670539816)) (node (lf 3288719399) (lf 9224371956933029675162) (lf 3408183) (lf 16643981419))) (node (node (lf 13221666949) (lf 136901614297257) (lf 1117024664621220008) (lf 3408241)) (node (lf 12483518610) (lf 1630403) (lf 2056371) (lf 12080021534)) (node (lf 10920940888539839889416) (lf 15906480325) (lf 3416479) (lf 12214337590)) (node (lf 16040583343) (lf 139652943790286) (lf 3547567) (lf 16040583343))) (node (node (lf 9740205152082650513412) (lf 9224227824150620029082) (lf 132507057823949) (lf 3539321)) (node (lf 4228112399) (lf 5302198343) (lf 136904768684216) (lf 12080930868)) (node (lf 385069) (lf 1712209) (lf 3293463) (lf 1925184)) (node (lf 91882494649641645491191824) (lf 13134568226422340206628) (lf 3293515) (lf 91882494649641645491191824))) (node (node (lf 10035389090457605750796) (lf 35738356244535) (lf 140203907735727) (lf 245776)) (node (lf 55528894308389) (lf 7969930299079227113608) (lf 1139548160517701820) (lf 16107462768)) (node (lf 1417261) (lf 186923151294484) (lf 3522857) (lf 17047249022)) (node (lf 12282388627) (lf 1612349146718060582) (lf 3359067) (lf 12282388627)))) (node (node (node (lf 873787397950718084) (lf 4228309031) (lf 66527500509225) (lf 3457383)) (node (lf 450579) (lf 70922862567473) (lf 1085498367919390896) (lf 548892)) (node (lf 88858040197222780681601030) (lf 5436448837) (lf 70926621089857) (lf 100067638165556)) (node (lf 3154436111) (lf 1567303803656044572) (lf 3359035) (lf 17046683755))) (node (node (lf 319495) (lf 16711622837) (lf 876643) (lf 3539313)) (node (lf 33537051025429) (lf 5167980613) (lf 16712130743) (lf 1597470)) (node (lf 128104447402149) (lf 6376005711) (lf 3211529) (lf 125356540198966)) (node (lf 26941189333009) (lf 1810649) (lf 3293509) (lf 26941189333009))) (node (node (lf 13490266249) (lf 33539064504349) (lf 139104127590605) (lf 3309947)) (node (lf 303139) (lf 581639) (lf 8255135803) (lf 1335360)) (node (lf 483363) (lf 62127843385361) (lf 3440925) (lf 17046683712)) (node (lf 1080961229026328744) (lf 1062977070778040516) (lf 3375445) (lf 1080961229026328744))) (node (node (lf 221203) (lf 35738356211743) (lf 1144045712696787118) (lf 12214255632)) (node (lf 88255274378863047984037892) (lf 647245) (lf 69826438225983) (lf 2064547)) (node (lf 4094009381) (lf 778311) (lf 3391789) (lf 131954818023496)) (node (lf 29140480991253) (lf 7047258185) (lf 3277149) (lf 29140480991253))))) (node (node (node (node (lf 548869) (lf 11363464594523139899412) (lf 8121032777) (lf 3318163)) (node (lf 1220629) (lf 69823216705591) (lf 70926084202545) (lf 16107044880)) (node (lf 125906229469349) (lf 876623) (lf 14093884496544365527102) (lf 11274813480)) (node (lf 90673421238059478307602444) (lf 16711885001) (lf 3375413) (lf 15772450916))) (node (node (lf 4630618117) (lf 1107986675685277862) (lf 136904835899561) (lf 3309933)) (node (lf 1220745) (lf 1441222253865320496) (lf 811059) (lf 16107044892)) (node (lf 783718705347707014) (lf 5167947789) (lf 3227907) (lf 125356405981236)) (node (lf 11879702695) (lf 6376087583) (lf 3309887) (lf 16913465464))) (node (node (lf 1122313) (lf 4228341811) (lf 2056427) (lf 3252619)) (node (lf 10478020865789331144716) (lf 97926681079912863791333380) (lf 25233981561) (lf 16107044894)) (node (lf 128104447385737) (lf 100949364644900102929432590) (lf 3293455) (lf 16912924726)) (node (lf 26941055115281) (lf 1053967672365564066) (lf 3457353) (lf 26941055115281))) (node (node (lf 25840603766799) (lf 11658630518499585654812) (lf 7584210991) (lf 3408255)) (node (lf 1368227) (lf 40136939708425) (lf 17114816731) (lf 13423108168)) (node (lf 1925293) (lf 14027432137) (lf 3326245) (lf 16107044931)) (node (lf 3557187603) (lf 7449894983) (lf 3539285) (lf 3557187603)))) (node (node (node (lf 9518817198302440767492) (lf 846777897163571364) (lf 62129454227529) (lf 3391845)) (node (lf 3557007381) (lf 96111964126363120197550110) (lf 111225344864161882050265136) (lf 245788)) (node (lf 8412490009117514285188) (lf 1695949) (lf 1148555360443547838) (lf 125355600674856)) (node (lf 15906218149) (lf 8255168603) (lf 3506485) (lf 139653278580836))) (node (node (lf 11074084997) (lf 12416639157) (lf 132506789159081) (lf 3309935)) (node (lf 32437673631771) (lf 581699) (lf 2023635) (lf 286750)) (node (lf 26940786663433) (lf 14832771277) (lf 3318163) (lf 136351522422836)) (node (lf 12819226791) (lf 12913288357382577569822) (lf 3440961) (lf 12819226791))) (node (node (lf 40134926016521) (lf 94905178124558541550665754) (lf 13429734148749316948012) (lf 3449251)) (node (lf 2080595983) (lf 1026930679425286276) (lf 136905708339384) (lf 11274616867)) (node (lf 8560118005452542083208) (lf 16040714439) (lf 3211543) (lf 13422362688)) (node (lf 62126769446953) (lf 55531981545509) (lf 3195211) (lf 62126769446953))) (node (node (lf 26939175854089) (lf 103916332548268) (lf 8523735087) (lf 3539327)) (node (lf 29140078370853) (lf 12101532530700077023240) (lf 139105000063196) (lf 1335403)) (node (lf 1532067) (lf 119860928987282) (lf 3408169) (lf 2064451)) (node (lf 12550840499) (lf 1612349146718289990) (lf 3473751) (lf 12550840499)))) (node (node (node (lf 1335431) (lf 1499191) (lf 57731139051561) (lf 3359079)) (node (lf 12147925125) (lf 105015844192430) (lf 1085498367919587536) (lf 12080021532)) (node (lf 3691323431) (lf 1925327) (lf 70927023808625) (lf 136350717116456)) (node (lf 4228259887) (lf 1810525) (lf 3424567) (lf 16644923512))) (node (node (lf 13221798021) (lf 16711622839) (lf 1925227) (lf 3441009)) (node (lf 14631002258) (lf 1728707) (lf 1859763) (lf 12214255646)) (node (lf 10920940892388331929608) (lf 15906611405) (lf 3547567) (lf 12214362166)) (node (lf 16040452239) (lf 14967087321) (lf 3178821) (lf 16040452239))) (node (node (lf 11342520455) (lf 1548349) (lf 132507057823917) (lf 3187075)) (node (lf 6375858207) (lf 598087) (lf 2056315) (lf 12214255651)) (node (lf 483373) (lf 62127843434569) (lf 3244315) (lf 16107044928)) (node (lf 132503030849705) (lf 13134550210374361710628) (lf 3342667) (lf 132503030849705))) (node (node (lf 10035389090457605750792) (lf 35738356244511) (lf 132507191861423) (lf 286736)) (node (lf 55528088969221) (lf 8560262138234951729288) (lf 139104060407996) (lf 16643981347)) (node (lf 3288703013) (lf 22817767444) (lf 3162411) (lf 125357748158536)) (node (lf 1482805) (lf 1908841) (lf 3391835) (lf 1482805)))) (node (node (node (lf 1089541) (lf 1396149973036711974) (lf 136905372803301) (lf 3506535)) (node (lf 253959) (lf 1441187619047702576) (lf 1085498367650955440) (lf 13422362652)) (node (lf 100617059377319) (lf 6241787981) (lf 1729453183866896448) (lf 12080119860)) (node (lf 7449468967) (lf 16980353243) (lf 3178813) (lf 17047576702))) (node (node (lf 581639) (lf 16711622825) (lf 1007723) (lf 3359091)) (node (lf 51129237069845) (lf 6778593349) (lf 17114783927) (lf 13422362654)) (node (lf 101716705222823) (lf 6375989319) (lf 3293449) (lf 12214689846)) (node (lf 62125695688745) (lf 1810641) (lf 3342661) (lf 62125695688745))) (node (node (lf 24740957921293) (lf 35738221977645) (lf 139104127590573) (lf 3342715)) (node (lf 319523) (lf 113812943986823) (lf 13946306040904549089338) (lf 1597475)) (node (lf 876603) (lf 12396716465226540220488) (lf 3522845) (lf 13422362691)) (node (lf 131953275027628) (lf 1062977070778040484) (lf 3391829) (lf 131953275027628))) (node (node (lf 417811) (lf 69823350956087) (lf 1974385) (lf 548880)) (node (lf 88255274414894044026257412) (lf 745549) (lf 14093889002893577404510) (lf 17046683683)) (node (lf 3020201997) (lf 22952001606) (lf 3244337) (lf 136352864600136)) (node (lf 33538661720085) (lf 7047258153) (lf 3293533) (lf 33538661720085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa8a26fc43f09bd 0x10043a147ad84fa 0x88425882288f5f 0x8a60f682248443) (w 0x18d4307c6610c1d 0x1ece33285e88f63 0x19942c947b58b82 0xa2c089821e8f6f)) (q (w 0x158c2bc80fd02c2 0x148429385230a52 0x119428047b9801e 0x12fc14b47bb8a36) (w 0x2d23dec50b0a22 0x199433140818102 0x1cc42298726816b 0x12ac27747bf8e5a))) (q (q (w 0x1f0e11c87068f83 0x1dfa3e2c3c507dd 0x13ca3e3c3850706 0x10c426a47c989c2) (w 0x17a433285dc8f97 0x1f3e1bf83750f9b 0xf023e8c6610b59 0x1f341bc47d386da)) (q (w 0x18fc25447cd86fe 0x8f438b463f8a72 0x146428147d58472 0x138413684f28faf) (w 0x162e327858a8fb3 0x1f6e30e863b0bdd 0x177a3eec7b70b0d 0x10a43a847df8cc2)))) (q (q (q (w 0x1cd23f0c7070e9e 0x16223f1c7070466 0x193c2f047d18fa2 0x3341bd855d8aba) (w 0xdee1c1874e819b 0x1afa2f0c3830f05 0x8fc39747e58706 0x13c23f3c7d50e06)) (q (w 0x9fc28147e989c2 0x1fb633285aa8fd7 0x8223f7c54f0149 0x162e14f85af0b16) (w 0x87a3f8c42b09a9 0x87a3f9c1a1033a 0xe0c34f45938b26 0x1fde0f182048feb))) (q (q (w 0x185c3fcc6650c65 0x1ff625e84d28ff7 0x15523ffc45309ed 0x1f0c38f452f8a5e) (w 0x15ec30385d48aab 0x5ca3e1c161061a 0x12f4268480188ea 0x20161a1837e9007)) (q (w 0x192a403c25709e5 0x1fdc26385890cc2 0x202e25f82249013 0x112406c1230441) (w 0x129c1eb480f8246 0x204e05086b29023 0x1c7240ac6470aa1 0x1c1240bc7030466))))) (q (q (q (q (w 0x205e40b8239045e 0x206634a82330d31 0x15462a886470c09 0x1622302c18902e5) (w 0x1db400e481b8cc2 0x8cc39f476d8df2 0x8fc3a2481d8e22 0x182c2c7481f8466)) (q (w 0x208e10288218bca 0x178a412c1e306f2 0xde4413c6110c76 0x47c110482987ae) (w 0xa4e14981729057 0x17923f6c7ed0cc5 0x8ec26745e58c16 0x394073814e905b))) (q (q (w 0x20c622484f6905f 0x19362d7864f0c99 0x20d61538833898a 0xde441bc7df0c95) (w 0x185a41dc4c71073 0x20fe306883d8cca 0x1e82420c4bf044d 0x15ec0b048438a36)) (q (w 0x211625d84d08af7 0x11f2331c7f90cc5 0x764250447d869e 0x1af400e47f988b6) (w 0x8f438e46bd8d62 0x9fc10f4847846e 0x1624330856e9093 0x15c432785ae8b13)))) (q (q (q (w 0x16be07681328ae3 0x19a42f6c64f0bd9 0x1384285484b86fe 0x19a43278596909b) (w 0x15e432385268b2f 0x9b40b9484f801e 0x14e42f4837e90a3 0x2146135885090a7)) (q (w 0x84a42ac6470ba1 0x19842e1485783da 0x11741ef48598bbe 0x21760f1821e90b7) (w 0x14c242fc0f507ad 0x7c404245318a66 0x14d42ef8372810b 0x21860c681728a67))) (q (q (w 0x218e1b982bb07b9 0x4ca2f8c60b0be1 0x219e208886581ea 0x2172434c1f302e5) (w 0xafc3a7486b84fe 0x13a40b9486d8ea2 0x172630585c890df 0x3a305c2bf06e5)) (q (w 0x164a293c5290a4e 0xafc34f45298a72 0xafc39345398d42 0xafc39d45938e4a) (w 0xdc16748718e7a 0x21d60f6820e90e7 0x166a2bac5370ae9 0x14dc2c8459b8a6e)))))) (q (q (q (q (q (w 0x213e42781608b23 0x58243bc23110ad 0x129c10f45798af2 0x17462e8830c90f3) (w 0xbaa31cc63b0c71 0x219a207c2bf081e 0x14dc31e487b839e 0x84229bc5b30926)) (q (w 0x18ec2e3487d831a 0x216642c83788b8f 0xdd629a85df06e9 0x140a29ac45f07bd) (w 0x1484007487f894a 0x18ec2b945218a46 0x15ce223886e8a47 0x15b2437c4e10a19))) (q (q (w 0x21b41b948818cca 0x9c60c682709107 0x1332442c6630919 0x15d409948878702) (w 0x222e332860c9113 0x22361d682850a05 0x223e10284a707a9 0x22461f784a30a0d)) (q (w 0x12c427883db041d 0xf6e26a84d10956 0x1f0a449c46509fd 0x124244ac0af0162) (w 0x193c33446638cc6 0x226615f8378912f 0x83a44dc86d06f1 0x22760b281ef021e)))) (q (q (q (w 0x89a44fc6610c31 0x11bc3e140438086 0x1ed417648a188da 0x18de32786368f6b) (w 0x1232319c6330921 0x128c1f747b18f62 0x229605883909147 0x229e3bd842b0f25)) (q (w 0x156a413c82707a5 0x229406485f50cca 0x225c30d455b8162 0x187631d861c8c37) (w 0xde22efc89f0bbd 0x185a44bc2e30b26 0x18ec30846179102 0x84412882708c23))) (q (q (w 0x18dc2e242718426 0x130c41b83768b8b 0x18ee22984f08c6f 0x17a241bc4f10f35) (w 0x22061eb85e99116 0x83a302c1a90c09 0x12dc109488b896e 0x14c6298800e913f)) (q (w 0x1d0c452c0a10d8d 0xa6612882989153 0x84a149c2950525 0x6c4111410b8216) (w 0x138414a850d1157 0x6bc11348ad897e 0x14120d7c1ed0452 0x119415287ed8fda))))) (q (q (q (q (w 0x6bc0b948af8a36 0x22ce25584e51163 0x119424885c505dd 0xf141f845c586ba) (w 0x8a40d78298916b 0x21f643e82128533 0xbb245bc64b0985 0xa14457485990b2)) (q (w 0x9cc11048b9875a 0x1a1a45dc5050222 0x16ca45ec1cf039a 0x69c11045b38b6a) (w 0x23061498228917f 0xb5c461c3c507e5 0x7b414c8210918b 0x230625f88c08533))) (q (q (w 0x231e0f688ad10a1 0xdfa30dc61b0a09 0x16d42b048c985ae 0x1fc61c087f08ac3) (w 0x232e263864d054d 0x144c28784750ae5 0xc3442a85b8919b 0x14743d24855858e)) (q (w 0x14743d148cf8a32 0x1b2c050874691a3 0x13bc25983e291a7 0x1444255851291ab) (w 0x1e0415f878c8a23 0xad615a82e08a27 0xf1a170c44308f5 0xadc1b743c78572)))) (q (q (q (w 0xb4615982d0856f 0xb3a166c2b30599 0x39c09342cf8566 0xdbe2208460824f) (w 0x432087c0e5021d 0x110c23e410d81ca 0x11ee159887288c3 0x114223ec0e50c09)) (q (w 0x10e422744518872 0x47606f811c889f 0xb1a0f5c0e103d5 0x10ec23842c7855a) (w 0x3f606e80fc88e3 0x231207fc0dd01fd 0x5bc44e460587fa 0x20161d4880482df))) (q (q (w 0x22822adc3a70ab5 0x100c2e248738876 0x1ee606e87b88b8b 0x3a296c52d001d) (w 0x14ac00745258a4a 0x5862bb8160801f 0x7aa0c3c57d030d 0x160c0f5452b8b02)) (q (w 0x7ae2c281ea8aef 0xc32127c59d049d 0x173c186457d8b9a 0x160e2e9830c8b03) (w 0xc322c2c5d50619 0x17641a3430d8bae 0x16762fa8390868f 0x12a21c8c5f70721))))))) (q (q (q (q (q (q (w 0x190c25445cd8c82 0x12a632284a88b9f 0x137a2e9c65b09bd 0x197426f45d58cbe) (w 0x93e332824e89bf 0x16721a3c665068d 0x19840c3459d8cca 0xe463308390830f)) (q (w 0x173a2e6c6610b99 0x16d42af45cf8c9e 0x152e2da854a8abf 0x15f20b0c65702c1) (w 0x1964292457d8cae 0x160632c85808a4b 0x16e22b4c6470ad1 0x191c29545b58c8e))) (q (q (w 0x16e631685ba8a57 0x160a007c62d001d 0x181c29f45838c5a 0x151e30385468a7f) (w 0x17fa2ddc6070b79 0x181c29645bd8c0e 0x161630385848a5b 0x159a2a4c5a90a91)) (q (w 0xacc00e45678b52 0x16a636f801c8567 0x72155c2ab0039 0x1c2c00e42b98572) (w 0x17663b1801c8baf 0x722fac74d0039 0x1dd400e45f78ee2 0x181e3b4801c8bff)))) (q (q (q (w 0x72316c7390039 0x6c18c401d8e46 0x190637183188037 0xc62009c0130631) (w 0x1bc432040198032 0xf1e07583c68633 0xaaa2d4c0db0b51 0x3ac15c42ab8dc2)) (q (w 0x175e36885d68573 0x17d22ecc6eb0bb1 0x1bf42fb45f58dba 0x17fe38085fe8bef) (w 0x18b2303c6f50c0d 0x1b5400e462d8db2 0x190607a888e803b 0xf62321c8330551))) (q (q (w 0x2044100464581ea 0x984355464781ea 0x79c0f2884e8c9f 0x82410180f30caf) (w 0x196e05087348cb3 0xbc087465d897a 0x191a32fc21310fa 0x1db2323c81b0c1e)) (q (w 0x1e5c00980190036 0x13940ec826e8cc3 0x114c27b84ef0942 0xecc00c46658846) (w 0x22ec45a46df8762 0x64427946e388ca 0xa4c40546f186de 0x1c8e32682a28e17))))) (q (q (q (q (w 0x1ce628c8285098e 0x13223a6c2610c85 0x1da604787639072 0xa14391c7230989) (w 0x10bc17c47718a32 0x98439c477586da 0x204616b87248e73 0x213428781b5052d)) (q (w 0xe9c2c2483989c2 0x1194396488f8756 0x1e3c15f8782913b 0x14740e988349143) (w 0x1eb641987ac906b 0x4160f681050425 0x13ba419c5190f55 0x193426346f18de2))) (q (q (w 0x15c62b881328c9b 0x7bc45dc033041d 0x63c1b7416f82de 0x13c4279820f066e) (w 0xde219bc4ab0962 0x46442748c58fbe 0x138428748d7822a 0xcc0c7810e91b3)) (q (w 0x13cc25a820f0422 0x5bc108403389ee 0x45c1f8416f83de 0x22d246dc3c508ca) (w 0x10ec24648dd822e 0x37409948df8872 0x189c22848e181be 0x21c1bc48e38b0a)))) (q (q (q (w 0x20c61cb883091cb 0x4c00c801b0be9 0x4c00c85fe91cf 0x11941f748e98f3e) (w 0xa2428148eb878a 0x38c1ea86e88513 0x119424548ed81ba 0x65c0cc850091df)) (q (w 0x23ce156837291e3 0x23d60cb81990a09 0x15f447bc623089d 0x23ee0bd88f98872) (w 0x113a47ec287043d 0x7a447e48ff82f6 0x240621e83d491fb 0x39c22181b110a1))) (q (q (w 0x240e25383f28363 0x22d2482c03f07e5 0x1942483c199032a 0xf1426483d50c22) (w 0xcfc1a283ee9213 0x241601e89049217 0xf62486c273043d 0x13fa487c3230652)) (q (w 0x1f5a488c43f0876 0xf4a489c27909b6 0x96c06349158652 0x246622484ee922f) (w 0xaca480c4391201 0xf1431f42b3806e 0x43e22d810e9237 0x176248ec0290269)))))) (q (q (q (q (q (w 0x247e009801b0032 0x140a490c5c90ca5 0x394159492384e6 0x249603180ca8567) (w 0xa9a473c75511cd 0x10f41e949278502 0x136c28049298872 0x24b6239884c9257)) (q (w 0x1324497c61d0ca1 0x9b422d87e89263 0x24d60b781729267 0x15ea49bc1110455) (w 0x143a49cc1bb038a 0x24ee27089330526 0xa9a49ac8511269 0x185c09b47ed8fda))) (q (q (w 0x23741a083f2927b 0x24fe08b83c507fe 0x13c24a0c4e509e1 0x250e0b9885108b6) (w 0x15b2159c0190565 0x6c47445298a52 0x183c49448e98f3e 0x45c49e83f2928b)) (q (w 0x181a49ec3ff078a 0x251e3c9801b0032 0x8421e3c445078d 0x6d417048bb9176) (w 0x252e25d84cc9293 0x13c445d810f041d 0x249a087c4ab0962 0x17941b948bb8382)))) (q (q (q (w 0x46c10f49278c26 0x3b4109494d84f6 0xab4175875e929f 0x154c0524951855e) (w 0x12fc4374953801e 0x255e22984ee92ab 0x17124acc3851005 0x115425045c585ae)) (q (w 0x25761c2884492b7 0x1c324afc4650a09 0x43c19b4961880e 0x227e44f83e0821f) (w 0x16de29085b7058d 0x133a299c2bf0a65 0x6d44554963883e 0x138446384f29157))) (q (q (w 0x259e1a882e092cb 0x11a416a8805068d 0x1f6c1f743478f66 0x114c3e08962900b) (w 0x25a625d88d88f83 0x144428788ab0ae5 0xafc41445738526 0x25b61e283fd12d7)) (q (w 0x12ac272818f1161 0x22c643a84f309ee 0xde24b7c36d0941 0x21c43e4971904e) (w 0x25d60e9849092e7 0x25de1e283f907a9 0x1aea4bcc38906ed 0x80a39bc7370142))))) (q (q (q (q (w 0x1924264497b9042 0x25fe20a83d692fb 0x85611c81070429 0x14424c0c92105d9) (w 0x6c12984730766 0x2de1d080b70172 0x94e00d80130555 0xbb24c1c08f0405)) (q (w 0x261615682af083a 0xac415680f512fd 0x261e1c1875e92ff 0x217a4c4c64b0991) (w 0x80a4c5c2b1055a 0xfba4c6c63f0b0e 0xb341f0498f88c6 0xe5c479485b90b6))) (q (q (w 0x264e1d183c09323 0x12ec28589490a1d 0x26562cd88489293 0xfba4cbc0871075) (w 0x78c101492f925e 0x132449089849333 0x13844ab4921883a 0x266e027867e930b)) (q (w 0x94a4cec4150991 0x193415442538032 0x250622989408c9b 0x1d2a129c76504a5) (w 0x2604261499f8a3a 0x26224c0c2ad055e 0x25ec1bc49898fbe 0x268613f82a092f7)))) (q (q (q (w 0xe561d884e70729 0xd261a4834b0a21 0x1242273c5190e95 0x17432f49a3839e) (w 0x269e07683e4934b 0x1041f0802f0555 0x89411084b703ea 0x1da434e402f8e6e)) (q (w 0x10244d5c2ad1353 0x8bc39082330e12 0x1cdc4d6c2370ed6 0x26c61b682fa935f) (w 0x26bc15689970159 0x1dbc4c887c8932f 0xbc13982a304ae 0x1aea017c737097e))) (q (q (w 0x16cc0178773075a 0xdfc32587df0caa 0x26bc15786490f66 0xab4472402f932e) (w 0x131c017874a9323 0x12dc1dc8572805f 0xf941ee84ef031a 0x12fc27084530c76)) (q (w 0x1d2c28c87730ede 0x1d94370899f0ece 0xbe01789af0e6e 0x26bc01787fd0ed5) (w 0x256439b402f8e6e 0x1fb623287ec896f 0x11c3ef88e50159 0xab426189810c96)))))))) (q (q (q (q (q (q (q (w 0x1d2c41a867e8ffb 0xfcc088822104e6 0x267c2618649107a 0xac415784210ece) (w 0x1dac01783f70e6e 0x267c3fe48e5896e 0x1ff63af876b07ee 0x108c384899b1241)) (q (w 0x1d7c01787fd0ece 0x1ff625b876b11ca 0x1c8401783f71355 0x1ff411b876b045e) (w 0xe143b5402f8e6e 0xebc2a880a48ffb 0xc24006800b0606 0x130a006c737042e))) (q (q (w 0xabc28b8465125e 0x1dba181c4070562 0xe5c15082570ffe 0xabc27e837e8613) (w 0x14429f856a8aa3 0x4bc038811d0a7f 0x1cdc10b800b000e 0x1c4184874a80e3)) (q (w 0xfbc4a8819f0aa2 0x20f42e488f307e6 0x194c2d987df0f66 0x260432a864b0c92) (w 0xb8c15882af0986 0x139c1818767080e 0x142c23982528607 0x13bc1db83a1073e)))) (q (q (q (w 0x1d9c3b784e108a6 0x1cdc25f874b0a3a 0x3406b82a684a7 0x1dcc12982af06fe) (w 0x25440cf80710e96 0x20f42e483f307de 0x192432985b30f66 0x94c26189810caa)) (q (w 0xac415783030ee6 0xbc4c3840705c6 0x2462006c02f0ffa 0x2562017c3d3072e) (w 0x94e39b8071846e 0x1c241b6805d05f5 0x104c20a87670ebe 0x1dac0068761081a))) (q (q (w 0x1daa181c3f704a6 0xc2618182531356 0xe0c3af84131355 0x1d84129876b0612) (w 0x2dc12a4309801a 0x250c14987c90762 0x22b449988c71276 0x14643b984bf09c2)) (q (w 0x267c3a5876f0ece 0x94c3b587650dc2 0xc24390822f03da 0x253c1eb40b78e6e) (w 0xab43ef860f1322 0x7b400687610562 0x1cdc1848721045e 0x2dc129876b116e))))) (q (q (q (q (w 0x104c4c38302816f 0x94c3b5800d0ec2 0xd4056400d816e 0xe5c27a40b78062) (w 0x9560e6829e84a7 0x1d2c34e867f018a 0xfcc088822104e6 0x1f7c41e837906e6)) (q (w 0x195432586490b66 0xab415784090992 0x12dc3b587370562 0x41c04a82128607) (w 0x12dc263876a8613 0x15460c58152881b 0x1d9c22b81d912dd 0x101c200870b0ebe))) (q (q (w 0x1d2c39c87690ee6 0xc24390869d0d76 0x1d9437082ab03ea 0x12dc3b58737055a) (w 0xfca155c3030e12 0x53c20381111262 0xc416580370ebe 0x1dac00682b1055e)) (q (w 0xc61818709096e 0x1dcc3a585191195 0x9cc08181b90526 0x15c110814f02a2) (w 0x1c2401882ab0246 0x1cdc3b286e10606 0x14fa018c4b70ed6 0x2544233811d06ba)))) (q (q (q (w 0x20f42e483ef07e6 0x130c4c086490ca6 0x10a43b3875f133e 0x1c15781290846) (w 0x1cdc10b82b10016 0xc41fb84b70ed6 0x1c1818708800f 0x2e4d280ac800f)) (q (w 0xab415789930f99 0xcb4199800b010e 0x1c1c180b705a2 0xc639b81ed001a) (w 0x1c2434e84150ed1 0x1dac15680ad00ba 0xe0c0038761096e 0x202a0a8c0310e42))) (q (q (w 0x125c3b981f50a12 0x1d9c2738099085e 0x1c24206899f0782 0x1f7c308864b12fe) (w 0x54404383790bc6 0xcd419680310e42 0xe0c05b82d10666 0x1dac0068737055a)) (q (w 0xc60038761096e 0xd423d88570e6d 0x340038031059e 0x344d48720801b) (w 0x1dac3af8413055a 0x1c0188761096e 0x361d9892c800f 0x1e39b89ad000d)))))) (q (q (q (q (q (w 0x215a018c22d0421 0x213a0a8c22d020e 0x87c4a6827500f2 0x41c0f7820e83eb) (w 0xac601a82d08557 0x181416b812d05d9 0xca41c4830c8597 0xc0e01b810c859f)) (q (w 0xcb61ef83dd031a 0xfbc1f9819f0239 0x22c0488530881b 0x11ee07a8450882b) (w 0x5ca25bc29312a9 0x13cc277819104a2 0x1e4c009894689cf 0x14fe32b82028a13))) (q (q (w 0x254a32bc09710f9 0x8240f181e7005a 0x14b233fc3710406 0xb8234ec57b0146) (w 0x23820dbc1b706a6 0xb5c0e783f30c2e 0x37c1fb841f0de6 0x161426f435381c6)) (q (w 0x1b3c0a886e88d77 0x140a370c40907f6 0x25622e7c5cf0cd2 0x25cc1bb474b8462) (w 0x37c16b83f28ebf 0x11941f8476f81c6 0x37415f83d68ffb 0xa4c11148b781c6)))) (q (q (q (w 0x36c109887d027a 0x8b425f81ed0dda 0x16a40918226827b 0x12fc09e8095012e) (w 0x24d209ec22d03da 0x231c45689330c76 0x13840f686ed01b6 0x23ce1fb84c491cb)) (q (w 0x15d447081cd0ced 0x146447986778caa 0x1d2c37b88e50dfe 0x4a436d86fb07ee) (w 0x1d2c47986f691cb 0x147447085230ca2 0x1bdc47286f3039e 0x8bc36d83f70e96))) (q (q (w 0x1ba445b86e491cb 0x183c1fb8423085e 0x192447949218c96 0x37c23283f1107a) (w 0x146437983f701c6 0x1b3c09e86ff0db6 0x24b63a586f711ca 0x41611680970209)) (q (w 0x146447989211259 0x1d2c37b813d0dfe 0x4f647286cf0db6 0x13d4307844911d9) (w 0x1bec26183970c96 0x1b6c1fd85190c6e 0x53c10681070dd2 0x25c2d4812300ae))))) (q (q (q (q (w 0x1d2c37b8087012a 0x1bfc255822d027a 0xe0c005413d897e 0x192441e876f0dca) (w 0x544370822d03da 0x23963a586f7027a 0x239426185190db5 0x1d2c37b813d0dc2)) (q (w 0x215a09ec4bf0dfe 0x230414c48e5845a 0x1bb406d88e50202 0x16a2080c22d027a) (w 0x404472c095012e 0x7b409e82270246 0xdb424d4101845a 0x36c42886fa827b))) (q (q (w 0x6a40a5449b8dda 0x19dc265414b8442 0x40436786db0a32 0x1bdc37084bf0dfe) (w 0x11233bc1af0e96 0x4d41f9804705a6 0x19240d98575107a 0x16a426482210caa)) (q (w 0x37406f8095012e 0x1bdc204867701c6 0x16a608086cf0e96 0x19dc2d4812511c9) (w 0x94c1b94125845e 0x1d2c20486f684a7 0x126a080c1010d9e 0x26241bb4125824a)))) (q (q (q (w 0x21c45883970937 0x36c11786fb0422 0x49408081ed0dda 0x1aba06dc74b0dee) (w 0x36c36b81018142 0x4961c284d481b7 0x13422d4c1090a69 0x186c1f84677870a)) (q (w 0x1abe19a82cc8c37 0x1b8607180df0ff9 0x1814376c83f116d 0x10ac20f86e50dd2) (w 0x88a06fc3f701be 0xe0426a41f383e6 0xb1c2dc85d28447 0x114c37984190a2e))) (q (q (w 0x57400286e909de 0x1b6a002c4d70df6 0x16444708201053a 0x102426486550aea) (w 0x36c36980e101ba 0x1066047869082bb 0x19542c885d3840a 0x1b4c06e80e10992)) (q (w 0xe0c4d8469181b6 0x1420986e500ba 0xe5c191838b0576 0x10641fb837706f2) (w 0x1a4436d851d0de6 0x38431f815d0d9e 0x1606d86d301c6 0x1b4c1cb841906ed))))))) (q (q (q (q (q (q (w 0x201c100415d81b6 0x38426386550b22 0x57406d86d301ba 0x38431f84d70df6) (w 0x1637b800501c6 0x38400285870ba5 0x1606d86d301ba 0x1b4c06e80e10ba5)) (q (w 0x142f3859101b6 0x1bfc30c86e0800b 0x38426b84e10b9a 0x1dba071c3f701c6) (w 0x10c437486e50dda 0x8d426783f7084e 0x8dc267415d897a 0x1408086d7097a))) (q (q (w 0x23b41a986e48833 0x13c42688449070e 0x183c1008257046e 0x38c470856f1036) (w 0xfdc06f86f3039e 0x12f40ae86cf0832 0x38436d81010dae 0x1406d86d301ba)) (q (w 0x20841bb40058df6 0x37612b883081b7 0xb3206fc0470269 0xccc1584037806e) (w 0x38e1fd88c281c3 0xb3a080c3fb1169 0x8e4184415d8872 0xb3e20288da8563)))) (q (q (q (w 0x2422184c3f911d5 0x10e4471435387f6 0x174e25f893a8833 0xd1a23dc17d08f5) (w 0x12fc2b943478752 0x7c60f882b08ae7 0xd1a158c3ff11b9 0x3d4404434786ae)) (q (w 0x1b3e1e2885e8d23 0x2582159c01b0565 0x241442746d38812 0x8040cb824100f2) (w 0x164442e8133040a 0x45c0f1859b0aea 0x5e410046d7800a 0x15d42c886d70266))) (q (q (w 0x4ca36bc11703c6 0xffc48381a30a52 0x14b2294c2b1022e 0xf5c015890500f2) (w 0x15bc40d860f040a 0xf1410b873703c6 0x1b6e00283ff01ea 0x164436b80210409)) (q (w 0x1b5e10b873703c6 0xf54192848511fd 0x4cc36b861507ae 0x58431186db026a) (w 0xf1408b83ff0af6 0x10ec07a81e30a52 0x12a2294c0050562 0xc9447c44a989ba))))) (q (q (q (q (w 0x12140bd85290952 0x1b5c30a83d707aa 0x10ec49f82170e6e 0xffc09a81330562) (w 0x812254c3c5022e 0x142db46d781f6 0x12f411a84ce8b6f 0xddc41082088db7)) (q (w 0x13bc278839704ae 0x134432e86b88dc3 0x181232ec385047a 0xb2c1eb46e58bbe) (w 0x178c41e85c70c22 0xb2e1e2860b0bba 0xda19ac33509ed 0x1f041ee83df0666))) (q (q (w 0x10b436d46e988a6 0x904121821e8ddb 0x65c43c83f08de7 0xb5c1f741978332) (w 0x247a37bc3c50333 0x12fc25c46fb8f0e 0x9b427b44b989c2 0xe8437d46ff88b6)) (q (w 0x139c466474b873e 0xec442684750322 0x1f2427784590df6 0x1bac3c3800d0e96) (w 0x48c0a746fb89c2 0xcc41b7474b80ae 0x5400880988edf 0x160430183ae8023)))) (q (q (q (w 0x1f063b9879d002b 0x1ff623285170919 0x14290854d0125 0x15360bb80fe8127) (w 0x24a403c181089d 0x1062404c09d0146 0x20fe245849102f6 0x1412018c1ed0061)) (q (w 0xe9427f46638cc6 0xea43e1484f89b2 0x13ba42fc005074a 0x22c6378887988be) (w 0x21ca44ac0051129 0x1432c4873800a 0x22de00288d68cb3 0x3a290c0050a41))) (q (q (w 0x14292400f800a 0x14c600285308a4b 0x14b2293c0050a4d 0x142bd452d800a) (w 0x15e600285788af7 0x1f0a0b0c00502c1 0x1449c47c3800a 0x7d600281f49187)) (q (w 0x14fa33fc0050cfd 0x1420a453f800a 0x16002869c882b 0x36234ec2330e8d) (w 0x1740a948d780d2 0xf54192844e91b7 0x237607a83c50d9e 0x1394113811f02e5)))))) (q (q (q (q (q (w 0x14ea470c4ab096a 0x14b42b248e38a42 0xe2c35d48e581fa 0x1aee3ef85cd06ee) (w 0xc32475c3c512d5 0x9d446148ed8a62 0x126a479c2a30552 0x114c2504905810e)) (q (w 0xcd619983349213 0x6ba25ac4b509dd 0xa447241af845e 0x1fba48fc2010406) (w 0x5ac13747ef8a4a 0x8b443a416b82c6 0x248603c809290eb 0x884385811f10d1))) (q (q (w 0x25c117810a8e17 0x145614985148217 0x1d6a434c2611305 0xaf4476492d8a3a) (w 0x107620e84c8925f 0x24c62208447106d 0x1104221836d092d 0x110422384f0926b)) (q (w 0xf7401b83de9273 0xc4e22284410626 0x22264ce88890ca9 0x217249dc0a10d89) (w 0x24ec3a04943822e 0x111c28684bf1277 0x109411149478886 0x254e08b813692a3)))) (q (q (q (w 0x80414381850a51 0x1edc40d81e31286 0x183c1ea856d107a 0xffc1e280f50ade) (w 0x10ce1c084328a53 0x4e24aac5290265 0x111c27745898b12 0xc0c1ee49618882)) (q (w 0x95c41b430387be 0x25ae09d83de906f 0xddc1cb84f50f35 0x76a4b9c211010e) (w 0x84a4bfc16d02ce 0x24c24c0c1ed045e 0xcf4476493184ae 0xbac03c831f0712))) (q (q (w 0xafc1bc837306fe 0x17424c1c765086e 0x149c04983990736 0x264628c89a0930f) (w 0x87a4c9c8530c91 0x19242cd80b510fe 0x98435249978caa 0x264c26146a58542)) (q (w 0x111c41b82a09327 0x20de3aa81b90882 0x9cc4cdc2330441 0x268616b8992933f) (w 0x1d540dc827f054d 0x20da4d2c6550b66 0x1d044cf86550b66 0x8e44b94837934a))))) (q (q (q (q (w 0x25ce12b8441088e 0x12fc3a0827d0d89 0x131c41b879f04fb 0x25cc150499f8eaa) (w 0x16cc25881b9133e 0x131c32587df0caa 0x8740fa49738eaa 0x80c07c80fb0146)) (q (w 0x1d9421b82a10402 0x267e3aa81e30372 0xdcc015808b0a4d 0x13d41cb80a30c6e) (w 0x97c12c85790f36 0x111c1fd899f04ae 0x16cc3b28441086e 0x253432587df0b22))) (q (q (w 0x19542cd875503c6 0x95c129879a886f 0xf7407682bb0402 0x78c21b878707be) (w 0x12fc3a089730e56 0x20dc2c887df0f3e 0x111c26386550c96 0x1d02129c4450882)) (q (w 0x9cc3aa827f1336 0x10dc286879e886f 0x1a94221844704e6 0x131c32a85b30372) (w 0x14c221bc2530eaa 0xdf407146a58136 0x20de0f682268ecb 0x1cac129893b045a)))) (q (q (q (w 0x6141ea4253886e 0xc4c3c3443782fa 0x194c2e482eb057e 0x101c16b84c90ef6) (w 0x24d424b877b06aa 0x110c129851d0f26 0x20da129c7550882 0x231430c4313897a)) (q (w 0x94c1c28796906f 0x1f463e882a0926b 0x1e5c49dc23f09a9 0x2552129c93504a6) (w 0x24d61ff811701ea 0x166c08b89031091 0x2556324883d0caa 0x1b3a129c25312fd))) (q (q (w 0x238c02946cf857e 0x59c21181de91c7 0x14324b9c25302da 0x110c223827304fa) (w 0x20f4481821e84fb 0x132432a86490b36 0x1d5413e8741022e 0x1ecc324841c9207)) (q (w 0x12fc28583a306fe 0xb5c22184471206 0x1c4c0ee84210ef6 0xfdc0b6816712e6) (w 0x95c278441d84a6 0x240e22084470542 0x16cc3aa827d0372 0x94c1fb84c90caa))))))))) (q (q (q (q (q (q (q (q (w 0x12c4c1427d8f36 0x181415f803d05da 0x10bc3bd868505ae 0x172413e851d0f26) (w 0x194c3ef87b3107a 0x25fc264864b0c92 0x1e1c12983f70eaa 0x120c37b404b883a)) (q (w 0x103e1e9827d881e 0x17bc30785c70c3a 0xb5c15f837f0bd6 0x1e1c3bd8793078a) (w 0xfdc2138431085a 0xdfc2f486ce883b 0x8dc16b83130e56 0x11fc20f88a70f0e))) (q (q (w 0xa5c20e871303ba 0x12ec286850b0746 0x111c0b3804b0f2e 0xfdc0b8816d0886) (w 0xc4c395404b84a6 0x25841cb860a83bb 0x66430c87df0f36 0xf14218877b07ee)) (q (w 0x1e4c23284270f0e 0x1e7c129897f085a 0x22dc09943138096 0x6e449882a8883b) (w 0xfdc26286550b66 0xc4c3cb851904a6 0x12e025879f0eaa 0x9fc4aa837d132d)))) (q (q (q (w 0xc4e2628253822e 0x1060208141024d 0x1114220814312d5 0x12fc28541278096) (w 0xb4c3ba81da8283 0x104088816701c6 0x1dea020c16d0096 0x120e1c1844585ae)) (q (w 0x59c3c3812703b5 0x1040ef412782da 0x120c222816d02ce 0x1324324883d01c6) (w 0x12c088812707f6 0x10409287968083 0x106025813f0286 0x59c020816d03b5))) (q (q (w 0x219430b88b48083 0x59c11e826e8097 0x49e3cd893902e2 0x3b4104413f824a) (w 0x25241db88448287 0x13bc09f842d062e 0x18620b3c4470882 0x11941cb86f70a66)) (q (w 0x111c27781670f3e 0x109c3c383f70882 0x10b43c984310ef6 0x6620b3c79b027e) (w 0x59c38941df8ff6 0x1b3c08881dc82cf 0x170c2ba860f026e 0x1d0415f82eb0b96))))) (q (q (q (q (w 0x1a1402781cd127a 0x59c3aa83f705ae 0x4fc20f8787114e 0x1e4c221849d06aa) (w 0x1f0a027c0410882 0x224a0eec44d0896 0x95c15043179096 0x18843cd83370b66)) (q (w 0x9fc49a82cf0e56 0x73c23f84bd0e82 0x1e7c0b38755009e 0xe14268878712ba) (w 0x111616b8316876f 0x18843cd85b31205 0x9fc08b82d707ea 0x119433b84bd0e82))) (q (q (w 0x1e7c1db84250ef6 0x73c09f83f712ba 0x4fe0b38755009e 0x4fc28d88450f3d) (w 0x49c3aa804f070a 0x49e45b83f2809f 0x4fe07b82c507ad 0x59e08c82dd01c5)) (q (w 0x24aa1dbc02907ad 0x111c0a0448384f2 0xc7c24941418886 0xa0c13c857a898b) (w 0x172e14286c48a67 0x17a623288a30f75 0x24e430bc2570545 0x1e5c26586550b66)))) (q (q (q (w 0x1e6c3aa85cb009e 0x13c3cb87550a32 0x172e1a0830c8997 0x110427783b90281) (w 0x5b44a38297088e 0x132c3cf879b02e2 0x1e4c09e877a8283 0x11042218401080e)) (q (w 0xfdc02787970082 0x128c1f840418282 0xfc2027c4651126 0x24da09ec19b0346) (w 0x15d4100813303c2 0x17e41ce41418b22 0x12420b8c57d02db 0x14ca14bc345067a))) (q (q (w 0x24821dcc64304c6 0x19243d9837f007e 0xe72220c0070992 0x16dc1b94443860a) (w 0xb1c1c48372888f 0x4da265c5bf061a 0x19542ba81190076 0x90c15046218992)) (q (w 0x1672342c1eb048e 0x24541b946c5849a 0x15dc31f46cf8586 0x1bea2bbc43f02be) (w 0x1cf43c6878f097e 0x38c1a084708df7 0x23fc1a9812b116a 0x1c4e48386290c62)))))) (q (q (q (q (q (w 0x10ec480812d1169 0x1d0628e86a68e57 0x15da3aac51d0d8d 0xb0c1b9477b887a) (w 0x27421d88ec8f0f 0x1b140f547938562 0x91c0f546c5894a 0x1e5e1d586b8848f)) (q (w 0x1e6e07f815703d5 0x24223cfc517107d 0x145c44947fb8842 0x212e16b85b6907f) (w 0x18fa432c51904a5 0x219426444df89be 0x254c2a681349147 0x229e2968565022e))) (q (q (w 0x23fe02086930ba5 0x240e09a854d026d 0xb9e01282e70b6d 0x2372477c51711dd) (w 0x22dc43d490984be 0x183c395830c922b 0xabc324883d0c96 0xee61dc88ca8e57)) (q (w 0x24ae48985191186 0x1412498c2610411 0x6c00e493587da 0x24e6185839c926f) (w 0x1b3a49ec2db0f85 0x14b40f54947878a 0x4c00c893692a7 0x97c07c8208926f)))) (q (q (q (w 0x14141c585ca81f3 0x14b428c85330fae 0x1fbc03f891a8b97 0x1c28c87eb111a) (w 0x1ecc1bf803f016a 0x19241c583990d36 0x24aa3f5c2c50992 0x1ae248dc0070b0a)) (q (w 0xb6c1bf49558136 0x14c418687b312c3 0xdfc01f800712aa 0x5b24b5c2c50f66) (w 0xb6c003857d1236 0xdfc19180b512d6 0x1fac26486490f66 0x192c3ef837906ee))) (q (q (w 0x90c14f416d8992 0x14c412381eb0e26 0xf1431f807f0a5a 0xc8c003851d107a) (w 0x91e3d9837f007e 0x14c434281cf0e25 0xf1431f807f0a5a 0x91c01f8007107a)) (q (w 0x91e19187b306fe 0x4cc0788269053d 0x18fc10c81e91186 0x14b42d183c5022e) (w 0x1c34d8247013a 0xe643d9837f007e 0x15d42d986490716 0x91e16284c90caa))))) (q (q (q (q (w 0x9a629882db0619 0x22d41a9812b053d 0x168e28e8471089e 0x11c41a9812b1169) (w 0xa82342c1cf11f6 0x96c12586850b46 0x18fc35d815702b6 0x26c1ce83c50d72)) (q (w 0x17e4311862b00fe 0xc342be85810a62 0x20f432a85b3000e 0xfc1bb83230c92) (w 0x192c3ef8379058a 0x8bc4b245a38992 0x1b743ad87350eba 0xb6c2d1462b8082))) (q (q (w 0x1f7c1bb8379048e 0x1ecc1bf816d0c96 0x268a0b6c4c90c92 0x15da123c72d0a3a) (w 0x18fc03f800f0f26 0x10fc183830b087a 0x20f400382c502da 0x1f7c1bb83790646)) (q (w 0x1ecc1bf803f0c96 0x18fa0b6c4c90c92 0x2d41c5884f07ce 0xc1c16d8854860f) (w 0xc8c00385b700fe 0x14643d9837f007e 0xc2e3d9837f05ae 0xc8c16b89550b6d)))) (q (q (q (w 0xdfc003830b007e 0xc2e26486490f66 0x141428b89570ead 0x89c13984ab07da) (w 0x44411781ed0442 0x88408b87348443 0xdfc38f87510eb6 0x14ac183893c8aef)) (q (w 0x14640e282530af2 0x4d40ca85771226 0xc012802d0272 0x19542ba80070616) (w 0xdfc1918397016a 0xc2e26486490f66 0xb6c42a83990d1d 0xfc2db809b0646))) (q (q (w 0x14ae16b8323000e 0x1c7c35c80a10c55 0x168e11788408aef 0x1cb2342c6ad0d32) (w 0x1cc43998727130a 0x18fc0f086848d77 0x362342c38b0732 0x294034889504ee)) (q (w 0x17e440a8549073a 0x15f42e8830d0f86 0xfac09a4069800e 0x1a1416d80688a93) (w 0x4440ca803f0a92 0x4e40e281cd026a 0x15dc0e786bb022e 0x940168139026a))))))) (q (q (q (q (q (q (w 0x15842ba852b0006 0xdfc19183970caa 0xc2c26486490f66 0xc2e07f813280d3) (w 0x45c2db802d0269 0x23b2295c2e705ae 0xde22bbc2c105aa 0x192c3ef837700d2)) (q (w 0xd82034c16d0992 0xb5c163436183a2 0x24423f5c5bb0d0b 0x73c46f48158a32) (w 0x26143cc48fb8a3a 0x246e47d89118f22 0x18e405a88150f3a 0x1f7c1bb83970ca2))) (q (q (w 0x1d4c26486490c96 0x1a60b680690f0a 0x1f0a0b6c5310b95 0x18fa2e5c2db022a) (w 0x2614350493d848a 0x22ce02088b292ab 0x12ac26b89230449 0xe641cd88ec844b)) (q (w 0x28435c4923811a 0x24724b5c73512cb 0xa409c491d8042 0x8bc3a349738042) (w 0x260e16d892292ff 0x1e43a980070d36 0x1ecc1bf803f00d2 0x24d24cdc4c90c92)))) (q (q (q (w 0x230c29780a5050a 0x840148973026a 0x1dc249ac03f00f2 0x24d449087ef018a) (w 0x205448985190626 0x1a403c80071336 0xfc05a86550aea 0x132432487b306fe)) (q (w 0x25941cb862a8627 0x266e0f685a28c57 0x1d1a4cfc6ad0d32 0x1eaa4d2c8331336) (w 0x267a4d4c7471336 0x8401481350222 0x132432a85750882 0x3c3bd8982933f))) (q (q (w 0x1c4cf808d1357 0x1ecc1bf803f00f2 0x18fa4cfc4c90c92 0x1a3a4d6c43f087a) (w 0x26ce4cf89af8142 0x260a4dac1cd0ce9 0x31414f8219135a 0x26d24dbc03f00f2)) (q (w 0x1ecc1bf89b70142 0x132432486550b66 0x18ac4cf89b3000e 0x7dc189c0690626) (w 0x2b411080de936b 0xb5c3a7837b0016 0x8bc0f6821301da 0x1642fa40df8e6a))))) (q (q (q (q (w 0xdec00580ad0216 0x2e416b80850e9e 0xe7c10884af04d6 0x37c11781ed0532) (w 0x13e43bd892b0e6a 0x3c29680b503ee 0x1c3d9837f007e 0x9fc46188ca810b)) (q (w 0x2e640a89130a32 0x1ae206fc2bd0619 0x21c04280a10172 0x248403c852d0aea) (w 0x192c3ef83730056 0xdfc01f8007136a 0x195432480b50f66 0x2160fb80690992))) (q (q (w 0x2d43bd892b0eb5 0xdfc01f800f0a5a 0x1c26486490f66 0x88405c875a8443) (w 0x14b449080b5010a 0x192c3ef83730056 0x7dc0348079136a 0x1ecc1bf803f000e)) (q (w 0x15e2042c4c90c92 0xb5c3c040b9837a 0x8863d988c8837b 0x8224dac4c90c92) (w 0x21fa4dcc0ef04be 0x81410481390536 0x15e243fc025005a 0x7fc12f8133033e)))) (q (q (q (w 0x230c14282a10a0a 0x22c293852d0fde 0x5b20cfc0070122 0xde44dc832310fe) (w 0x97c4c8416d8a32 0x149c29685791186 0x2484296892a90ff 0x1e401f8007126a)) (q (w 0x146412985191226 0x21403487290e3e 0xdfc05a86550aea 0x21626486490f66) (w 0x94e07781790411 0x15e2144c4db0511 0xc3247ac25311ea 0x1414281834109b2))) (q (q (w 0x129c21b82e69257 0x3bc10282090272 0x23d4495828d0af2 0xb5c3a7428d8512) (w 0x11c0bd813885cf 0xbd407a864111ba 0xb8c1c1836d058e 0xa3428b875705ce)) (q (w 0x19542c8857502da 0xaec16980b50c1e 0x1f7c1bb83790646 0x18a42df85270c96) (w 0x1ecc1bf803f0a62 0x1d4a0bdc4c90c92 0x5ec3f7428d902a 0x1ecc1bf803f000e)))))) (q (q (q (q (q (w 0x192405a828d02f7 0x213c42a48158992 0x145c16b82db08ca 0x23763a887ff0eae) (w 0x141426c834102e1 0x14ca3ebc5190fae 0x1fae43487d70fd6 0x3d4077825711ba)) (q (w 0x20540f382050406 0xdfc32a8591000e 0x192405a828d0f66 0xddc1bc8323072e) (w 0x2056264864b0fbe 0x2743fb80f50a55 0xfc32a85910aea 0xc8c32487b306fe))) (q (q (w 0x192c3ef837706f2 0x1c40a852b8992 0x1ffc41f8756902b 0x8243a884a504ae) (w 0x3cc162816d040a 0xde41cb88150006 0x16442ba800706ee 0xfc32587df0caa)) (q (w 0x2d414687b306fe 0x1a6a40ac4c90c92 0x14640cf483f811e 0x15d42d9883f1226) (w 0xfc05a828d0caa 0x132432487b306fe 0x44c43f48dd902a 0x1c41f891310d6)))) (q (q (q (w 0xfc32a859b0b66 0x2d414687b306fe 0x22c04884c90c92 0x205446e887f810a) (w 0x10841794815810a 0x113a46ec38306da 0x190410488f5830a 0x5ec324493581ea)) (q (w 0x374323417b8992 0x238a06ec3730c8a 0x264609c864580ea 0x60e00381790306) (w 0x78c4ddc0f50951 0x3bc0c18200937b 0xa2c143857900d6 0xb1c17e831d1286))) (q (q (w 0x151420a85bf05ae 0x1c04580910a4e 0x1ee20c1c1e3135a 0x4ca2dfc1e301de) (w 0x3d42df49bf822e 0x270628c875a8b7f 0x1ecc1bf87eb0eb5 0x1f7c1bb83790646)) (q (w 0x192405a828d0c96 0x79c26486550b22 0x3cc07a80ef02f6 0x192405a828d000e) (w 0x5b43ad417b8992 0xa340bd820503ce 0x19542c88575000e 0x1ecc1bf803f016a))))) (q (q (q (q (w 0x192c3ef83770c92 0xe64133416d8992 0x5842cf85cb02f7 0x1d6a146c19504a6) (w 0x1e644e08289033e 0xfc048808b0fde 0x1ecc1bf816d000e 0x16cc2ba8649016a)) (q (w 0x14aa0b6c4c90caa 0x21440a816d10fe 0x172c09a4085800e 0x136c120850282db) (w 0xa2607a884a833f 0x30406c44db8646 0x15ec133819d0336 0x10dc28e848910ce))) (q (q (w 0x7942db8641126a 0x81410482d7094e 0x14b431485a109b6 0x1c3f785310a4e) (w 0x19542c885610aea 0xddc1bc83230c1e 0xdfc01f864b0fbe 0x30626486490f66)) (q (w 0x1b043ff87550d71 0x80c07a82570d96 0xe5c0f3809b040a 0x5b42cf817a8337) (w 0x94c0ca829d02c2 0x82409a813903ca 0x3040798025040a 0xdfc0cd8323000e)))) (q (q (q (w 0xddc1bc86490f66 0x15d42c8864b0fbe 0x1e42060c4c90caa 0x1474488417b930a) (w 0x1e7432087850ea6 0x19542c880c10872 0x1f7c1bb83970c1e 0xa22060c4c90c96)) (q (w 0x66e191800701e6 0x238c09c4253807e 0x15e446188bb05ae 0x1c3f785270a5a) (w 0x235c0524289807e 0x151c2978305071a 0x230c0e6829b02da 0x9409a8139032a))) (q (q (w 0x81410481e50512 0xc8c00389b904a6 0x172c099416d807e 0x15e413381bf0732) (w 0x16dc3208437089e 0x149c31485a105ae 0xc8c30785750a62 0x192c3ef837706f2)) (q (w 0x19243d9837f007e 0x8140f284a70412 0x94e26486550b22 0x9409a828d0271) (w 0x81410481e504a6 0x16cc003816d0336 0x19542c885610aea 0x1f7c1bb83790646)))))))) (q (q (q (q (q (q (q (w 0x1ecc1bf803f0c96 0x5b606084c90c92 0xf9c24687c90f49 0x1b041f1844908a6) (w 0x18fc1e182bb072e 0x11ec246419b8716 0x16ec46e86270f46 0xb5c163878107ce)) (q (w 0xe2c31f819b0f1a 0x3b416983230576 0x66e0dd825701ea 0x15f42dc82d5058d) (w 0xc8c1ce85f90bfa 0x15e42da868484a7 0x21a412c82530336 0x3bc07a8323000e))) (q (q (w 0x14c1af80748337 0x1ae2029c137091a 0x26c10282030336 0x16440b6800303ce) (w 0xde432886390caa 0xdfc32587df06ee 0x30426486490f66 0x1e1448d87528183)) (q (w 0x30421c879d0c82 0x183c31c8377072e 0x192c32885910fbe 0x21403484c90caa) (w 0x15e4140829e8183 0x1c29685271186 0x1a844c286ac82db 0x9dc14f88bd0d56)))) (q (q (q (w 0x3d407781ff02da 0x132432a85b3011e 0xfc04580910fde 0x1d220cdc397000e) (w 0x255c4c284ab0456 0x50625f81408457 0x94e28e88cf0e86 0x1d1a115c22b0d41)) (q (w 0x94c11587ab0282 0x4cc088829f04e6 0x7840f281fb1186 0x1c29685750b66) (w 0x97c12c841c8283 0x504115c201053a 0x15d40458091011e 0x1c26486550b22))) (q (q (w 0x23d43234141872e 0x66c0a0890f07b2 0x18a4264864b0c1e 0xdc4003803f082a) (w 0xc0449c41418a3a 0x180404781410337 0x506003803f082a 0x12fc287896710dd)) (q (w 0x239a129c4e10d32 0x1a6422e84b708f2 0x94c277816302d2 0xa4a0b4c04109c2) (w 0x2362129c0410dba 0x12fc12981690762 0x13cc27786990322 0x1a843ae892d09c2))))) (q (q (q (q (w 0x19c4047851f08fe 0x5a61cb8007082a 0x6460e481bf0af1 0x2e20dfc32908a1) (w 0x24b428f40b9838e 0x112412b84f7038f 0x5a407a83d90c8e 0x183c1cb83710282)) (q (w 0x105433884c90c96 0xf920a0c007007e 0x1a9c0b4c4530842 0x99e07686a10d3e) (w 0x1e3446888dd0f01 0xb4c04782d704ce 0x1f7c0a083730576 0x99e28e84c90c96))) (q (q (w 0x7ec461818702d9 0x5b6003852d03ca 0x16dc19283270456 0x15d42d9826705ae) (w 0xfc3f786550b22 0xdcc003808b0122 0x132432587df0282 0xe420c3c08f0d46)) (q (w 0xb6c14f872b01a2 0x7940fd88c30272 0x19542ba85b3094a 0x1c01f852d0fde) (w 0x192c30780f51202 0x8ac48482008457 0x14740c380f50586 0x18a430786550b22)))) (q (q (q (w 0x244045803f082a 0xdfc0a08373000e 0x192c3ef86490f66 0x506047869b0992) (w 0x2e40ca88e30269 0x61e00385270af2 0x50606080850281 0x2141cb83130d75)) (q (w 0xa7c06880ca832b 0x1534131817f01a3 0x96c45b422b81fe 0x1d406a829f04c6) (w 0x1c09c813311c6 0x230c05780ca81ab 0xc7419380d5053a 0x1dec11582d70b6e))) (q (q (w 0x1fbc296800f0aca 0x6541b9802b1242 0x1e428e8141000e 0x157c2ba85b30182) (w 0x192c3ef86550a96 0x19243d9837f007e 0x1c4c140d58992 0x1ecc1bf803f00f2)) (q (w 0x15e20cac4c90c92 0x4da115c2770502 0x364033819d11c6 0xa7c12d80bd0af2) (w 0x19e00385270456 0x230c0e680af1249 0x182c1618067053a 0x150c3bd819506e6)))))) (q (q (q (q (q (w 0x1fbc293852d001e 0x1c01480f11242 0x16cc06080790282 0x19542af85610aea) (w 0xdfc01f864b0fbe 0x35426486490f66 0x6561e283d68053 0x192c30780c106e2)) (q (w 0x67601480d50992 0x238c131805f01a1 0x1e4003813900ce 0x24843f785310e26) (w 0xdcc305802b0586 0x3540148901033a 0x1ecc41e837f007e 0x15842af87df0c1e))) (q (q (w 0x192403c85b30aea 0x147426486550c96 0x5040608085000e 0x17e315871e8053) (w 0x44438f899b0e69 0x356046869a81a3 0x7b40cec8c70421 0x1c7c39a86dd045e)) (q (w 0xa40a082678eba 0x10404280c1010e 0xac2988671038e 0xdfc01f805f06e6) (w 0x192403c87df0f66 0x21400384c90c96 0xa601481410182 0x3bc0ff822b0545)))) (q (q (q (w 0x1e404881418a4e 0x1c20a86010336 0x110a0e3c08f007e 0x7ec32141ff85fa) (w 0x7ee09983eb0c7e 0x8ac12c81e5049d 0xe340fd81c51186 0x1c29685270716)) (q (w 0x964461841c84ef 0xca40b6820104be 0x14b413b839d0656 0x192c0e380070336) (w 0x16442ba85b30c92 0x1fbc04784c30caa 0xfc04884150c02 0x93a0cdc00700f2))) (q (q (w 0x1e40a041c78946 0x9641444141800e 0x5b4100824f84be 0xc0419283270282) (w 0x2443f782d70b6e 0x50601f800700f2 0x12940f288c303f5 0x3d4480824f0402)) (q (w 0x19240cd83730282 0x19542c885750b66 0x130c325860f0fbe 0x1e401f80910a5a) (w 0x1cc0ea4141800e 0xd84245416d86be 0x191409b416d82da 0x22dc0c381328337))))) (q (q (q (q (w 0x50434d41fb800e 0x19243d9837f011e 0x50601484c30182 0x8ac461825b0545) (w 0x1c296852700ce 0x714131864280cf 0x1fbc007877b00ce 0x16cc03c80070882)) (q (w 0xfc32a85610aea 0x130c32487b306fe 0x7344cf867a80cf 0x19c015897306e6) (w 0x15d4060808505ae 0xdfc32587df0caa 0xa426186490f66 0x1c0cd40678282))) (q (q (w 0x1cc24581d48337 0xfc4d58440849f 0x130c32487b306fe 0x32a13bc00700f2) (w 0x4dc4718075019e 0x7ac2ea863f07d6 0x5f40bf82ff063a 0x1fbc07f85b702ae)) (q (w 0x1c29685650a62 0x69406c40cf807e 0x2c445b88b50346 0xa2600385270af2) (w 0xa24146c4dd0c7d 0xb0c16d830d0d8a 0x20f406780f1079e 0x1dec29685310fde)))) (q (q (q (w 0x33e003803f001e 0x1d7406780d10265 0x1b141468578819f 0x14c441e830d120e) (w 0x3c3bd852d0a4e 0xf3c16182db01a3 0x14b42b281770a9a 0x152431f4289800e)) (q (w 0x7ac05c88e30baa 0x1dec29685270a62 0x122a14dc007001e 0x238c0ea890307da) (w 0x14b42b285270afe 0x1bc2a44313800e 0x90c12280d90c7e 0x2bc18980cb0482))) (q (q (w 0xc9c14d815702b6 0x16dc17f831d064a 0x644389406f800e 0x14c42618649107a) (w 0x2be16180070a4e 0x55c16d83c501a1 0xa2403782c3015e 0xb5c13b8373019e)) (q (w 0x11043f7800f0ef6 0x15842ba8079000e 0x1f7c32a854b0abe 0xfc32886390c96) (w 0x130c32487b306fe 0xa4060808501aa 0x15e2014c0670282 0x964033c1330226))))))) (q (q (q (q (q (w 0x78c100829d04be 0xde419185b680df 0x45c0fa40af86ee 0xbf40ff84468183) (w 0xb5c06080ae819f 0x166c03780f501de 0x1f7c32a85910aea 0x19240f189ad0c96)) (q (w 0x1752037c5270992 0x2ba068c38b048a 0x1a6a06ac7f701ea 0xb5c06a808f00de) (w 0x19542c8864b0fbe 0x1c04e80a30992 0x24407987f680df 0x1a4416b80ae81ab))) (q (q (w 0x230c03340d981aa 0x78c100825f04b2 0x37e06f837280cf 0x33e2988601019d) (w 0x66a029c06500a5 0x14c0a0c32b063e 0x14c42ed87f30346 0x149429e85270a86)) (q (w 0xf9c029415b800e 0x1ac12581410c7e 0x176c4d6815b000a 0x149c2a285430a62) (w 0x1c08b85250a7a 0x196032816c80a7 0x194195831f049d 0x1ac125863f07ce)))) (q (q (q (w 0x14c0cb8131000a 0x176c4d6883d037e 0x15142a185310c52 0x1c29381170afe) (w 0x1960d0806a80a7 0x75431f83e70915 0x4c400280730496 0xc94193819b032e)) (q (w 0x14c1b985b7063a 0x26b441e80ef0182 0x19408b857f03c6 0x151404780cf1286) (w 0x61a029c0070a4e 0x4cc10081790de6 0x78c4d6811700a6 0x196003899080a7))) (q (q (w 0x20f43ef89bb00a5 0x1bc06c82d703c6 0x28404e800701aa 0x16442ba859b0146) (w 0x192c3ef86550a96 0x132432886390c92 0x1b2c4c286c680a7 0x182c494892280df)) (q (w 0x3fc4df4073857e 0x28c04e852d0aca 0xbfc05980ca819f 0x19244db83730b6e) (w 0x19542af85b30142 0x155c264864b0fbe 0x1c051809d0a4e 0x16dc18e819a81b3))))) (q (q (q (q (w 0x1ac491811706e6 0x19542a585750142 0x1104264864b0fbe 0x28c04e85270a8a) (w 0xd04247406b800e 0x36428f806b0676 0x19c40be818102fe 0x55c04e80a30a62)) (q (w 0x1104067815902aa 0x194431c87b306fe 0x132432486550aea 0x19542ba89bf000e) (w 0x74428f40cf8992 0x238c45340ff839a 0x15d406780ff0263 0xdfc02980690caa))) (q (q (w 0x21426486490f66 0x1c04e85310ce2 0x33e4da80290146 0x8642ce80bd053d) (w 0xa3205ec0c1094a 0x3fe233857903d2 0x248c18680bd0a3e 0x222421d86cf01e2)) (q (w 0x20f408b82b1078a 0x1c29886710a4e 0x166c30780cf12c2 0x19542d9809d0146) (w 0xdfc02980690882 0x1f7c04286490f66 0x2f601484c90c96 0xe5c26b84ef11a5)))) (w 0xf441e683730c7e 0x192400388e30272 0x192c3ef86550aea 0xa0c4490992))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,262463237744594295481530728452),(3,67),(5,68916741616798397803937940),(6,1148557009711145167),(7,1805979735667294212),(8,12080816263),(9,1053962173398220933),(10,311992929939422357805041467422),(12,1053962173398220935),(13,1053962173398220947),(14,810728206269186100),(20,544992735825149993),(23,881489781753121847771413585988),(24,846777347407683732),(25,76472970796818191319736488),(27,112163609419941),(32,235),(33,9076694401758298259591),(37,33249297417062336535273510),(39,945894393597824541485775437862),(41,4464580479235312230441),(47,69275474198580),(50,27040813333539462531036014321938755529357161185284),(51,549962107977742960760864975076935606804516),(52,4464580491879494524948),(53,741807169896827238078543606706464798591061024749918453764),(55,1148543813825724446),(56,2039991),(57,484618584794857917140900228062493840392198),(64,12483518613),(66,572023680109625385),(73,19949194611137382822494212),(87,841829452516177347846678298628),(90,3383679),(91,118760477753477),(92,14610298719827592028177),(94,38992322263063670110363652),(96,421967748591707827500592728364643877175300),(102,3394507187324513845260),(103,38992322263066971732254724),(104,1837537925454864445),(106,1387138925356982277),(108,90552450311702021503944361847817085579636697750142980),(109,20737392660),(110,8458646320798746945716399993430057),(111,1010261834662661672072936759362),(112,125359158239381),(113,1612355193830686758),(124,11363649248705133256724),(126,10773348923201055662084),(127,8377615648975503965001015271809068),(128,1612355194434920486),(130,100617462030469),(133,1031424932129947781),(134,810742502202318980),(135,76473671809121789301661864),(142,10846928735012546469894),(146,16712007864),(147,487301963811341286000979146616945768546308),(152,3300651863463981779575708234092700159088574468),(158,1612345847780466735),(159,13134550210374361489413),(160,16625930468103925787443000307301917756171984355332),(161,1387199398966370324),(165,70124486763722567666942116),(168,1031424932129874068),(174,15053034108739421585474),(176,1751958533056086060),(179,1612355193830449159),(180,9335137994714801275044),(181,12685050031),(183,8412562077158187901096),(184,32039965719552235623956508),(189,9408979014206442307691),(193,20741444658688269959796728622179793732532260394098081826775046),(202,1603338648727093284),(204,1612349146718289993),(205,27040813333539462531036014322012542505651999391748),(206,5172640917320004034058829427916948),(207,14093889002891697954875),(215,135252212621487),(216,1139542110049312935),(219,16108085391),(222,16913072199),(227,124825243609793222985269274),(238,2292182188181463838263381710028846),(239,1661888742619365449),(245,14905230450026009223186),(248,125906229469331),(249,9076653871010986516646),(250,421967748591707827500592728362994609733636),(253,402911936814884170552430212050848497844228),(255,191321265004572),(266,1031427680908943508),(272,27716730953),(273,136904768561336),(274,945862056898437423725693362270),(276,1107989974287311029),(277,14610298723676822274079),(291,61149356030105994762009228171599577129),(297,1148522920622260288),(298,11806208975238779445265),(307,76473191833453809749114932),(308,262470491963666838497532100612),(312,9298019301845659697300),(318,886464204214995786619224137798),(329,9408893424920318804130),(331,111225898279992692591681584),(332,9372053976120137523348),(341,8449455565305607004329),(344,1612349146516611113),(345,8634058124478226407589),(346,13826056326),(347,14631461010),(348,124804368744580),(355,11953940561512800755716),(357,3837377681476385538089),(358,112163609419908),(359,13208440776057900425257),(360,125358017388676),(368,131957436039342),(371,13422354496),(385,71335183677961894102401192),(387,124826313813701618007859250),(388,1612358493171130438),(389,49187358565167906820731697376048496644),(390,15053020595190753755202),(395,4722938507100114632774),(396,119860593524899),(406,71335183677961894706446504),(410,139101979844796),(411,76473671863186975331123381),(419,1860056472676327497),(420,140201759989950),(425,66527702065188),(439,1080994217999302828),(442,229254348963860),(445,14563213376),(458,1148538865957093530),(475,107598235323386771133341701),(476,8194410430913191270894117172150301),(483,1868003),(493,76473745600617077198487733),(518,886453928013438110653714071558),(519,59490174161316707070107549551934619716),(522,1842008535035191302),(524,32946918338680239438708780),(537,9187559540726332858536),(544,36573843389476818275966980),(546,4722938507100114632777),(551,1639371844329504812),(552,1639370194458083372),(560,139654017376430),(568,13503584177088541343790),(574,1053947328648847525),(577,14093889002892771729467),(589,66527433555988),(596,886454532365473789395949920292),(602,139104060407987),(603,77078356124919273377595554),(604,9408979012556504359090),(610,911162558709718157058307104816),(613,67797524066769466065261982709740748804),(623,124836496411929454764834866),(627,76473782516625421978943650),(644,1080983771162443888),(648,140203706269886),(649,138553767559237),(650,5172633493308538258687149508755618),(656,1751936540138848260),(657,3481897),(658,1769950938648330244),(659,1787965337157812228),(660,10957937992465178337321),(662,1823994134176776196),(663,3318039),(664,1842008532686258180),(665,14905541226988472623148),(666,9335097462319832473764),(667,97021019899522999416127536),(668,125357747904540),(671,51177427936563469212387987540404125700),(677,3547409),(680,70124671235665804878184584),(682,101709120962600),(685,36875632109016305906196500),(686,2793757),(687,3547421),(691,3350821),(692,3252519),(696,11843278096073809510436),(697,631420150387174527681011482786),(698,3547433),(699,2150158270166432550494117516427270),(700,1783483730447679532),(701,1819512527466643500),(702,14352044320389790793794),(704,14499618272979467206722),(705,14794766178158820032578),(706,14942340130748496445506),(708,11400556238304780255240),(709,19647332235247981995261972),(712,3547445),(713,1026930678283411508),(715,3137847),(717,3547447),(718,15237560095721850101786),(721,1148518522441580710),(724,9335097462319832539309),(727,10921215642752396894246),(729,3547457),(731,247610980104290664207699984388),(733,3318085),(734,3318109),(735,3456788386828252150479121295447848218536230916),(738,38690312209609749105352712),(739,3481929),(740,3514697),(741,2150158270166358740993775751208999),(742,229256362475570),(743,38690312250155892734410802),(744,14610298737421724516418),(745,631425893486019173392735183010),(746,1837537925454839866),(747,756685010740740136),(748,1026900988382969956),(751,2941269),(752,139652540383304),(754,3514709),(756,945894393560867997993488883774),(758,3449175),(760,3514711),(762,80273342496832),(763,138548264091780),(767,1143994578694602878),(770,196819359965222),(771,1080944183911415920),(773,186923755470921),(775,3416421),(776,3481957),(779,1441255793197850686),(781,316951037510582239310199111718),(782,3481959),(784,544992732738035719),(790,819735405523927094),(793,124524082295756912652320816),(795,576527279736979476),(796,3481969),(797,1139548160853319868),(799,227057339220018),(800,881506399244266231986032812052),(801,4722911475603524255792),(806,576527277119471664),(807,138542827675701),(811,828761849185280133),(812,51177427936563469212387987541813526534),(813,12214337567),(814,16711589952),(815,68915560935102388437680265),(816,1117012568181407864),(817,2596462900193605457090606491222064),(818,76473450452714098211061929),(827,16712122552),(831,762599174271048242202402865158),(846,138550881624118),(850,1842008533558673412),(855,130305551278212),(861,8117378109641878962228),(862,80273342496798),(871,13135613061535890161741),(873,109962438058089),(875,11363649242107861958661),(877,136904768413865),(879,1148546562806874247),(880,9335178530949804883988),(881,63477898356985087765374372843675754590),(882,187473511129126),(884,626472924403049034315885772984),(886,136905372393641),(888,9335178533160573698252),(889,1396149423549374502),(891,1612349146718314569),(893,1085492862978392118),(895,1139543211641315501),(901,631420149206582906963197501602),(913,4722911475603524272188),(923,1491011),(924,4686017966014822866973),(928,1080934837189615644),(933,8560118013149324804231),(934,38690090808144070233686045),(938,1080934837189615646),(943,12544614731971680378972),(945,66527433359380),(946,1612355193830891558),(948,544992734080311325),(950,1116972980930379896),(951,1080994217999343788),(952,4686017987456105152543),(954,8892303531561723437192),(963,186923755470925),(969,59485001557597738060211486389254012932),(971,6375989312),(973,8194816467083355486296141260275716),(975,4103510000078896115692321176743685211910930498),(982,38690090808144070703505439),(983,1080963974248079414),(984,107901352276055761768742960),(985,3383639),(986,12654934849062871531528),(987,3383607),(988,28318010464902690997973752619012672195767316824068),(989,14093884496544566616126),(990,9408965508355497345198),(991,1067452075250319412),(992,76771438552926975259410462),(993,262470492037476332793191841836),(994,1612349146718314566),(995,14563606600),(996,140204712886460),(997,1121515067961442473),(998,51681744683028),(999,423388947205881876),(1000,11400664334043095466032),(1001,1085489570752692425),(1002,101716973256744),(1003,4259615216468468461198438954293855456258932764),(1004,1148557007965823149),(1005,2941271),(1006,2548021),(1007,3416405),(1008,1049393693591076904),(1009,101709120978984),(1010,14563213342),(1011,101712879058984),(1012,140204713017532),(1014,38690312209621295118663728),(1015,2435213428603421245444),(1016,136905372541112),(1018,14563213340),(1019,1387138925356941332),(1020,9335137996364538290345),(1021,9335137994715271078064),(1022,111225861422538290866487344),(1023,1139543212245614780),(1024,77077913407565104177053858),(1025,136903694680247),(1026,1544795152307732550),(1027,1639371844329504805),(1028,2435217944298347732996),(1029,1148522370933645490),(1030,855785096552456327),(1031,7305734904839054360711),(1032,109963242954804),(1033,11274739752),(1035,101708449873960),(1036,101708449775644),(1037,3416373),(1038,101712006660136),(1039,101716167950390),(1040,2793781),(1041,1535756613347213332),(1042,306275014788022292),(1043,12581165904211053658180),(1044,3837377684774584614932),(1045,855785096552505513),(1046,1121531562716209321),(1047,1044936279962443912),(1048,139100838273117),(1049,1144052852475240513),(1050,4464621029774571585553),(1051,24092639252),(1052,9408979023552425967798),(1053,70376864907284),(1054,3383655),(1055,4295401493),(1056,1148519072331612326),(1057,9150665995397530320961),(1058,140204444418232),(1059,136901613240372),(1060,11437553318590417354790),(1062,1148557009711120606),(1063,1720445434923434075),(1064,9335106447525834768546),(1065,27716730950),(1066,2150183033198643116711202311913476),(1067,828762948898160788),(1068,3837251568591855321096),(1069,76473118411324069437014148),(1070,1396149973036736550),(1071,314468810017930061361778638892),(1072,8633927509091902857378),(1073,12544848947193273139292),(1074,113945944516666255821168681),(1076,1387144422915194909),(1077,11437553318590417379366),(1078,125357747904576),(1079,1148557009711120574),(1080,1026930678417629238),(1081,38387490355314592152240172),(1082,846777347407683748),(1083,1121496924677243028),(1084,1139548160047939757),(1085,89464680070542517336350758),(1086,828761849185280148),(1088,12654934864457913368612),(1089,1531349231054061632),(1090,115759370103550851404333104),(1091,136905708339401),(1092,36573843420999817516859428),(1093,1022420481855627428),(1094,14093889002893577035807),(1095,14942340133497141215263),(1096,945894393560854487196217425982),(1097,14093889002893577429086),(1098,2150128559605231334346751075393563),(1099,12544812889798481444884),(1100,186923755315220),(1101,1531349231053832212),(1102,1080962875139153972),(1103,70126147029240945290018964),(1104,1144039663100477509),(1105,4686017987456105111593),(1106,16107044919),(1107,402911604426740729721984663024306829180932),(1108,16107618416),(1109,9076874545743393079471),(1110,9408978989464948195503),(1111,38387564160299237917556784),(1112,9335178533160036696237),(1113,76473819184913246393303202),(1115,262463237744544753136515039236),(1116,4685981937218273804319),(1117,11806492703663698731025),(1118,131945757810729),(1119,855785096552521903),(1120,77077654905422054855901346),(1121,14905446628855839596585),(1122,27984953364),(1123,631425893227562073486848860322),(1124,22952001609),(1125,576527277119488048),(1126,77078097884006443725979810),(1127,1144046255405473857),(1128,1135039056150732865),(1129,2064566),(1130,9335115476717939490980),(1132,1148557009710989502),(1133,8560194574893215719588),(1134,1085493417768173764),(1135,13577380161132121882672),(1136,626473528607488226524034048162),(1137,21763099804354644795244548),(1138,247607956756593339174915981316),(1140,1144034165945630846),(1141,468429891482976276),(1142,262470492037476332790507159556),(1143,111225861422538290866487376),(1144,14093889002893576904751),(1145,1000352270531000332620770238505),(1147,1747458235386396716),(1148,33853944744784538091667500),(1149,111225640025577310529265705),(1150,1396185707433091110),(1151,77078356138423475190013980),(1152,1603340298196131876),(1153,6004316231099598000573751083728900),(1154,81921737293916),(1155,1612345847981678639),(1157,1612345847780728911),(1158,1396220891536703526),(1159,13134550210374026240036),(1161,14093884495993535733819),(1162,3300664114626700120080608254662740416550551556),(1163,85836131535096576324304908),(1164,139104999932013),(1166,10920940888539839766533),(1167,51177306242105847302383458256748167174),(1169,262471398731795987425350795270),(1171,23958618180),(1172,1603340298196131908),(1173,67798375982450341819159346552366448702),(1175,2150158270770895451292580360273924),(1176,11363487112520337170452),(1177,1148557009375109293),(1178,60487095108637490171915278097915912212),(1179,8634058124478226268212),(1181,136904768684201),(1182,1860040526267899954),(1183,1612344197237891113),(1184,1139543212245352635),(1185,1396149973036736553),(1186,1878059875465732164),(1187,1603468391300767821),(1188,9408965514404019552462),(1189,140204444549336),(1190,1396151622304153647),(1191,828761849185075237),(1192,136904567234744),(1193,163425616602537183589726994436),(1194,9408979020803511975964),(1195,1139548160853319900),(1196,16711614647),(1197,8892375604549595537584),(1198,17114800312),(1199,14093889002892973293630),(1200,22952001615),(1201,1121531563320582328),(1202,524343),(1204,1148557009912316094),(1205,1491008),(1206,55530236444692),(1207,1085497268139270320),(1208,3984965149814424109076),(1209,10920940892388331790341),(1210,911162558709727164256689332241),(1211,1603343596999450660),(1212,186923352809492),(1213,306277763567206420),(1214,27649843304),(1215,138550881722422),(1216,100617461989524),(1217,262471398473541570393417072646),(1218,1148557009375502556),(1219,2150165698410872832571265144373252),(1220,22885113960),(1221,13134550210372281212969),(1222,4501446939737518915604),(1223,1612420065218281542),(1225,576527279736995910),(1226,15975452360722967052326),(1227,113945981437170503245029414),(1228,1387141674270367764),(1230,206716307021865),(1232,576527279736995913),(1233,911162558709727164256689332265),(1234,76169005104744785628373046),(1235,1062977070777794597),(1236,1135006623040782390),(1238,27716837426),(1239,450588),(1240,8892375597402300121224),(1241,30076339287856706781700808189430431765),(1242,66527433572425),(1243,68627885883747758648836575351703576597),(1244,11363487112520941248532),(1246,13209201877794769248297),(1248,138547123183737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac203ac0c300e9 0x566298863108e2 0x20f428e81bb12c2 0x33c26486490f66) (w 0x27400380a3017a 0x18fa0adc0850052 0x4ac1e7821f0496 0x121c158412b83d2)) (q (w 0x20f405e815b0a3e 0x19c404284c90c92 0x27400380a30a62 0x56205ec0cf0052) (w 0x5f406c40cf920e 0x4cc4d68579064e 0x86413d82750b6e 0x26dc4658373043a))) (q (q (w 0x19542ba85b30c92 0x149c264864b0fbe 0x36600380a3013a 0x1ac08b81550615) (w 0x16dc17e8301064e 0x159426486550aea 0x28c003809d0a5a 0xdcc3a9898280d7)) (q (w 0x192c3ef80d900d6 0x132432487b306fe 0x28c003809d0882 0x1c0e6813080d7) (w 0x19542ba80a3013a 0x1a405e89b500d6 0x19243d9837f00a6 0x32a06cc0290992)))) (q (q (q (w 0x7a4379821f0492 0x229c08b88e30172 0x149c1b885b7064e 0x260c1b940cb800e) (w 0x1ac06c87530196 0x28c04e8007136a 0x19542af85750b36 0x1a4220864b0fbe)) (q (w 0x19243d9837f00a6 0x1ae05e80290992 0x1672039c2d500e5 0x87c0cd84a50176) (w 0x5641af81a3034a 0xac408b85310bb6 0x3c407f883d000e 0xf143c988890876))) (q (q (w 0x15d42cd81170562 0x149c41e86550a96 0x1f7c307844100e6 0x1c04e80a30c96) (w 0xdfc029806906e2 0xa426486490f66 0xb6c03582c3010a 0x132432487b306fe)) (q (w 0x15e40e383d28177 0x87410d80f10282 0x1d40cd80650226 0x2fc491833b0686) (w 0xdcc49480c50186 0x152c2ba82170176 0x1ac03985270caa 0xdfc02980690882))))) (q (q (q (q (w 0x1f7c30786490f66 0x27405184c90c96 0xd4a032c0070052 0x10ec24285790256) (w 0x33c15889070392 0x166c16d8527107a 0xdfc042806b0caa 0x28c26486490f66)) (q (w 0x1940038029013a 0x314479805e80cb 0x16cc03283731252 0x1ac05e852d0caa) (w 0x21402980690882 0x183c32487b306fe 0x28c264864b0fbe 0x1960038029013a))) (q (q (w 0x17c0e689b30cf5 0x19542ba8973011a 0x1a4032802b06e6 0x19243d9837f00a6) (w 0x132432587df010a 0x26143ab40298052 0x1d5a029c75b0ea2 0xe7202fc74f02d2)) (q (w 0x14c42fe80f31262 0x26c04f830d0b06 0x1963c286c10756 0x117c25f829311b1) (w 0x255c27786f50e86 0x194034c04109c2 0x952032c3970746 0x1b2c327868b01ae)))) (q (q (q (w 0x230a032c00700ca 0x16cc032406b83ca 0xc8c4bc86550b22 0x192c3ef837906ee) (w 0x1a436040658992 0x95c0a188d480e7 0x1e9403ac4530ffe 0xaec03287ab0f1e)) (q (w 0x16441bb8379072e 0x132432587df0caa 0x21603486a080cb 0x2ee04783a3072e) (w 0x80434f80ed02d1 0x230c18681e5057a 0x27c14f85310a5a 0xaec045809101ae))) (q (q (w 0xe9c1d5808f0d46 0xaf416c8576817b 0x21341288800817f 0x3940c684ad119a) (w 0x114c210816907ba 0x30e02084e10c76 0xf8c24e83c3131d 0xbbc0dc80ed06aa)) (q (w 0xf401d8137026a 0x114c003837d0fde 0x95c061869f017a 0x20f41d180070c76) (w 0xaec270808b0122 0x23c35086a7011e 0x105205dc0bb06e6 0xaf405ec30d013e)))))) (q (q (q (q (q (w 0x1aaa065c3ab074e 0x16cc05d80cf811e 0x1f7c32a85910aea 0x194c2e486490c96) (w 0x1ab401480650992 0x1960148065011e 0x98431385bd03fd 0x824487844f11f2)) (q (w 0xddc32089791372 0xe9c05e40bb81ea 0xb0c34780bd8756 0x37206bc08f000e) (w 0x240406b860f0fbe 0x1324325860f01ea 0x36601d813481af 0x2ec06bc0d7019d))) (q (q (w 0x164432587df0c1e 0x1c01484c90caa 0x36601e80d881bb 0xa82032c0dd00c9) (w 0xe74130886900d6 0x16142c185330bfa 0x1e4403a879880d7 0xaec191806b0f0a)) (q (w 0xddc1bc89b9072e 0x376047868e80d7 0x23c07fc3ad0d1d 0xea428c806b0257) (w 0x1f7c0328029074a 0x19542d985910c96 0x1e1a035c0070992 0x22c298830d121e)))) (q (q (q (w 0x2ec48080d90122 0xe941d4806b01ea 0x15d4014800700ca 0x183c3ef86550b22) (w 0x1d42032c4c90c96 0x1ae15d875b00ea 0x1e8c3c480690f49 0xde41cb806b0177)) (q (w 0x1ae41f83a306ee 0x1ac098c3ad0d71 0x24d4293862480d7 0x81448782c503ce) (w 0x35c07a837706f2 0x19403580f501b2 0x1f7c30780290aea 0x132432a85910c96))) (q (q (w 0x1d340b84065800e 0xddc1bc89790646 0x14740e7829711f6 0xc74192849280d7) (w 0x32c0a0c85501af 0x50e1d38091052e 0x5560b883290989 0xa5c1d3814306e6)) (q (w 0xe240aa4143811e 0x50c06e4155852e 0x23ec03581cf000e 0x1f7c01480070a3a) (w 0x132432886390c96 0x27c298406580ca 0x82410180f303ce 0x1f243ae406b861a))))) (q (q (q (q (w 0xeac03582570eb6 0x1ae41918397000e 0x50e0fc863e80d7 0xddc1bc897900d5) (w 0x1644014883f0ea6 0x132432587df0caa 0x124177406b80ca 0x3bc132820882b3)) (q (w 0xa4032813082b7 0x79c298406580d6 0x814162815d00d7 0x3d41bb83790c82) (w 0x79c1d587ee82bb 0xde4102815d058a 0x7ea0aec0f5000e 0x2f43f7416983ca))) (q (q (w 0x22c04889010586 0x192c3ef860f02ba 0x3d406c80070b22 0x2f626486550aea) (w 0xdcc48783890739 0x23c20a8601017a 0x19407a80d902ba 0x16442ba8029000e)) (q (w 0x192c30787df0caa 0x27429040658992 0x2f6191839d0bf2 0xc34089834507e9) (w 0x2bc298800505ae 0x35441e825d013a 0x25e40518649135a 0xde419181e30406)))) (q (q (q (w 0x3bc32587df06ee 0x132432a85910fee 0xddc1bc8979017a 0x164406a864b0fbe) (w 0x2f626480a30caa 0x166c03380ef0181 0x14b432489ad0aea 0x28c05e808b0a4e)) (q (w 0x164406a800703c6 0x11c2033c4c90caa 0x45c4a183f50346 0xc1417f84cb05ae) (w 0x18c40f189ad107a 0x45c41e83f48183 0x18241d7833f068a 0x14441f0878e8227))) (q (q (w 0xa44379820101da 0xfd4139846308ce 0xf0c08b8943086a 0x18fc23f82e305ae) (w 0xbfc1c780c10996 0x20f41d18113060a 0x22c00785a5082a 0x78c4d680a10576)) (q (w 0x250c27e83f48183 0x3040c1815d822e 0x306003883d0142 0x44e20a80a10225) (w 0xe24089837d02b9 0x130403380c106e6 0x1f7c2a585750b36 0x2f4324883d0c96))))))) (q (q (q (q (q (q (w 0x19542c880d50052 0x1c03284c90146 0x17e02f875080cf 0x194033883d1379) (w 0x132432a85750c92 0x154c1d580a480cb 0x1c20a800f061a 0xbb2007c08b0122)) (q (w 0xfd2033c2d90092 0x1fc29840bd822e 0x1cd42d1875c80ff 0x31c1ce40c18e3e) (w 0x90c00385830bfa 0xc01381eb049a 0x1c2c2830d00fe 0xc8c4bc86550abe))) (q (q (w 0x192c3ef837706f2 0x20f4253890b0992 0x3562b2879a80ff 0xb1c19f833d02b1) (w 0x36406a85bb0b0a 0xc8c03f80090002 0x17241bb837912f2 0x192c32985750fbe)) (q (w 0xa400384c90caa 0x22cc277400980ca 0x1bbc3ff845304da 0x23ec3a9407f845e) (w 0xddc1cb807f0f22 0x192c32887df0c72 0x1e7206ac7990e7e 0x1322089c7910ba6)))) (q (q (q (w 0x194394878501aa 0x354004897c81ab 0x230c44a89168013 0x4d409c8115038a) (w 0x14c40168025004e 0x5c430183af0136 0xc8c2c28581061a 0x1d040e78154804f)) (q (w 0x1c356895500e6 0x22ca039c3970746 0x255c3808749045e 0x147403480d58dfe) (w 0x35405d41598eaa 0x5644d180bb80d2 0xeac35a86cb0d82 0x1c013833d068a))) (q (q (w 0x2182013c3970746 0x23540b584e501ca 0x1c9c3df84f709de 0x39445940d58082) (w 0x114c37f895711aa 0x8bc36381598576 0x5620b6c6b7072e 0x5b43604159845e)) (q (w 0x35615d839701aa 0x5b628c81cd0771 0x352001c0030149 0x35601483ad00ca) (w 0xba420c81810271 0x73c23289a3091a 0x4e406a868a8273 0x153c0b6800310aa))))) (q (q (q (q (w 0x14642c2858102e2 0x1c01383ad0752 0x19542af857500ca 0x18e40048649135a) (w 0xc8c01489790ca2 0x192c3ef837706f2 0x16ec2b240278992 0xf41778903058e)) (q (w 0x419f833d0076 0x12401e890281ab 0x3542c288550aca 0x7b439a40018002) (w 0x4d408880c10e3e 0x26c298802d004a 0x1d5a01ec007075e 0x1ad439a875102b2))) (q (q (w 0x90403180c68093 0x128c280828f02ae 0x240c1f7811500fa 0x1e7c17482e506ba) (w 0x215402484650a2e 0x2d441e855f0a62 0x169c2b286510c72 0xeb42be85410b0a)) (q (w 0x5c42c08603007a 0x17241918001061a 0xe5c0038649135a 0x1f7c1bc897906ee) (w 0x194c32a85750c96 0xeb42a780030992 0xc342c08603007a 0x26b42e483230002)))) (q (q (q (w 0x25e41bb80070c92 0x15d432587df06f2 0x1b2c26486530caa 0xc34301803d075a) (w 0xc8c00080270b02 0x1f7c1bc897906ee 0x26b432985c90c96 0x19542ba86490012)) (q (w 0x1c01480650992 0xc8c00080270f2e 0x17241bb837912f2 0x194c2ba87df135a) (w 0x132432a864b0c92 0x240328029000e 0x2613988ca8007 0x12fc0e7851d11b2))) (q (q (w 0xe8c399871d0d76 0x27c4914027872e 0x1260b8803d8112 0x1e42031c0850d59) (w 0x1e1439f807d80fe 0x1c031839b0092 0xeac1c483970746 0x1241cd815480ff)) (q (w 0x1fc47d81cf0a3a 0x18e401383890756 0x12600384c90ca2 0x190a03fc0bb0d81) (w 0x14740398085818a 0x12403f88fb039e 0x194431c83a3004e 0x2302013c3970992)))))) (q (q (q (q (q (w 0x7b442b887d01ca 0x1cc43a387ab12fe 0x3449b40498082 0x1aec396839f0742) (w 0x1062039c0410e66 0xa84246831d030a 0x1cc0e7851d1346 0x143c285827308c6)) (q (w 0x1ccc38e84e1097e 0xeac00088ec8177 0x44c39f40c1874e 0x1e22062c0410dde) (w 0x1f4a06ac0690df6 0x1e94089c7830bc2 0x22406082bd01aa 0x314015800700c6))) (q (q (w 0x18e1d180870092 0x30601580790181 0x1ab434c88ff0d4d 0x174c06186e681ab) (w 0x67209cc0410df6 0x7b409c86f5045e 0x30c3a141398082 0x30e09c873d0e76)) (q (w 0x23a409cc34f092d 0x114c210836d11ba 0x1e3c3d28783073e 0x30418d82bd0186) (w 0xe8c00380c500c6 0x18e15d80870092 0x73c28e80d70181 0xe9c05d806311f6)))) (q (q (q (w 0x16cc1d180070756 0x194c2e486550aea 0x9c1b986510c72 0x192c3ef80870092) (w 0xc642e940638992 0x12fc42686c708e6 0x1c3f740bb8082 0x2ec35b40c18056)) (q (w 0x12435a807f0742 0x36406040bb810e 0x1d24117885701da 0xe7c05d40c3810e) (w 0x1fc06a80890186 0x1fe04380490d6a 0x138425f80090a1d 0x22431080c08013))) (q (q (w 0x147436680090d32 0xdcc031807f039e 0x19542ba83a3004e 0x124264864b0fbe) (w 0x21c0248267010e 0x1e406040098082 0x50400382bd0002 0x552013c973000e)) (q (w 0x73c0138373010a 0x18e1d686b4804f 0x3b406c407f8012 0x1ec4a98857010b) (w 0x1c0af89ad045e 0x5b433a407b810e 0x1a3c044852d0177 0x8bc10980ed01b2))))) (q (q (q (q (w 0x19542ba8087000e 0xf72060c1ed0992 0xac06040c38966 0x19241d6802b00f6) (w 0x1adc26486550aea 0x224491407b875a 0x3b406c868f0183 0x7b4043822f0426)) (q (w 0xdcc32a8575000e 0x356264864b0fbe 0xe5c06a807d0f09 0x132432587df06e6) (w 0xea41d6807b0d6e 0x9a03dc07f0012 0x1c28c807b11f6 0x192c3ef86550aea))) (q (q (w 0x194431c86530b92 0xea41d283ad0992 0x253c06c40278012 0xeb401386b880f7) (w 0x241d686cb0012 0xe00180650052 0x2f2004c0a10d69 0x5ea013c33f068a)) (q (w 0x1f0400a878511f6 0x192441e8865004e 0x5203ec6510c72 0x9e0038753004e) (w 0x14c401680250269 0xc3408b807f813a 0x1b0c1d480070002 0x19542ba807d004e)))) (q (q (q (w 0x194c2e48649107a 0xde4191839712f2 0x132432587df06ee 0x28436580070142) (w 0x9e17188108003 0x144203ec45f0219 0xfcc23184a7121a 0xe8c41e8117017a)) (q (w 0x192432a859b0052 0xa41be86cd0992 0x1a3a05ec0030142 0x228c05e40d5811a) (w 0x1040b940d78006 0x506020847c821b 0x21420aac0410525 0x10446341578082))) (q (q (w 0x57e02088c082b3 0x62009c0410025 0x10400d40198082 0x5b602086de8037) (w 0x15ca0b9c0410ba5 0x10427341798082 0x60602084b682f7 0x14520c1c0410565)) (q (w 0x10438541858082 0x10602088e0830f 0x2e205ec1290179 0x149c471812f11fa) (w 0x3b402f40b9800e 0xc9405c88ef0266 0x1b0c186831d057a 0x35c05086510c72)))))))) (q (q (q (q (q (q (q (w 0xaec05e83a9074a 0x14842b1890300fe 0x166c04e80070146 0x194000802b022e) (w 0x132432a85750052 0x30202fc1290006 0xdcc48e80930d86 0x45c04e80a300be)) (q (w 0x405080bd0752 0x15d400380650052 0x132432587df0caa 0x24f2000c1290006) (w 0x1e43f7400383d2 0x43ad405f800e 0x76009801c8003 0x609480d70001))) (q (q (w 0x174403fc1670a4d 0x2f645581848127 0x192c3ef807906ed 0xe9c04940d78992) (w 0x35c00386b90756 0x401482c50586 0xdcc2648649107a 0x35e264864b0fbe)) (q (w 0xca097c1170ec9 0x1cd43ae822f02b2 0xe5c38f86dd0eb6 0x19400083c901ae) (w 0x61601481310252 0x1e4a0c8c0c106f1 0x24fc0b386cf027e 0x183c3ef8007078a)))) (q (q (q (w 0x2674324883d0c96 0x35c1c481850002 0x59c29840d78052 0xe9c18686ab0112) (w 0x1c01486cb0756 0xb141bb8649107a 0x192c3ef83730586 0xdba0c2c0010992)) (q (w 0xf04277836d06ce 0x2a0cbc4e10fb2 0x66e3a481ed045e 0x676009801b0c59) (w 0x84410980e502b1 0x66c35b81ed045e 0x1fa0cdc6bf0706 0x192441e86990112))) (q (q (w 0xeac2e882c506ee 0x192c3ef83730586 0xa41d380010992 0x3940bc407f800e) (w 0x7b4117887d0426 0x21c01483a300fe 0x132432587df06ee 0x84c042852680ff)) (q (w 0x1ab40f6822f0112 0xe9c2e8807f0e92 0xa4003819b0756 0x182c32a85750792) (w 0xb0c1628377010e 0x132432587df06e6 0x91a03fc1850002 0x24a042c35506da))))) (q (q (q (q (w 0xeac1d386970112 0x1c032807f0d6a 0xddc324883d0052 0x1f7c1b982c3058a) (w 0x409484c90c96 0x24e1d686b680ff 0x2a0c2c02900fe 0x149c044869f0fea)) (q (w 0x8bc10980ed01b2 0x15d41e4818503da 0xea42e882c50caa 0x1c1d283730586) (w 0x182c1bb808700fe 0x4264864b0fbe 0x1fc1d686b50052 0x1fe09480650052))) (q (q (w 0x1c35581670181 0x1324324883d0002 0x149a06cc0290756 0x59c2e881858136) (w 0x3641bc82c50586 0x400386cb0756 0x192441e864b0fbe 0xa403f83890992)) (q (w 0x21c41c1819681b3 0x13bc22483c507a6 0xf241d1874909c2 0xd143e24167872e) (w 0xe6c00a4197867e 0x66e1c480070d1e 0x1f640bc80e70b45 0x3020d0c22f03da)))) (q (q (q (w 0x15d4003808700f6 0x61203dc4c90caa 0x25404b85ff0072 0x17442f087830016) (w 0x1ec1bc82c5057e 0x66c0d086ad0736 0x59c0f6822f032e 0x41e4800701b2)) (q (w 0x20f4325860f0fbe 0xe5c1c484c90c92 0x1ee01483a300fe 0x36630787df128d) (w 0x2161c180850781 0x164c03380c1112d 0x3640b880850e4a 0x12fc1d5884d08c6))) (q (q (w 0x1cc438e87330d6a 0xe8c003806500f6 0x192c3ef80010792 0x194431c86530b92) (w 0xe241cb80d70992 0x1ee094802900fe 0xde404389810d31 0x5c448782c301da)) (q (w 0x2ea042c60f0fbe 0x1c042839b0b0a 0xe24264864b0002 0xa41d483ad00fe) (w 0xeb435a80d700f6 0x4a4014806500f6 0x1fe00d85f680f7 0x192441e812f0051)))))) (q (q (q (q (q (w 0x1ee264800100f6 0x18e447d82b10189 0x13243248651107a 0x401483a30ea6) (w 0x4a403287290876 0x1b0a000c07b0f32 0x1ec0008065875a 0xcf417540018052)) (q (w 0x28c20a4029867e 0x17421789b080f7 0xe0c02e80ac810b 0x26c407083c08177) (w 0x227a062c42f06da 0x7206bc1070846 0x84a00ec01b0032 0xf9206cc0e901ca))) (q (q (w 0x386211810308ae 0x175a097c6390919 0xf520b3c0130036 0x564018419b878a) (w 0x12c40f788388347 0x1b740d1896a834b 0x8420ddc0010e0e 0x6ea0dfc1a3034a)) (q (w 0x20fc38f41bb810e 0x1d6c3ae849b0376 0x1f7c41f83768377 0x6ec2aa84c90c96) (w 0x10a444f41bb8002 0x71e3c68781020e 0x1b2a0e4c0a10029 0xe9c36541d18756)))) (q (q (q (w 0x1cdc3a381d10392 0xaec04381c683a3 0x1f7c1b982bd0586 0x192c00081d10e32) (w 0x1c620e3c6370986 0x71e00081c70472 0x1fe009801900fd 0x8e406b80bb0a25)) (q (w 0xddc1b980870576 0x1c64264864b0fbe 0x6ec00081c711a2 0x247c0bb82a0838f) (w 0x97c2bd41d18402 0x33c39841d584b2 0x132432587df06ee 0x23420e3c1c7019f))) (q (q (w 0x2ec0438637018a 0x1c64289838300ba 0x38a0f4c22f0002 0x38e10b89a50222) (w 0xe0c0f7c05d0ee9 0xb4c16b878103f3 0x192c26188d101c6 0xdcc2ee87df107a)) (q (w 0x6ec1d183c903d2 0x38e0e380010e32 0x38c3c6890502a1 0x33c0008719038e) (w 0x108c22983e4819f 0x71e0f085cc81c7 0x1acc1d583a70391 0x7a600380010e0a))))) (q (q (q (q (w 0x7ee11c80bb10e1 0x1324324883d032d 0x69400586be832f 0x8e404383c90fca) (w 0x86e05d86be8433 0x7241d382190d99 0xe8c04381fb032e 0xb0c0f48007019e)) (q (w 0x2120cbc3c9057e 0x65c24d40858706 0x84c0768194832f 0xe0c0624195834a) (w 0x65c4c48372818b 0x41c0d28212832f 0x55c090814e8393 0x15c3a1863b0846))) (q (q (w 0x18dc316851d002e 0x7c40e48087012e 0x205c39e84e1020e 0x7dc00087490e0a) (w 0x7a60008812802f 0x1b0210cc2390391 0x8640df82570f5a 0x1b320dfc23901b2)) (q (w 0x7a40df821f8142 0x1b020dfc0870746 0x86610c81e98142 0x8643c780d7119d) (w 0xaec0df88130472 0x1f7c1bb8373010e 0x65c00b84c90c96 0x33c0dd83a30002)))) (q (q (q (w 0x138425f80bc802f 0x5e43ef875e817b 0x1b4438d84c90c96 0x5e611781ed0002) (w 0x203a0cbc0d90345 0x5cc02b8043036e 0xadc25c80eb0572 0x25442681a1073e)) (q (w 0x8bc0f684bf032e 0x2a021c179020a 0xdcc30588a10bc2 0x2ec45041738f1e) (w 0x5cc2f1861107ae 0x544076878f078a 0x5ce0f6822f0426 0x5c0bc8043120a))) (q (q (w 0x1a6200bc0cf0746 0xddc38e8179811e 0x5c264864b0fbe 0x6fe04789ae836f) (w 0x6fc00b8009036d 0x192c3ef8377036e 0x23c35641b78992 0x1bda120c7330433)) (q (w 0x164c39283730bbe 0x10bc4b742438792 0x55422d81d90486 0x1c0c36a80730e5a) (w 0x90e23184bf0002 0x206434a80bb0d3d 0x1c10b868f0196 0xddc1b9808f010e))))))) (q (q (q (q (q (q (w 0x90c264864b0fbe 0x12fc000884d11b2 0xe8c0678017036e 0x223c0f584de8197) (w 0xc7420c83cb04b6 0x74c248848d054a 0x1c34b867b0112 0x19542d986490c6e)) (q (w 0x1f7c1b986510c72 0x32c28e84c30c96 0x85c35a83a70756 0x5d4139884d08c6) (w 0x12fc0dd88d902aa 0x5c36a83a3019e 0x20d433941eb836e 0x23c46c82730487))) (q (q (w 0x32c28e863703d6 0x33c0dd83a3097e 0x8641bb40cb836e 0x1ccc264864b0fbe) (w 0x55a00bc0170196 0xc406c887d017a 0x20d403740bd83da 0x1f141fa86c1043a)) (q (w 0x1ae42648649107a 0x5419f83450cea 0xe5c35b868f0736 0x1be39b80170712) (w 0x32e0838429029d 0x52400c81a90691 0xf041ca81210662 0x2a410680810c5a)))) (q (q (q (w 0x20604a8097014e 0x27c1e280c11051 0x84c39e81fb01da 0x1c141d587370392) (w 0x5c0d286990002 0x20e425780810746 0x1f24277826b02ae 0x205c36c874709c2)) (q (w 0xe5c1d180010e0a 0x1bc050806f002e 0x20609185a280df 0x33e00081a10e31) (w 0x1220d2c1590f91 0x2042fb41b7842e 0x7b40db8095012e 0x5c1cb81a1019e))) (q (q (w 0x1dd2037c06f0746 0x1bc00440cf8706 0x143c14a817a8343 0x6ee25f81b789c2) (w 0x1c7425f81b70e61 0xe8c03786d50342 0x432037c017072e 0x5340d0c1d703b2)) (q (w 0x274293414d885e 0x1ec1028379005a 0x19542c880a303c6 0x1f0a03dc64b0fbe) (w 0x1c8c0f281770502 0x164443482090c86 0x98404784c30caa 0x182420a837882ef))))) (q (q (q (q (w 0xe2400a83af0646 0x180403d85fa8393 0x1f7c05181c903fe 0x1b740dd407b8c96) (w 0x12fc0db86aa8377 0x1aa0dbc6990d26 0x3c1bc82030582 0x1c1d5830d013e)) (q (w 0xe5c1d181b6801f 0x6ec39a406b802e 0x5c1cb83a30eb6 0x1c541c187d2836f) (w 0x5dc007851d0e1a 0xe8c00086b30756 0x19542c88261000e 0x6ee264864b0fbe))) (q (q (w 0x56003890b0029 0x31602e80c50175 0x19f434086870466 0x1f0c140829f0382) (w 0x147442a83c901f2 0x541d58177001e 0x129c0f2802d0376 0x1f7c41e88690412)) (q (w 0x192c32485b30b22 0x9843b484c90caa 0xe241cb83a3036e 0xe6c037808f000e) (w 0x1ea00ac01700d6 0x85c39b80170142 0x1ae03780150992 0x158c31f83cf01f9)))) (q (q (q (w 0x27429885210baa 0xde4016825d04ca 0x1ac04787f70406 0x192c32485910fbe) (w 0x28c0f187370caa 0x1bc00a82170992 0x5600b83890002 0x612035c10710e9)) (q (w 0x1be04f87730582 0x1b201ec7730079 0xbd402283630366 0xf14065878e80db) (w 0x203403682d3081a 0x2542ff80390246 0x17843c1805d0176 0x20f41bc82bb00de))) (q (q (w 0x8cc32586490fbe 0x1b343a480010e36 0x228441b819880df 0xf1423880c50f06) (w 0x255c0ab878f0326 0x233c37f804109e6 0xf403784c30a3a 0x1d7438083970746)) (q (w 0x438d8233020a 0xe241d585d10e92 0x1b34447862f0ad6 0x5c3d586ad0736) (w 0x233a01ec0150ee6 0x9840bb800f0226 0x1b3435683ab0736 0x1dcc1c483970746)))))) (q (q (q (q (q (w 0x192c3ef86550b22 0x1d7401e87330992 0x7ba007c017002a 0x5e2f0878305a6) (w 0x3e00a821f001d 0x142a00ac0010e0d 0xf615a834d069e 0x18fa03dc155030d)) (q (w 0x31629883cf01a2 0x55c0d084750939 0x13bc278832f04d6 0x312065c4e108b2) (w 0xde410282030dae 0x54c0c684f6818b 0x34621781d908b6 0x1f7c0a880bb1105))) (q (q (w 0x130c31b864b010e 0x8a443e82528227 0x17d20bbc1ed097e 0x48c0bb8095012e) (w 0x5439a81ed0b46 0x5de38f80010aaa 0xddc0c2c2210bb9 0x5de4b28176830f)) (q (w 0x3a407388410db1 0x1d0c06b887081cf 0x65c28940d78576 0x175a06bc0d702a2) (w 0xec41d080950032 0x1f6443e86570766 0x1c640f6815f0086 0x10e07380010e0a)))) (q (q (q (w 0x57a074c2d70e75 0x3a40cbc1ed10fa 0x130c32487b306fe 0x5b40ce41b381ce) (w 0x68c0de416d8762 0x17743d9837f01d2 0x6cc28e80d706e6 0x440b80e70176)) (q (w 0x1d0c0fc80e88367 0x24cc2fb41b785a6 0x57c11381230c0e 0xdfc0db84bf03da) (w 0x18dc2ee851d0f66 0x21c04a809706ee 0x205c07380430366 0xb5c35f40438002))) (q (q (w 0x21c35982390176 0x1f7c3d9837706fe 0x284264864b0c92 0x3c0bb80010086) (w 0x6ce40888528087 0x1cc28e84c30c92 0x1ce39287310c16 0x12fc03981b30bb9)) (q (w 0xdfc169877480e7 0x177428e87b30e5a 0xe0c04383770c6e 0x1c74039805d0176) (w 0x240008703102e 0x10e00781770086 0x1b4438281a50e31 0x48c2fb40738002))))) (q (q (q (q (w 0x187c2f8837e834b 0x6541d9816c8367 0x255c2f5873d0c1e 0x6dc3a1837f0196) (w 0x1cc0d184e101ae 0x1ecc074837e81af 0x35c28e84c30c92 0x1cc05d80490346)) (q (w 0x5dc02180e7072e 0x1260008817001e 0x35e3a381a51351 0x11428e82d31325) (w 0x5240eb81ab0e86 0x55c31680570242 0x35c3e48159041a 0x39c0248095012e))) (q (q (w 0xe5c000881700e6 0x11600781770086 0xe6416a85770321 0x1a3c35f80498736) (w 0x1ce11c80070176 0x1a3c35f8399017d 0xaec003808501af 0xbd4214876e81cf)) (q (w 0x35c02e838305ee 0x21c1bc82bb01ce 0x13843ec84ef00e6 0xdfc16986b311a6) (w 0x27405187df0f66 0x132432586490142 0x1c0008045042e 0x1160218397001e)))) (q (q (q (w 0x1ef2039c05d01a1 0xbd41dd836305c2 0xe0c04383790576 0x124392805d0176) (w 0x1ecc1bf82d30d2e 0x130c32586490fbe 0x58c003872d0a3a 0x1b5438e807b02ca)) (q (w 0x34600088170e06 0x1c9440881b30c09 0x12d4113811100e6 0x34423f845b0d76) (w 0x12fc03d809f0136 0x1c0c40b871d0d6a 0x1cc427086d50002 0x5dc0218397008a))) (q (q (w 0x10e0228009001e 0x812022c02d015d 0x202c29381e1005a 0x25d2039c2730456) (w 0x4441f840d186ba 0x39e41f804281af 0xd8c1dd82e11099 0x12041e940e985ea)) (q (w 0x13ba080c3c50202 0x1d4417c845f077e 0x130c08881010fc2 0x20f4308864b044e) (w 0x17742f187df0106 0xaec01a83790132 0x12fc067875701d2 0x1b7403d816309c2))))))))) (q (q (q (q (q (q (q (q (w 0xe0c05d805d05c6 0x1f8c05d8011007a 0x138439a84bf0002 0x226c1cb88788107) (w 0x20c3a7818506ee 0x1cd43ad84e100f6 0x438387e30dba 0x5f406288e48107)) (q (w 0x80c1bb8379005a 0x2742c887df0fee 0x28c32a864b0c92 0x39c04181e30992) (w 0x10c0fb800f0002 0x72c1154083800e 0x1a7a04cc6430546 0x33e40c80bb05ae))) (q (q (w 0x26645d81d50131 0x21c00080cf0d29 0xdfc04789af011e 0x3c26486490f66) (w 0x70403b40cf8086 0x15419d83430af6 0x2bc29e85d101f2 0xb4292852d0a4e)) (q (w 0xe6402481e50412 0x19e404d886904c2 0xfc00386b30d2a 0x1561bc83770646) (w 0x1a9c03a80850a71 0x1ec0ba80730486 0x1a6435586930136 0x1c000868f1032)))) (q (q (q (w 0xddc1cb86550b22 0x192c3ef83790576 0x21434040738992 0xa7c28e81c10d0e) (w 0x3e42bd822b0546 0xb42968527015e 0x794104867f017e 0x21a4130839903ce)) (q (w 0x1c000805500e6 0x19542a585910b66 0xde415d8377007e 0x156264864b0fbe) (w 0x672039c01902cd 0x1541bf40758032 0x33c00786490f66 0x15602180830992))) (q (q (w 0x314016825f11c9 0x78c04e87f70406 0x33c1bb837900aa 0x1f7c3d9837f007e) (w 0x195432586490b22 0x10c00380830992 0x23b2021c00f0002 0x10c3ae4055858a)) (q (w 0x20e021821e80ef 0x1c6c3a4808702e5 0x2fe02180830002 0x2ec3d988c90f05) (w 0x2fc1b883d70c1a 0x84c3c780ed078a 0x20c3a481ed02a2 0x1c6c11c800f010e))))) (q (q (q (q (w 0x5a05fc0010086 0x233c3d9837f05ae 0x3c1bb86370bba 0x2fc000871b00ee) (w 0x1bc26140178086 0x16142e888cf0ad6 0xdfc16982db03f2 0x2ec04b80bf0ee6)) (q (w 0x1ab41cd83990f06 0x438d823900ee 0x5c021800f0106 0xaec04288ce802f) (w 0x1f7c32483790986 0x1e0c00b85eb0f66 0x2fc03b80010e36 0x38c46740178086))) (q (q (w 0x192408384c31066 0x1f343d982bb1142 0x5c17182d706fe 0x10c38d800f017e) (w 0x1d3200bc0770002 0x233c356868d03a6 0x438d81f90f4a 0x19243d9837f05a6)) (q (w 0x1dc00b87330992 0xb5c0218783001e 0x132432487b306fe 0x14c406f400f801e) (w 0x5e04680890182 0xaec436810701c5 0x1be098800e8087 0x1de09080570291)))) (q (q (q (w 0xdfc3a780490225 0x1f7c3d980bb0e6a 0x1924050809b013e 0x12600384c30c96) (w 0x10e15d80850085 0xb5c1e2888106fd 0x544109875101da 0x2ec39a874f03da)) (q (w 0x145c3ab80430142 0x3c34d86b90092 0xb4c036886c8093 0x1ac40681230576) (w 0x1ecc39a837906fe 0x192c32480a10fbe 0x7e417340838986 0x1d5c02187cd05a6))) (q (q (w 0x196a021c0830a2e 0x4840a481a91056 0x1ae4021820d02ae 0x25c05480a70bea) (w 0x1d6c0248087012a 0x42aa8015001e 0x5638f86dd00de 0xb041bc802105d9)) (q (w 0x126160892e8087 0x400783ad0d65 0x95c3b886b280df 0x205c38281ed0422) (w 0x14141f689968107 0x1ecc1bf80b504fe 0x3c28c84c30c92 0xa8c13188728113)))))) (q (q (q (q (q (w 0xc8c35982850a0a 0x18dc1bc86950732 0x244c0448083010e 0x16cc000870900de) (w 0x2d432587df0caa 0x5428c84c30c92 0xec176406f801e 0xee32985c905b2)) (q (w 0xec041c2390435 0x130c1b8868f0182 0xea41d680150a32 0xee003806f001e) (w 0x1b02018c1570061 0x23615f86b702a2 0xec1b9806f075a 0x1464261864b0fbe))) (q (q (w 0xeb4041800f002a 0x20a01dc06f001e 0x1f7c01d8379011a 0x5428c84c30c96) (w 0xee037800f075a 0x2360ab81a90291 0x1ac02b880d0246 0x1ac436086bd020e)) (q (w 0x25c04a82390d96 0x1eec141811c814f 0x103423284a307ea 0xe4071874305ae) (w 0x21c43a3862d020e 0x417182bf014e 0x25432480b5107a 0x21c1bc82bb012e)))) (q (q (q (w 0x1464261864b0fbe 0xc2413184508073 0x74c16982a50ffa 0x19d4363827300da) (w 0x174042880d0246 0x146435f87e50d7a 0xe435b806d8472 0x16142b5862702e2)) (q (w 0x18dc1bc82bb0646 0xec0438095012e 0x192c3ef86550b66 0x194431c8649107a) (w 0xeb400a85190986 0x1bc00783a9074a 0x1f7c0214039800e 0xee32985c90c96))) (q (q (w 0xec1bc80171011 0x27432587df0092 0x5400785190986 0x2ec3bb40178146) (w 0xec30b82148077 0x3041b982c30087 0x3542988809061a 0x29e05180070472)) (q (w 0xc3429882c50085 0x29c31b83790646 0xeb432587df0b66 0x9fc04e806f0472) (w 0x28c28c84c30caa 0xe400a837d002e 0x3c1d283a9000e 0x1b1c41a86748087))))) (q (q (q (q (w 0xde415d86bf010a 0xdf400b8043010e 0xea4003803904fe 0x192c3ef83ad074a) (w 0x3c00a85190986 0x14644d0401780de 0xe600a8017001e 0xfc15780d50fdd)) (q (w 0x130c32487b306fe 0x10e007851900f2 0xec0a880bb0e75 0xac1db403b8472) (w 0xec367830d0a62 0x128c26c85050682 0x1f7c021888d050a 0x1bc05a864b0c1e))) (q (q (w 0x1ecc1bf803f055e 0x1e401c84c30c92 0x3c00a8519002e 0x26c298892a8057) (w 0xec1628083050a 0xfc15780b50a32 0xde419187b306fe 0x192c3ef802b0c6e)) (q (w 0x146400b84c30c92 0xe4037800f002a 0x188c16d857c8057 0xe6435b82af00da) (w 0x20f432a85b30d1e 0x130c32886390c92 0x1a1a01dc00f0a32 0x72c169868103f2)))) (q (q (q (w 0x257c4398263054a 0xa1426c85050fae 0x19542d9803b111a 0xdfc15780b51226) (w 0x146426186490f66 0xde419182bb001e 0x21c04a80970c6e 0x192c3ef80390056)) (q (w 0x1464261801700de 0x5c2015c00f002a 0xe616d889309b2 0x5400b80890055) (w 0x5c031800e802f 0xdfc00b80268057 0xac26186490f66 0x9e00780150a32))) (q (q (w 0x205c01380bb0e49 0xde404380010e06 0x1464261864b0fbe 0x9e00b8015001e) (w 0x438180870175 0x213c1aa879e8077 0x1cb444e82f50dc6 0x17439081f90706)) (q (w 0xb6c01d86370646 0x18e405a883d102e 0x204415d82d30ca2 0x130c32487b306fe) (w 0x1c7400780150a32 0x9c00b80010e06 0x5600b80090056 0x1d8a00bc5190d71))))))) (q (q (q (q (q (q (w 0x3c1d6801501ba 0x2cc0bf80c6804f 0x8240f381e501fa 0x19542c8855f10d2) (w 0x428c82610986 0x15641b883ad002a 0xc8c18685670b06 0xab400783a9074a)) (q (w 0x5c435c82bf0582 0xab41d283230752 0xa82015c00f075a 0x14cc42f803b91e2) (w 0x794016885501f2 0x2d44348209094a 0x195432485b30b22 0x1ae428b82610986))) (q (q (w 0xac35f80850d8e 0xdc4191858502e2 0xea41d283ad002a 0x9c15682bb001e) (w 0x5c06e8636804f 0x3c1d68015004e 0x9e235848c802f 0x1aca015c32302e1)) (q (w 0x3c00083ad002e 0x16cc04c8672802f 0x149c34d84c30caa 0x24401f805f0a5a) (w 0xde41bf808b011e 0x192c32487df0f66 0x1c00b80150986 0xb5c3da837e8087)))) (q (q (q (w 0x146441f801480bf 0x1d5a036c00f0086 0xb5c037c74f03f2 0x1b43e6807985a6) (w 0x3c02185190a2e 0xb5c3e64043802e 0x20e28c873480db 0xab439c82610cfd)) (q (w 0x2940f383068113 0x14cc16d852f0b0a 0x1f5c142867f04be 0x2d419182ad0112) (w 0x2663d9837f007e 0xbdc3ab86e30fc1 0x1d3c1bd805d03f2 0xdfc169809905ae))) (q (q (w 0x16443d9883d016a 0x426186550c92 0xaec00b8015001e 0x1e204cc2330086) (w 0x30a03cc5170a32 0x2964ab842308a6 0x14644e087571136 0x29e15d82e30a2e)) (q (w 0x29c3a780850ead 0x1e41bf85eb0fbe 0x3c04c85190a2e 0xdc415d8397002e) (w 0x5c4d040798086 0x29e0c7810c8133 0x26428b80a50e85 0xe5c00782e310e2))))) (q (q (q (q (w 0x1e43a380430576 0x4742b485d08133 0x13c1e28399027a 0x1cf416d803912be) (w 0xb4c01f82f70852 0x1ecc41e80b506fe 0x1d0c28b84c30c92 0x3c0008383010a)) (q (w 0xc8c15682bb002e 0x26439d805d0086 0x88434f404380f2 0x5c26186490176) (w 0xddc04780870466 0x1e600a80431312 0x23c03c85190d35 0x10c007898906ee))) (q (q (w 0x5e431b4079802a 0x20c00a804300f2 0x1a52021c00f00f2 0x22434a40798ed2) (w 0x164400a800f00f2 0x1ecc1bf803f0caa 0x400b84c90c92 0x402187070086)) (q (w 0x1e60478694807f 0x1f7c00a803f06ee 0x402184c90c96 0xc8c01688ec807f) (w 0x27406e8379040a 0x28c0f183a50752 0x1f7c2c882170e6e 0x132432a80a10c96)))) (q (q (q (w 0x10e01f8015001e 0x24aa041c0dd06f1 0x14c429385790516 0x8140cf802d02fa) (w 0x20c1b883230cfe 0x78c021837f013a 0x164410b87370146 0x2d43d9864b0fbe)) (q (w 0x132432a80a10c92 0x10e01f8015001e 0x1f7c02181bf06ed 0x5401f84c90c96) (w 0x20e06e83768087 0xc8c01683cf0b6d 0x26d2044c379040a 0x46c42e4017802e))) (q (q (w 0xc29384fb0af2 0x224016817d0b9a 0x3741bc82050406 0x1f7c10b873703c6) (w 0x164432580a3002e 0x10c32a859b0142 0x2742648649001e 0x284041803f002a)) (q (w 0xfc264864b0fbe 0x20f40cc4003802a 0x10f421d84c30c92 0x5628c8752801f) (w 0x13fa00bc0a10d85 0x130c32480b500ca 0x54001843b087e 0x10ec06b40158006)))))) (q (q (q (q (q (w 0x192441e8227087a 0x10e00184c3007f 0x14743cc89330f21 0x8bc021815f0ea6) (w 0x1bbc39f84bf03da 0xc00a879d0e52 0x1a8a00ac003002e 0x5e0018015011e)) (q (w 0xf02007c00f0005 0xe0c3c8848b06aa 0xe8c21d8439010a 0x1c4426186510c72) (w 0x18dc1bc83970576 0x192c3ef8001002e 0xc00787790986 0x10c25f879c801f))) (q (q (w 0x2d421d800f09fe 0x78c39f81e10c92 0x10fc261864b0b9a 0x20740018015087a) (w 0x130c32585cd03c6 0x4001843d087e 0x26b4324400f802a 0xfa00bc1e30992)) (q (w 0x132425f864b038e 0x10f421f85190f3a 0x5400b873f001e 0x207400187530006) (w 0x40018015002e 0x1b5443b86f88003 0xe04269400381ca 0x1c4397400f8862)))) (q (q (q (w 0xeb403886c8802b 0xe043e540178002 0x1ea405e87a6807f 0x10e03880870002) (w 0x10a032c0870531 0x400a40438746 0x1e9a00ac0170086 0xef41e982251232)) (q (w 0x17c4056860f0cda 0x17c1bf80470bd6 0x2ec3bf82d7057e 0x43c583c503da) (w 0x5e043801502a2 0x21c25e84f90531 0x1f6c1844017802e 0x109c408872706fe))) (q (q (w 0x3c376872d0db6 0x5c39784bd002a 0x57c3d440158002 0x5e04381ed10fa) (w 0x12f443e815f00c9 0x21c00081ed002e 0x44ae872e802f 0x5400b80438e66)) (q (w 0xe00080870006 0x2ec3bf894f11d5 0x40a8878b03da 0x5e106808c802b) (w 0x1dfc15d8085066d 0x3b41e288eb1052 0x5c03588750f16 0x203409182270f4e))))) (q (q (q (q (w 0x25c04a876d00ae 0x17e00086f903da 0xe6c16180610199 0xc02f801480c3) (w 0x254040876c802b 0x1c400a405f812e 0x8440ab8270802b 0x1874336804e80cb)) (q (w 0x225a027c5ef0be2 0xc22040c7270dca 0x1c9c44b80838bbe 0x1cb439284271022) (w 0x12f4376800f0db6 0x54000872f0086 0x7b402f40038006 0x41c214814a801f))) (q (q (w 0x1dfc0358157023e 0x5637c87a70f16 0xc11a822d0e5d 0xb0c0b840038002) (w 0x75c23b849c8087 0x1b2202fc15709da 0x2663a2808d8142 0xf7a054c0030002)) (q (w 0xbe2059c4530846 0x14d408640bd8852 0xd3418883b4817f 0x7e41b683c105a2) (w 0xe8416840c1810a 0xb42060c0850182 0x2fa062c0850196 0x69c0ab82ab1116)))) (q (q (q (w 0x10a405fc14f02a6 0x1352063c10700ba 0xc46940cb885a 0x84c2588676819b) (w 0xb5c0418378819f 0x20e39d88710e86 0xc4419883b50781 0x35637884ef061e)) (q (w 0x35e16b83090d8d 0x37604180a10d7e 0x22841e282d7081d 0x184406e87830f4a) (w 0x17742f1883d0b8e 0x12ac06a839706ee 0xe144ae80cb0cee 0x18f206ec0cf010e))) (q (q (w 0x1a0c06882a50b66 0x9fc23280770372 0x1e243a8825702ae 0x32c33b83370f1e) (w 0x1764375838512ba 0x1cf40678095012e 0x261a03bc0dd0eee 0xbb430580290042)) (q (w 0x1ecc2e485e506fe 0x274051860d0c26 0xf1416b88eb07ae 0x249c1eb4021857e) (w 0x13540a380ac8053 0x32c19b40cf870a 0x19dc067820d070a 0x334054800300ee)))))))) (q (q (q (q (w 0x41c41780be8007 0x15c15c885a80ef 0x41c0f8807700b6 0x3340548003084e) (w 0x22e2001c0a9007e 0xd435740a983a6 0x12c410983e107be 0x109c083882d095a)) (q (w 0x2fe4138372806b 0xdca066c0030e61 0x164c18483970bbe 0x109c39680d50e4e) (w 0x135406584ab0e66 0x20441c2867712ba 0x1cbc06680cf807e 0xdca001c0010006))) (q (q (w 0x4a43f3402f805e 0xde2001c0030002 0x19b44484025804a 0xdfc2f785f10c3a) (w 0x33616d83a908da 0x8b437c800f0345 0x248c0248970801f 0x21404d809f0efe)) (q (w 0x11643c582d1078a 0x22cc27789570892 0x3343d086ff0d92 0xe6400787a90a36) (w 0x1e9c08286a90eb2 0x8b400086f9072e 0xf1415f802881a3 0x544109878b01da)))) (q (w 0x1f3a06ec22d03da 0x1ac1d6878b057e 0x48c02b80170d92 0x21c04a876d101a) (w 0x41437c82d701ba 0xbc001045a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,991336),(1,92917323333684),(2,262463237744594295481530728452),(3,67),(4,12080046132),(5,68916741616798397803937940),(6,1148557009711145167),(7,77078356169927231970549880),(8,12080816263),(9,119860593524869),(10,614073876825574464719038480456),(11,5132063703298392895777135135522889),(12,119860593524871),(13,119860593524883),(14,981897982156111924),(16,262474724126381700586859298852),(18,186918318972933),(19,911162559226249511320072618031),(20,3837377684776195489828),(21,32039965719552235154194460),(23,881516076001036457593285656644),(24,76471310414203474404458644),(25,76472970796818191319736488),(26,9187509982985536839849),(27,112163609419941),(28,519972726879272356978646127402216506015772),(29,7748672788910392995461534075813935),(30,1148555360443359366),(31,136902688047273),(32,76473819184913245789298850),(33,262473817136945652227300147228),(34,6896266875012635721200460038815750),(36,262470492037462823644113813510),(37,33249297417062336535273510),(39,103670111970456603439382566),(41,1148538858775543872),(42,2150185509078721687470102641000454),(47,5132046383623634482143119891832994),(48,3726589113047932108817),(49,98964570103860),(50,57732997103667068974416020),(51,12101532526851450544135),(52,77078356084380282144030774),(54,51681946009620),(55,891805642468687936),(56,2039991),(57,981897982156013608),(58,981897982156128310),(59,76473118411300978417803400),(60,92362533830677),(61,9408668240540165546146),(62,76473302878739515617616004),(63,138553096519884),(64,8412525985680146612244),(65,594280135008217920256306757652),(66,132504641634473),(68,462835196298502858943218677380258864447494),(70,16643981367),(73,100064081731638),(76,16644489336),(82,9335137994716076343465),(83,1067455377946484898),(84,4685981937218273665041),(87,841829452516177347846678298628),(89,9335137994716478775460),(90,3383679),(91,118760477753477),(92,421971238626510478211339006128324262019076),(93,110513268007060),(94,69218973103236599478821000),(95,3984965149814424305732),(96,628950013407421387947845689476),(97,1130533264413204676),(98,5172640919437247612927709612884100),(99,76473007604735746594119842),(101,1121528812863422633),(102,69825968332862),(103,9335173998771399106612),(104,41209779998475236412629388570202226750),(106,76776124724062113167540440),(107,13208949690512374833182),(108,101167217795220),(109,20737392660),(112,1085493417432424617),(113,9335137994714465509540),(116,42374274424412960168908853934296514696),(124,11363649248705133256724),(127,8523603996),(130,100617462030469),(133,1031424932129947781),(134,102266259734690),(135,76473671809121789301661864),(146,16712007864),(147,487301963811341286000979146616945768546308),(149,69825364140053),(151,128453091209504457738747952),(156,8892393620597372477639),(159,13134550210374361489413),(160,105015844151461),(161,15237560097918792671269),(166,596747854320938922644857962632),(170,1148522920622260386),(171,1139514621721690274),(172,77078355904215403845820578),(173,11363433064927097757716),(174,7261870199318887070955812499660841),(175,9408668240540769550498),(176,1751958533056086060),(180,3300654586387531112788223635154066083208544260),(181,12685050031),(183,8412562077158187901096),(184,32039965719552235623956508),(189,9335178522162974015650),(192,9408979019151762096290),(193,981897982156251301),(195,51683221118996),(203,9408668240540769468564),(204,1612349146718289993),(205,1603340847951945764),(208,1085469776657326242),(215,135252212621487),(216,1139542110049312935),(223,3691421717),(232,29233467235619820632305282683280144284232951414790),(238,2292182188181463838263381710028846),(239,1661888742619365449),(244,15301640247),(248,125906229469331),(249,9076653871010986516646),(250,421967748591707827500592728362994609733636),(252,132504641650857),(268,139646432878613),(271,17046683703),(273,136904768561336),(288,139650057355285),(308,262470491963666838497532100612),(318,886464204214995786619224137798),(332,9372053976120137523348),(346,13826056326),(347,14631461010),(348,124804368744580),(357,3837377681476385538089),(358,112163609419908),(359,13208440776057900425257),(360,125358017388676),(368,131957436039342),(385,71335183677961894102401192),(388,1612358493171130438),(390,15053020595190753755202),(395,4722938507100114632774),(406,71335183677961894706446504),(410,139101979844796),(419,1860056472676327497),(442,229254348963860),(483,1868003),(493,76473745600617077198487733),(524,32946918338680239438708780),(537,9187559540726332858536),(546,4722938507100114632777),(552,1639370194458083372),(560,139654017376430),(577,14093889002892771729467),(596,886454532365473789395949920292),(604,9408979012556504359090),(644,1080983771162443888),(648,140203706269886),(656,1751936540138848260),(657,3481897),(659,1787965337157812228),(660,10957937992465178337321),(662,1823994134176776196),(664,1842008532686258180),(665,14905541226988472623148),(667,97021019899522999416127536),(671,51177427936563469212387987540404125700),(680,70124671235665804878184584),(685,36875632109016305906196500),(686,2793757),(687,3547421),(696,11843278096073809510436),(698,3547433),(700,1783483730447679532),(706,14942340130748496445506),(708,11400556238304780255240),(709,19647332235247981995261972),(712,3547445),(713,1026930678283411508),(715,3137847),(717,3547447),(724,9335097462319832539309),(727,10921215642752396894246),(729,3547457),(734,3318109),(735,3456788386828252150479121295447848218536230916),(738,38690312209609749105352712),(739,3481929),(741,2150158270166358740993775751208999),(742,229256362475570),(743,38690312250155892734410802),(754,3514709),(756,945894393560867997993488883774),(758,3449175),(760,3514711),(763,138548264091780),(770,196819359965222),(773,186923755470921),(775,3416421),(776,3481957),(781,316951037510582239310199111718),(782,3481959),(793,124524082295756912652320816),(796,3481969),(797,1139548160853319868),(800,881506399244266231986032812052),(806,576527277119471664),(812,51177427936563469212387987541813526534),(814,16711589952),(815,68915560935102388437680265),(816,1117012568181407864),(817,2596462900193605457090606491222064),(818,76473450452714098211061929),(827,16712122552),(846,138550881624118),(850,1842008533558673412),(873,109962438058089),(875,11363649242107861958661),(880,9335178530949804883988),(882,187473511129126),(884,626472924403049034315885772984),(888,9335178533160573698252),(891,1612349146718314569),(923,1491011),(924,4686017966014822866973),(933,8560118013149324804231),(950,1116972980930379896),(954,8892303531561723437192),(983,1080963974248079414),(984,107901352276055761768742960),(985,3383639),(987,3383607),(988,28318010464902690997973752619012672195767316824068),(995,14563606600),(996,140204712886460),(998,51681744683028),(1000,11400664334043095466032),(1002,101716973256744),(1006,2548021),(1007,3416405),(1009,101709120978984),(1011,101712879058984),(1012,140204713017532),(1014,38690312209621295118663728),(1016,136905372541112),(1018,14563213340),(1020,9335137996364538290345),(1021,9335137994715271078064),(1023,1139543212245614780),(1025,136903694680247),(1026,1544795152307732550),(1027,1639371844329504805),(1028,2435217944298347732996),(1029,1148522370933645490),(1030,855785096552456327),(1033,11274739752),(1037,3416373),(1039,101716167950390),(1040,2793781),(1041,1535756613347213332),(1042,306275014788022292),(1044,3837377684774584614932),(1045,855785096552505513),(1047,1044936279962443912),(1048,139100838273117),(1053,70376864907284),(1054,3383655),(1057,9150665995397530320961),(1058,140204444418232),(1059,136901613240372),(1060,11437553318590417354790),(1062,1148557009711120606),(1063,1720445434923434075),(1066,2150183033198643116711202311913476),(1068,3837251568591855321096),(1073,12544848947193273139292),(1076,1387144422915194909),(1077,11437553318590417379366),(1079,1148557009711120574),(1080,1026930678417629238),(1085,89464680070542517336350758),(1086,828761849185280148),(1090,115759370103550851404333104),(1091,136905708339401),(1096,945894393560854487196217425982),(1100,186923755315220),(1102,1080962875139153972),(1104,1144039663100477509),(1106,16107044919),(1108,16107618416),(1110,9408978989464948195503),(1111,38387564160299237917556784),(1112,9335178533160036696237),(1113,76473819184913246393303202),(1115,262463237744544753136515039236),(1116,4685981937218273804319),(1118,131945757810729),(1119,855785096552521903),(1122,27984953364),(1124,22952001609),(1126,77078097884006443725979810),(1127,1144046255405473857),(1129,2064566),(1130,9335115476717939490980),(1132,1148557009710989502),(1133,8560194574893215719588),(1135,13577380161132121882672),(1141,468429891482976276),(1147,1747458235386396716),(1152,1603340298196131876),(1162,3300664114626700120080608254662740416550551556),(1172,1603340298196131908),(1173,67798375982450341819159346552366448702),(1181,136904768684201),(1184,1139543212245352635),(1185,1396149973036736553),(1186,1878059875465732164),(1188,9408965514404019552462),(1189,140204444549336),(1190,1396151622304153647),(1192,136904567234744),(1195,1139548160853319900),(1196,16711614647),(1197,8892375604549595537584),(1198,17114800312),(1199,14093889002892973293630),(1201,1121531563320582328),(1202,524343),(1204,1148557009912316094),(1206,55530236444692),(1208,3984965149814424109076),(1211,1603343596999450660),(1213,306277763567206420),(1218,1148557009375502556),(1221,13134550210372281212969),(1222,4501446939737518915604),(1226,15975452360722967052326),(1228,1387141674270367764),(1233,911162558709727164256689332265),(1235,1062977070777794597),(1240,8892375597402300121224),(1244,11363487112520941248532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1dfc3e383c90181 0x146c3d08017002a 0x41400787590f52 0x1d1411680d10f4e) (w 0x32a007c0070002 0x25643a18017870a 0x346038874880d7 0x8ec4ae40dd8a36)) (q (w 0x1cd411d895881bf 0x8ec03580df01ba 0x20ac04a803081bf 0x20343d381050eda) (w 0x1be4007822d04e6 0xc00080df0e8a 0xc61b2805e801f 0x17e41e84810ded))) (q (q (w 0xae206fc0010119 0x1dc059805b00ae 0x15e08381f10846 0x3a02dc2d70efd) (w 0xb241f2407781be 0x5c3d140df88aa 0x8ec09240e78a36 0x4064ae87a481fb)) (q (w 0x8ec073895d0f55 0x1dc11d801681cf 0x177441e80d6820b 0x1e241cb860b0142) (w 0x1354255842701aa 0xfc1c286770efa 0x1dc073823b020a 0xc28d84f9001e)))) (q (q (q (w 0x2fc02f85dc801f 0xf1406a83970c16 0x1e3c45087830956 0x10c44ae83850cee) (w 0x8ec08080fd084e 0xd611d803480bf 0x39c007810500bd 0x1dc32e800300ee)) (q (w 0x1cba007c7310007 0x4a43f38001019e 0xe001800f0002 0x252a007c2df0031) (w 0xe8400e405f8702 0x7f41eb401d873e 0x1f7c30785cd06f2 0x35e07d882480ef))) (q (q (w 0x3ec29f82830075 0x179c2c8820901f2 0xde446285ad0cce 0x39e00087a68077) (w 0x1772013c1c3004d 0x3f61bc88290286 0x1aa2082c08f0d41 0x12b41f04111811e)) (q (w 0x46e25188048227 0x5a08ec3b10cc1 0x9cc14f4017847e 0x48611f8958823f) (w 0xfa073c0e711a6 0xb741344123847e 0x1ee401182ec8263 0x97c12c859b0b8e))))) (q (q (q (q (w 0xde44bd85e70bc6 0x1112011c1e3104a 0x8c02483a509b2 0xb5c06680a3013a) (w 0x984054413d84fe 0x1b24054c6a90d12 0x50e00087a10006 0x51e16982bb0f99)) (q (w 0x814057802d06f1 0xa82016c81b0fbe 0x10c1bb41498a6e 0x206c3ef886906f2) (w 0x15616180548087 0xea06bc2c501ad 0x15425384a501fa 0x112c013403b83ce))) (q (q (w 0x14c4293830d0af2 0x97c12c85910dae 0x1541bc897b0bce 0xde40158376804f) (w 0x10c31a80268057 0x14cc2e740278076 0xafc1bb80f90112 0xee1bc82c50a5a)) (q (w 0x81a02ac39702f5 0x1982044c829094e 0x44207cc39f0742 0x208404440fd8002) (w 0x14c416280fb06f2 0xeac04f809b061a 0x1b241308061074e 0x43b586a90d12)))) (q (q (q (w 0x4001875901fa 0x50e042814281fb 0x52e00081110005 0x24aa036c2bf00d9) (w 0xb4c29881f91086 0x2d4044837f01f6 0x179c2ee85910f66 0x1ea43b5800306f2)) (q (w 0xaec0a1414f8002 0x1a241308061029e 0xa1404f809b0d52 0xc036877f0d92) (w 0x52c07e80010f52 0x2c41cc80c88287 0x22407d837f0262 0x17742c8855f0f66))) (q (q (w 0x1dac00183790bce 0x4401e40898002 0x17405d808501d2 0xaec15f877f0f8e) (w 0x98434480610112 0x1b240b1809b0d52 0x7dc11984bf00f6 0x407e86f90006)) (q (w 0x39c0a184e10296 0x1d12030c0010132 0x1843ac40898142 0x15741bb40618002) (w 0x98406983970192 0x58c35486c902f6 0x138425f807b11b2 0x1b22058c3a30df2)))))) (q (q (q (q (q (w 0x2c43d480c9875a 0x43a2881f0222 0x40738003011a 0x255c25980b28163) (w 0x34c081804081a7 0x22ba020c45309de 0x1aa4344826103a6 0x16c1bf40e98f42)) (q (w 0x17741a787b303f2 0x23c1b28377092e 0xe7c1d086a90cc2 0x108c2298041072e) (w 0x1b2437c828501d2 0x17405e40418002 0xdfc16b877f0f8e 0x1ecc426834b069e))) (q (q (w 0xddc33085dd0766 0x23c1cb839f0742 0x1ec22f86a909de 0x1043d484e1097e) (w 0x437c8745103e 0x23c06d88688083 0x10202dc3970d52 0x1e2c00180b1011a)) (q (w 0x1d6400080e700c2 0xdac0c140418002 0x199405284e306ca 0x822030c95701a6) (w 0x206c3ef88c5008a 0x13ba022c2a90b5a 0x2c622e82c90186 0x49205ec0170e85)))) (q (q (q (w 0x4ac00140e9847e 0x32e065877c81f7 0xbac1b9835902e1 0x2f207ec5dd0b82) (w 0xc0208121037e 0xc5c08d837e817b 0x3ec08dc46505ae 0x1a7a05ec0bd0a36)) (q (w 0x23c02080bd0246 0xd6c02840bd8006 0x14ec18682ed05d6 0x10c29085310b86) (w 0x1c024802301ae 0x1f1c065402383c6 0x2741be802280a3 0x4a41d483a50146))) (q (q (w 0x21aa065c0bd0006 0x19b42e6850707d2 0x17ac2f884d90b36 0x3341bf80230be6) (w 0x32c051809d05ae 0x1ac0f1827f00a2 0x4a4000823f0246 0x8e05e80410006)) (q (w 0x1cf2028c1230e75 0xe1426a84270106 0xb8c23f823f00e2 0x1ae01180bd0082) (w 0x1f1c02882351005 0x14603580410002 0x8c28d80cb0235 0x199c2f4406b80a2))))) (q (q (q (q (w 0xdf4013802d0c32 0xea41d280a3013a 0x78c011851b017a 0x85c39b827f0006) (w 0x10a013c06b00a2 0x1f7c016803b09b2 0x33433786670b22 0x9c051809d12be)) (q (w 0x78c011851b017a 0x85c39b827f0006 0xba011c06b00a2 0x1f7c307807709ae) (w 0x12ec11f8676804f 0x170c30c827c8077 0xafc1e28971004e 0xe7c1d08074804f))) (q (q (w 0x1e3c10c80268087 0x13543c1842705ae 0xe1411f81230202 0x104073803b002e) (w 0x1bd2001c0030046 0x1afa00bc0e50166 0x20f425440238142 0x14a410285870077)) (q (w 0x16fa028c1e301ea 0x5741bf406b81e6 0x1de3db87b3107a 0x92041c82306ed) (w 0x4d42c780b90bca 0xa1c03582050266 0xb42ca856f1286 0x14408b81e3000e)))) (q (q (q (w 0x3d44754025813a 0xe1c25e873a80a3 0x1d0a035c4d5099e 0x1cf205cc73d083e) (w 0x1cd205ec73b084a 0xea065c96500e2 0xf5430a860d0aea 0xee0f183c501ea)) (q (w 0x1384286835111b1 0x3963e384d081af 0xb8c39385930595 0x3ee253882881cf) (w 0x1902080c2ad0091 0x179c2f185910c22 0x48e2c882088243 0x61a092c425110d))) (q (q (w 0xafc4b8412b872e 0x1cea0a1c785026b 0xe14266414b8702 0x1cb43f88724829f) (w 0x24406d86d682a3 0x36e04882c501f6 0x1f61ee807d07c1 0x27403e801f015d)) (q (w 0x163c15d85e50146 0x1d0c0f1820312f6 0x20ba00fc3c903ee 0xb203ec6e700ba) (w 0x2be0f1808f013a 0x1664291861d0951 0x9207dc1e301ea 0x12cc43140258146))))))) (q (q (q (q (q (q (w 0x114c3ff863b072e 0xddc418864082a7 0x57640d87df0c1e 0x1fea0b1c3f90f41) (w 0xfec000416586da 0x5b61c982b682cf 0x1420b8c4010f11 0x10043ab4173882e)) (q (w 0x25040d0816482ef 0x1b743ab81670ea2 0x4204874f0e0e 0x420080cb0eb2) (w 0x1d620bcc0cb0eb2 0x5e20bec0cb02ce 0x32c3ac8001080e 0xdb4230849682f3))) (q (q (w 0x5ac23f874f00de 0x5e427c83f708a6 0x1024383817d0ea2 0x5dc06587590002) (w 0x1be06587590002 0x1f8c03d818d0aa1 0x179c2c889990e6a 0x95c34d808f06ee)) (q (w 0x1d44029863b072e 0xfdc36e805d07f6 0x1d3c20487070e3e 0x101c037875d09c2) (w 0x11fc06587590002 0x32c3ac800102ee 0x6c4178814c80a7 0x75c3a784990942)))) (q (q (q (w 0x18ec0ab826b080e 0x41c07183df0966 0x1d4422984090e0e 0x41fb86dd02fa) (w 0x5dc02980cb0eb2 0x14e06587590002 0x12540c0803b0e75 0x1e0c3f4844908b6)) (q (w 0xfdc21586e70eee 0x32e1c0878280df 0x53625e87c70999 0x252a0bbc21f0e91) (w 0x1bc0a68177070a 0x1ccc215805e80df 0x250a02fc06f0e4a 0x482037c27f01f6))) (q (q (w 0x1cea0a6c37707fe 0x1a620bcc77700de 0x53404783ff0076 0x13c42798449072e) (w 0x21a43ee8942829b 0x1cf435081e304fe 0x10ac0a784ab029a 0x17c029807102f2)) (q (w 0x10ac25e888680bf 0xaec05589b0829b 0x13cc2248397017e 0x53c1c084ab09e2) (w 0x10ac1ff83c502a2 0x11fc02f87250e4e 0x2ae1ff819a80bf 0x1b842c684490c22))))) (q (q (q (q (w 0x13420a8c0f50412 0x12f43e3817d846e 0x714291813282ff 0x28c10081f50b1a) (w 0x78c08b80fb0122 0x12ac3ce874902a2 0x1cdc02984cd1296 0x1e3c06583ff01ea)) (q (w 0x1cea065c14f0976 0x32c21581338046 0x1bc34c40cb84ae 0x6060298151011e) (w 0x250c2ca80af0d41 0x60439e827f0146 0x5e4215814f0956 0x14c0bf87370196))) (q (q (w 0x1c9202fc05f04ae 0x2438e40af829a 0x1aa202fc05f015e 0x20c41bb40af84c2) (w 0x163c30885e50156 0x14c05782090b1a 0x2be354808f01ea 0x95c354808f02a1)) (q (w 0x1cbc3d484e1015e 0x156a057c05f0f16 0x26c098839909b2 0x1aa41d6826106fe) (w 0x17ac16282c30d92 0x1dac3ca815d1052 0xf141ff80f500a6 0x7342c540cb8222)))) (q (q (q (w 0x14c36482850d12 0x2bc065825701ea 0x44402f872f0f16 0x18ea02fc05f0e5e) (w 0x114c25584ad065a 0x9d400240af883e 0x166c4a1894d013a 0x20c2f380ef01e6)) (q (w 0x53a002c1e306ee 0x17c057c41f015e 0x12fc00680f88197 0x6241ef414d930a) (w 0x62c0ed414f8606 0x6b40a784b30c76 0x114c0b2836d092e 0x17c065877f0842))) (q (q (w 0x32e409870480bf 0xe04266814f897a 0x17c38b870d0856 0x79c0f2812680bf) (w 0x28434c4179894e 0x5fe04780710d1e 0x14602f841700a2 0x1440c0c1e90e79)) (q (w 0x23dc1e9405180e2 0x2741cd860f0a42 0x181440486190146 0x45c07880f70102) (w 0x1c740738021078a 0x1c9c2c9841700e2 0x11fc02887290e42 0xda010c05f05c6)))))) (q (q (q (q (q (w 0x12cc1ee83df066a 0xde20f84530c76 0x32a010c0af0041 0x86010805180e2) (w 0x662040c11102e5 0xfdc033865908de 0x3b41f183df0576 0x20f42e3815b0412)) (q (w 0x179c2ee85e30b22 0x1aa4047826106ee 0xe5c02d87a9094e 0x18ec3ff87e90966) (w 0x114c029876b0f2a 0x1962033c0810f16 0xb5c09340af9372 0x3bc079883d0816))) (q (q (w 0x79c0f286e10bba 0x16c2758377094e 0x14c3b58795072e 0x19c040878b08a6) (w 0x216402688b680b7 0x129c0f381e507e6 0x23144bd82d70c32 0x23541ef82bb07ee)) (q (w 0x13941378175031a 0x1e5402d89570966 0x2043c584530ed6 0x1aa4047806704ae) (w 0x17c01087170e5e 0x1dcc3ce89148043 0x1124055405b8f4a 0x82412c805b0fd2)))) (q (q (q (w 0x178c308857501ea 0xddc2f385911372 0x16c1ff80da80b7 0x16e07a808303ce) (w 0x7d202fc4bd02f9 0xe1c02f4067889a 0x1aa040c77d0e86 0x17e11b805f0866)) (q (w 0x16c2f382570245 0x123202dc0f506ee 0x17c3a440ab8c6a 0x13843d284110076) (w 0x17e27b84f30892 0x19a037c06f0101 0x3ec08b803b0146 0x54201dc69903c6))) (q (q (w 0x1e9427087c904ae 0x1be037805280cf 0x13dc0ae84490155 0x240409840ab8822) (w 0x18440f38309109e 0x16344c6883d016a 0x54410484d70b0e 0xb1416180ab04ae)) (q (w 0xf142328829055a 0x146c20881cf01ea 0x1c439e40ab80a6 0x39e170886e8197) (w 0x54408b84e101a1 0x8242c6852310f6 0xe5c033805f04ae 0x16e02980f500b6))))) (q (q (q (q (w 0x1e1402980050195 0x5ec073405f8ec2 0x1f24378816b061e 0x138425d805f072e) (w 0x16e02d86eb0f1e 0x113443d898b116d 0x7942ba86110872 0x179c2f1812103ce)) (q (w 0x3d41bb808301b6 0xe5c055405f8822 0x17e029806f00be 0x1e2420280250195) (w 0x8402d805f0f0a 0x16e3d88976804b 0x1a8c03884110075 0x24400386a70d42))) (q (q (w 0x14c0108025011e 0xee0388704804b 0x5a2012c02500a1 0x15b42c3820503ce) (w 0xccc4d386e080bf 0x492033c0b108ba 0x1df43d2806f8976 0xab446285ac8107)) (q (w 0x492022c0450552 0x44a048c749097a 0x163415d85230b5e 0x13cc12b820312f6) (w 0x1408b81e3072e 0x12ec3ce8091080a 0x73c21284cd0956 0x1c4099409180a6)))) (q (q (q (w 0x1c3e380910157 0x20e01280210106 0x12ec26684250d3d 0x23c01287c70d5a) (w 0x1bc38d40838106 0x1be01280830e1a 0x1a62016c02d0b29 0xa0c32c4083897a)) (q (w 0xb2048c2a11372 0x9fc4a180a3013a 0x1c029808103c6 0xe5c3518004805b) (w 0x95c13084f30106 0x14a040c4ab00a6 0x13c1bf4083808a 0x13e202811905ba))) (q (q (w 0x2c640d85ad0551 0x13c04181e70406 0x14c01681cf0a36 0x1c21284cd0102) (w 0x73c022402d8792 0x1adc051809d0a36 0x20401683ad003e 0x109426684ad097a)) (q (w 0x2ac00383c900a6 0x84012806f0f8e 0x1c340a78124803f 0x257a00fc025003e) (w 0x1a6413f89430b2e 0x146c21284cd097a 0x23c35380ff00a6 0x1f1c34f808f0d2a)))))))) (q (q (q (q (q (q (q (w 0x94010801f011e 0xc8420c401f80de 0x211a012c9a3091a 0xe0442280098012) (w 0xb600f87250e66 0x186c33784a71329 0x1c7413f81170a0a 0x1014029851b00e2)) (q (w 0xb444e80630e06 0x7e00f80210e5a 0x342016c5911371 0x1c43a14045843e) (w 0x21a4160817880df 0x1644462861d1372 0x2062f985eb0bde 0x5ec1cb800500dd))) (q (q (w 0xe8c4268969036a 0x102c16b808106fe 0x1bd43c887670d4e 0x1625d84e100a6) (w 0x152037c0d701cd 0x1f7c4a183770db2 0xdfc2f985eb0b36 0x1bc139807105ae)) (q (w 0x1f2202ac4bb09c2 0x15602a816b0256 0x1f24458825104dd 0x98414f408189c2) (w 0x166c03889430d32 0xe5c1bb85e70b66 0x2524139830f0102 0x73c02a83a312d2)))) (q (q (q (w 0x162708053000a 0x12024c04901f9 0x16028804502fe 0x164431c89b90049) (w 0x960e785e70bc6 0x1161d483a50056 0x942d984fd0541 0x15628d81cf0bce)) (q (w 0x10ec21e81df11bd 0x1dc2c388688103 0x1d0c20582d703c6 0x4f404940838d4e) (w 0x73c28d80810236 0x1c400380830836 0x20e002805302e6 0xea41d280a30091))) (q (q (w 0x1a6416b811b00ee 0x106c0e7851b0102 0x22c00380710d4e 0x140298083011e) (w 0x9c09e803a8093 0x1c2438882d70806 0x1402487150a36 0x16024807900a6)) (q (w 0x161420c85330291 0x9c016863c804f 0x18ca013c1cf0922 0xb61ab834708d2) (w 0x14399800912b9 0x46a004c021003e 0x106c004851b00c6 0x7c002872d0e06))))) (q (q (q (q (w 0x47a002c02100a6 0x19842f380d70b66 0xe5c1cf83a106ee 0x5ac0bd806e8013) (w 0x1d1425f800909e6 0x1b2435482610142 0x1e840e7872f0df2 0x138438b80530042)) (q (w 0x444004c0050f52 0x82200fc0050e5e 0x120c2e540498fa2 0x20f405a8309109e) (w 0x113422582c500be 0x12c02d88290232 0x1dac3ca80f5078a 0x1cbc029851b039e))) (q (q (w 0x1e842328717080a 0x12e00f8021000a 0x116029851b0089 0xdfc42782db0049) (w 0x146c2ee87b3016a 0x213a012c465080a 0x188c1ce8451110a 0xa0c29981610b7a)) (q (w 0x45409b405b8a36 0xbd4311804702c2 0xdfc24682d308a2 0xd542ba85ed0c72) (w 0x198c33786690cd6 0xaec191805b12be 0x114012837906ee 0x73c130825f04b2)))) (q (q (q (w 0x119420280530a36 0x2d401c837e80b7 0x161c04840398f66 0xddc19180390b56) (w 0x114027802506f2 0x1014029851b039e 0x3cc42a403988ca 0x2ba02fc0cd0092)) (q (w 0xe6402f82830162 0x941bc83770646 0x73c3b58795009e 0x32420280530a36) (w 0x12c3e3805b0072 0x1cbc38b876b0f2a 0x143d0801f0efe 0x1439781110042))) (q (q (w 0x143c06b811c803f 0x13bc0b5845d02f6 0x9627086f90f92 0x13f42f385b3054d) (w 0xb41d280450056 0x106c0b982610a36 0x1e5408d8053039e 0x7c20d872f0ed6)) (q (w 0x1e84004851b0e2e 0xae0298021000a 0x3bc2d88419025d 0xe60e780490542) (w 0x14cc07785891371 0x161401382e90072 0xe9402a8379057a 0xb401584650236)))))) (q (q (q (q (q (w 0x1e540b980090a36 0x14c0e7872f0ed6 0x1e8438b801f0836 0x444004c021000a) (w 0x42a00fc0050e5e 0x108406f402183da 0xae119874a804f 0x31a00bc0eb002d)) (q (w 0x8e402b402d8472 0x5611680148073 0x1ba2022c43903b9 0x3640324049883e) (w 0x13e201811a8097 0x1bda02ac3830181 0x8f44ae405787fa 0xaec16982f280b7))) (q (q (w 0x18e11e895080bf 0x1264b184ad0091 0x14038805b02ed 0x1be372889880cb) (w 0x1411884bd01c9 0x123413c804480ef 0x2d431c82a1109e 0x17742f183390b66)) (q (w 0x64c1bb80750bce 0x11941cb839f0742 0x95c0ab81cf01ba 0xfdc05e874301aa) (w 0x25443f884ab021e 0x52c423867700d6 0x7dc02986d90e76 0x88a022c73709f2)))) (q (q (q (w 0x1ae002842b047a 0x20f405082cf0d8d 0xe5c0f483770bba 0xe0433b84ab01aa) (w 0x1ac031823d09f2 0x140328077008a 0x18c011804480c7 0x144002806500ee)) (q (w 0xb8c43888588047 0x25b4096806e808b 0x11fc02480b9008a 0x11616b83f705c6) (w 0x146c028c093009d 0xe1426a80450e86 0x7dc029884700e2 0x129c0968848808b))) (q (q (w 0xc34190813507b2 0x2164175804d0a62 0x179c2cd8417057e 0x22642f186110b8e) (w 0x23241d283a905ae 0x184404e80a31252 0x22642ee85e30f66 0xfdc0f48053057e)) (q (w 0x1c11e838509aa 0xdd430c404d808a 0xaec4ab83f3072e 0xb5c20584b30786) (w 0x82c1ef83e5022e 0x12420f8453006e 0xde02282e3009a 0x2294027c51b009d))))) (q (q (q (q (w 0x1ae040879080c7 0x28c035810106f1 0xa842d687df013a 0x1ac28d86c680d7) (w 0x18c1d683a50752 0xfdc12b88bd04fe 0x8f41c284d507b6 0x14c0228037009a)) (q (w 0xdc409803b006f 0x8e00280650046 0xfdc21887790005 0xdc3e3893a806f) (w 0x261201dc02300a6 0x50a021c00d0086 0x109c0018439087a 0x8c01d80e907ee))) (q (q (w 0x100c3bf402380a6 0x7e40a380848077 0x1b43bf8163008b 0xeb43ca80090082) (w 0x13601186c90f52 0xde41cb82bb0149 0x23242f587df06ee 0x241d680450efe)) (q (w 0x1b243d4804d0f16 0x2a43d0404d8046 0x1cbc02687a900a6 0x1ea026c0230d92) (w 0x1dfa031c36d0ff2 0x5343c5806307fa 0x207c3a283f70df2 0xefc01e82f880cb)))) (q (q (q (w 0x1e2c05d8011004a 0xfdc02e838307f2 0x1d1425f881f09c2 0x1e8401d80650f42) (w 0x1b2402680a100ca 0x8c3ca80090082 0xaec06184f48013 0x16417c4025872e)) (q (w 0x25c1bf876d05a6 0x177400587b3012a 0x17c1bc403b86ee 0x16b43d987df06fe) (w 0x1a240e6829f0b56 0xec1cb803304ae 0xe0c1b6800900a6 0xee02280230e2e))) (q (q (w 0x2fc014831b100d 0x188c17a82bb05a2 0x1db4169852100b2 0x25404b837f027e) (w 0x178c00587b30c22 0xddc04d809f0bba 0x1a92005c3c90ed6 0x16b4307809f027e)) (q (w 0x95c34481cd053e 0xe6c1cc8033061a 0xf14066800b072e 0x11438b803b07ee) (w 0x1aa436483ad050a 0x1e541e4822f0706 0x7b43d480530ed6 0x11fc00480230e8a))))))) (q (q (q (q (q (q (w 0x12cc2d4400b86da 0x55c4a0863b021a 0x114c2108497035a 0xdb4005878b02ca) (w 0x2e00480230df2 0x17743d980c91191 0x2c3bf87a91132 0x42445940298046)) (q (w 0xce0f6863b041e 0x11dc24e8141117d 0xb3433083e306ca 0x12b44ab83a1073e) (w 0x9ac13681af1166 0x8bc010803302ae 0x2c014878b08a6 0x8c3a280090df2))) (q (q (w 0xa61fc80408017 0x1ea4005804f0f41 0x1fb201dc77f00a6 0x146c01ec717039e) (w 0x1e5401487a9050a 0x1b2400587a100a6 0x5401e40298046 0x2c3d0851b0052)) (q (w 0x1b243d4828505c6 0x14c01180090e8a 0x8c3d486c9075a 0x1ea406480230076) (w 0x2e011808d0046 0x13d41e3816d0971 0x2541078109031e 0x57c405804b02ae)))) (q (q (q (w 0x7b425f822f035e 0x2401186f90e8a 0x8c046800b09c2 0x1fa40b780a68013) (w 0x8bc4568159041e 0xb41fc878a8017 0x31405b8084802b 0x2e0f6800a8047)) (q (w 0xa604280b700a9 0xdb422981390569 0x8a01dc4290eea 0x65a011c239005a) (w 0x2b201ec6f9045e 0x1344258804b8cbe 0x24043823d070a 0x374028404d800a))) (q (q (w 0x1c43a480b9017a 0xa9a027c38509aa 0x146c0e781170ae2 0x14613f870d0efa) (w 0x22a445e851b0b89 0x28405680470cea 0x5dc0288813010e 0xfdc10980ed009e)) (q (w 0x13544a880490962 0x8f41c2807109a2 0x24043804d0792 0x1402d800500a6) (w 0x1a7c0478724800b 0x1260828726808f 0x1be400f800b0131 0xf14017400b800a))))) (q (q (q (q (w 0x17ac25587df0c1e 0x1d1411788c90532 0xafc36483ad0142 0x1c5c04387c7082e) (w 0x1ea4004801f0f16 0x12a005c0050016 0x2843a2822f03da 0x7c043800b0d92)) (q (w 0x1442005c0050012 0xd94239849d0352 0x1fa407c81570766 0xbe22986f9130a) (w 0x8bc0d681570065 0x5941b68745092e 0x1be43bf80a10842 0xd9424e403388a6))) (q (q (w 0xa7c4ab81b901f2 0x21f410882571166 0x114c37c822f03da 0x19b444884630112) (w 0x17bc2f885b30c3a 0x102c16b88c90be6 0x1ea41d682850066 0x1c5c0048087005e)) (q (w 0x7c00286c90016 0xf4044400b80a6 0x7c3648009010e 0x95c45c402f800a) (w 0x1d1411781ed0422 0x73c01787a90142 0x21c029800b0f42 0x1436487170012)))) (q (q (q (w 0x1a8c0014005803e 0x3a406783f7011e 0x1411f800900a6 0x14c01b80e88017) (w 0x3a4002401f800a 0xafc4a28618805f 0xc21d878500ae 0xd400f802f07ee)) (q (w 0x2c11d8053007e 0x4443974003800a 0x1f52004c0030012 0x2e00480050252) (w 0x1f1c00fc0230051 0xff401c86f90efe 0x1e2c3ca80410016 0xc00480050072))) (q (q (w 0x100c00a877e8017 0x104004800b0f42 0xc37c8795000a 0x10241fd870e8007) (w 0x20ec0128376800b 0x192c3ef800107ee 0x1c52004c003098e 0x2005c4010812)) (q (w 0x1c6a002c003000a 0xe7c03440158812 0x1ca011c5090762 0xe7c1d084730812) (w 0x541b68985092e 0x422983f70da6 0x193200ac0050006 0x146436981650372)))))) (q (q (q (q (q (w 0x192c3ef815304ae 0x1400a8519098e 0xc000805307ee 0x1600180010016) (w 0x2e11983830051 0xa00ac3fb0f1d 0xa60c0802582ce 0x23341d180490089)) (q (w 0x1ddc1b687f902aa 0x12fc1fd86eb080e 0x400a800507ee 0x1cf200ac0290006) (w 0x101c05087770016 0x5427c80250d82 0x2e00280030002 0xaec10480ed01c5))) (q (q (w 0x14004837904ae 0x1f7c32a859108a6 0x2600184c70c96 0x125c0eb846103f1) (w 0x114c3c1836d02ca 0xfdc002800b080e 0x2ca00ac0030002 0x4c00c801b0572)) (q (w 0xe7c1d0800d01da 0x13844c284bf0dc2 0x2c2298005002a 0x1a7c1198062801b) (w 0x101c006808f0482 0x5c001800107ee 0x36002847f0016 0x164425689990085)))) (q (q (q (w 0xddc07685e70166 0x26141cb84e10dc2 0x9622987e904ae 0x7e402e800f0075) (w 0x9404780470fea 0x544c2839f0742 0x14000800d080e 0x11a006c0030016)) (q (w 0x21c20382330176 0x78c05181d0801f 0x19542c885b304fe 0x3c34c8519098e) (w 0x22c3ef815304ae 0x1c004864b011e 0x14c0068519098e 0x4a4001800107ee))) (q (q (w 0x1e00583c9000a 0x18400e834f03f1 0x101c392836d092e 0xfdc0058453000e) (w 0x1e00280030002 0x261fd84070eed 0xfdc375841300f9 0x8e41c1801e8017)) (q (w 0x411c800b0012 0x2600380050006 0x6400d80130571 0xe84259863b0062) (w 0x5c06980b3073e 0x11fc0038009020e 0xfec0b84007800a 0x2600380030002))))) (q (q (q (q (w 0x2ea005c4010e59 0xd8c006c2b50022 0xe0c02e82fb05ee 0x141fb877d0466) (w 0x1c41d82bb080e 0x420080030002 0x1004353400f8006 0x2c007808f0023)) (q (w 0x3e00380030002 0x1fa40c5823311b5 0x35c0aa845f0206 0x138410b80670046) (w 0x101c3be86f5097e 0x41fb80050012 0x1a9a009c0070006 0x14743968013011e))) (q (q (w 0xc029800f119e 0x21a4008400f800e 0x164400587af03c6 0x1c00084c70caa) (w 0x2e0018053001e 0x2c28e800f1151 0x2e003800300a6 0x1f401684010ef9)) (q (w 0x41fb84070472 0x2400380050006 0x162fb80038016 0x682003c36912b5) (w 0x2624f850b09d2 0x1e02003c421000d 0xfec3c6400b880e 0x41c0158004801f)))) (q (q (q (w 0x1e8a002c02103e2 0x4600080030802 0x7e2009c00311a5 0x1c6434e8005001a) (w 0x410b83f70812 0x4c18a80110006 0x3840aa88cc801b 0x24239807f0592)) (q (w 0x7ca004c4bf0dfa 0x6840a2813b02aa 0xb24013800701c2 0x12fc00483b300fe) (w 0x1aaa003c6fd06da 0x1cc4365875b0e72 0xfdc00387ab000a 0x102438c800d0022))) (q (w 0x1600980030002 0x14001800f0001 0x600080030016 0x1e9a002c07111a5) (w 0x180050002 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  intro h11 h28 h42 h43 h44 h51 h58 h59 h62 h76 h80 h112 h122 h128
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u112 (R u80 (R u76 Z810 76) 80) 112)
  have u78 := (R u112 (R u80 (R u76 Z816 76) 80) 112)
  have u72 := (R u112 (R u80 (R u76 Z821 76) 80) 112)
  have u96 := (R u112 (R u80 (R u76 Z822 76) 80) 112)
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
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1310 u28 28) u58 58),(R u51 Z2652 51),Z3749⟩,⟨(R u65 Z437 65),Z1561,Z2861,(R Z3906 u72 72)⟩,⟨Z920,(R u37 Z1876 37),(R Z3233 u59 59),Z4016⟩,⟨(R u21 Z1083 21),(R u112 Z2266 112),Z3557,(R Z4112 u62 62)⟩⟩,⟨⟨(R u1 Z37 1),(R Z1388 u75 75),Z2685,Z3792⟩,⟨(R u43 (R u11 Z531 11) 43),(R Z1628 u28 28),(R Z2911 u128 128),(R Z3953 u78 78)⟩,⟨Z968,(R u37 Z1908 37),Z3317,Z4036⟩,⟨(R u21 Z1143 21),(R u112 Z2369 112),Z3601,Z4162⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1449 21),(R u101 (R u85 Z2736 85) 101),Z3835⟩,⟨Z681,(R u42 Z1727 42),Z3052,(R Z3973 u79 79)⟩,⟨Z1021,(R u37 Z1970 37),Z3372,Z4060⟩,⟨Z1190,(R (R u112 Z2482 112) u128 128),Z3652,Z1190⟩⟩,⟨⟨Z262,Z1512,Z2802,Z3875⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1817 u107 107) u115 115),(R u121 Z3132 121),Z3991⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2033 u48 48),Z3467,Z4087⟩,⟨Z1235,(R Z2591 u122 122),Z3710,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z9 1),(R (R Z1314 u28 28) u58 58),(R u51 Z2656 51),Z3757⟩,⟨(R u42 Z466 42),Z1569,Z2874,(R Z3915 u72 72)⟩,⟨Z927,(R u37 Z1882 37),Z3257,Z4020⟩,⟨(R u85 Z1103 85),(R u37 Z2278 37),Z3564,Z4144⟩⟩,⟨⟨(R u1 Z43 1),(R Z1392 u75 75),Z2689,Z3817⟩,⟨(R u80 (R u76 Z604 76) 80),(R (R Z1632 u16 16) u28 28),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),(R Z3958 u78 78)⟩,⟨Z989,(R u37 Z1913 37),Z3322,Z4044⟩,⟨(R u85 Z1157 85),(R u43 Z2399 43),Z3613,Z4166⟩⟩,⟨⟨Z151,(R u21 Z1461 21),Z2753,Z3858⟩,⟨(R Z694 u16 16),Z1750,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R Z3978 u79 79)⟩,⟨Z1036,(R u101 Z1986 101),Z3390,Z4064⟩,⟨Z1195,Z2541,Z3658,Z1195⟩⟩,⟨⟨(R Z323 u5 5),(R Z1525 u62 62),Z2814,Z3883⟩,⟨(R u85 (R u65 Z873 65) 85),Z1831,(R u121 Z3144 121),Z4001⟩,⟨(R u85 Z1065 85),Z2049,Z3501,Z4096⟩,⟨(R u57 Z1248 57),(R u51 Z2607 51),Z3716,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1337 u122 122),Z2660,Z3780⟩,⟨(R u42 Z479 42),Z1577,Z2884,(R Z3941 u78 78)⟩,⟨Z936,(R u101 Z1891 101),(R Z3261 u128 128),Z4028⟩,⟨(R u85 Z1111 85),(R Z2299 u41 41),Z3570,Z4154⟩⟩,⟨⟨(R u65 Z65 65),Z1424,Z2693,Z3825⟩,⟨Z622,(R u37 (R u1 Z1678 1) 37),(R u121 Z2938 121),(R Z3962 u79 79)⟩,⟨Z1001,(R u101 Z1934 101),Z3327,(R Z4048 u62 62)⟩,⟨(R u85 Z1168 85),(R u112 Z2411 112),Z3617,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z162 u12 12),(R u85 Z1475 85),(R Z2778 u62 62),Z3862⟩,⟨(R u11 Z736 11),(R Z1763 u106 106),(R (R Z3101 u122 122) u128 128),Z3982⟩,⟨Z1040,(R u101 Z1998 101),Z3425,(R Z4071 u96 96)⟩,⟨Z1201,Z2560,Z3665,Z1201⟩⟩,⟨⟨Z372,(R (R Z1550 u78 78) u96 96),Z2830,Z3892⟩,⟨Z896,Z1857,(R (R Z3206 u122 122) u128 128),Z4008⟩,⟨(R u85 Z1073 85),(R u42 Z2135 42),Z3510,(R Z4100 u62 62)⟩,⟨(R u121 Z1271 121),(R (R u51 Z2616 51) u59 59),Z3722,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u11 Z1353 11),Z2664,Z3786⟩,⟨(R (R Z510 u78 78) u106 106),(R (R Z1603 u79 79) u96 96),(R Z2907 u128 128),(R Z3945 u78 78)⟩,⟨(R u51 Z946 51),(R u101 (R Z1904 u69 69) 101),Z3271,(R Z4032 u62 62)⟩,⟨(R u21 Z1133 21),(R u42 Z2336 42),Z3577,(R Z4158 u62 62)⟩⟩,⟨⟨Z88,(R u76 Z1434 76),(R u37 (R u21 Z2710 21) 37),Z3829⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R u101 (R u65 Z1704 65) 101),(R (R u121 Z2945 121) u122 122),(R (R Z3966 u79 79) u96 96)⟩,⟨(R Z1015 u28 28),Z1958,Z3341,Z4052⟩,⟨Z1182,(R u112 (R u80 Z2465 80) 112),Z3635,Z1182⟩⟩,⟨⟨(R u76 Z176 76),Z1501,Z2793,Z3868⟩,⟨(R Z748 u16 16),(R u43 Z1774 43),(R u57 Z3117 57),Z3986⟩,⟨(R u21 Z1048 21),Z2023,Z3446,(R Z4076 u96 96)⟩,⟨Z1221,(R Z2567 u58 58),Z3680,Z1221⟩⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z1557,Z2852,(R Z3900 u72 72)⟩,⟨Z901,Z1869,Z3211,Z4012⟩,⟨(R u21 Z1078 21),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3521,Z4108⟩,⟨Z1293,(R u51 Z2648 51),Z3742,Z1293⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1311 u28 28) u58 58),(R u51 Z2653 51),Z3752⟩,⟨(R u65 Z440 65),Z1562,Z2862,(R Z3910 u72 72)⟩,⟨Z922,(R u37 Z1878 37),(R Z3234 u59 59),Z4017⟩,⟨(R u21 Z1084 21),(R u112 (R u76 Z2267 76) 112),Z3559,Z4113⟩⟩,⟨⟨(R u1 Z38 1),Z1389,Z2686,Z3810⟩,⟨(R u43 (R u11 Z532 11) 43),(R (R Z1629 u16 16) u28 28),(R u57 Z2923 57),(R Z3955 u78 78)⟩,⟨Z970,(R u37 Z1910 37),Z3318,Z4037⟩,⟨(R u21 Z1144 21),Z2382,Z3603,(R Z4163 u62 62)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1452 21),(R u101 (R u85 Z2742 85) 101),Z3837⟩,⟨Z689,(R u42 Z1729 42),(R (R (R Z3073 u44 44) u58 58) u59 59),(R Z3975 u79 79)⟩,⟨Z1022,(R u37 Z1971 37),Z3375,Z4061⟩,⟨Z1191,Z2488,Z3653,Z1191⟩⟩,⟨⟨(R Z270 u5 5),Z1514,Z2806,Z3880⟩,⟨(R u21 (R u1 Z849 1) 21),Z1818,(R u121 Z3137 121),Z3992⟩,⟨(R u85 Z1060 85),(R u112 Z2042 112),Z3488,Z4088⟩,⟨(R u57 Z1239 57),(R Z2592 u122 122),Z3712,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),Z1325,(R u51 Z2657 51),Z3763⟩,⟨(R u42 Z469 42),Z1571,Z2880,(R (R Z3916 u62 62) u72 72)⟩,⟨Z929,(R u37 Z1885 37),(R Z3258 u128 128),Z4021⟩,⟨(R u85 Z1104 85),(R u37 Z2284 37),Z3566,Z4145⟩⟩,⟨⟨(R u1 Z44 1),(R Z1393 u75 75),Z2690,Z3820⟩,⟨(R u80 (R u76 Z608 76) 80),Z1659,(R u121 Z2935 121),(R (R Z3959 u62 62) u78 78)⟩,⟨Z990,(R u37 Z1914 37),Z3323,Z4045⟩,⟨(R u85 Z1158 85),(R u43 Z2400 43),Z3614,(R Z4167 u62 62)⟩⟩,⟨⟨Z154,(R u21 Z1462 21),Z2765,Z3859⟩,⟨(R Z695 u16 16),Z1754,(R (R (R Z3077 u28 28) u44 44) u59 59),(R (R Z3979 u62 62) u79 79)⟩,⟨Z1037,(R u101 Z1987 101),Z3399,(R Z4065 u96 96)⟩,⟨Z1196,Z2547,Z3660,Z1196⟩⟩,⟨⟨(R Z326 u5 5),Z1533,Z2815,Z3884⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1839 u44 44),Z3194,Z4002⟩,⟨(R u85 Z1066 85),(R u112 Z2051 112),Z3505,Z4097⟩,⟨Z1256,(R u51 Z2610 51),Z3718,Z1256⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1338 u122 122),Z2661,Z3782⟩,⟨(R Z480 u12 12),Z1592,Z2885,(R Z3942 u78 78)⟩,⟨Z941,(R u101 Z1892 101),(R Z3262 u128 128),Z4029⟩,⟨Z1129,(R u101 Z2307 101),Z3572,Z4155⟩⟩,⟨⟨(R u65 Z69 65),(R u76 Z1428 76),(R Z2696 u115 115),Z3826⟩,⟨(R Z644 u5 5),(R u101 (R u65 Z1692 65) 101),(R u121 Z2939 121),(R Z3963 u79 79)⟩,⟨(R Z1011 u28 28),(R u101 Z1936 101),Z3328,Z4049⟩,⟨(R u85 Z1169 85),(R u112 Z2416 112),Z3619,(R u85 Z1169 85)⟩⟩,⟨⟨(R Z163 u12 12),(R u85 Z1487 85),Z2790,Z3863⟩,⟨(R u11 Z737 11),Z1765,(R Z3102 u122 122),Z3983⟩,⟨Z1041,(R u101 Z2000 101),Z3427,(R Z4073 u96 96)⟩,⟨Z1202,(R Z2562 u58 58),Z3666,Z1202⟩⟩,⟨⟨(R Z375 u16 16),Z1553,Z2840,(R (R Z3896 u72 72) u78 78)⟩,⟨Z897,Z1865,(R (R Z3207 u122 122) u128 128),Z4009⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3512,Z4101⟩,⟨(R u121 Z1274 121),(R (R u51 Z2618 51) u59 59),Z3724,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u11 Z1355 11),Z2666,Z3787⟩,⟨(R u43 (R u11 Z525 11) 43),Z1608,Z2908,(R (R Z3946 u78 78) u96 96)⟩,⟨(R u51 Z954 51),Z1905,Z3273,Z4033⟩,⟨(R u21 Z1140 21),(R u42 Z2347 42),Z3579,(R Z4159 u62 62)⟩⟩,⟨⟨(R u11 (R u1 Z90 1) 11),Z1435,(R u37 (R u21 Z2716 21) 37),Z3830⟩,⟨Z676,Z1712,(R u121 Z3026 121),(R Z3967 u79 79)⟩,⟨Z1016,(R u37 Z1959 37),Z3351,Z4053⟩,⟨Z1187,(R u112 (R u80 Z2470 80) 112),Z3637,Z1187⟩⟩,⟨⟨(R u76 Z181 76),Z1503,Z2794,Z3870⟩,⟨Z830,(R u51 (R u43 Z1782 43) 51),(R u57 Z3118 57),(R Z3987 u96 96)⟩,⟨(R u21 Z1050 21),Z2024,Z3451,(R (R Z4077 u62 62) u96 96)⟩,⟨(R (R Z1229 u72 72) u96 96),Z2580,Z3696,(R (R Z1229 u72 72) u96 96)⟩⟩,⟨⟨(R u1 Z414 1),Z1558,(R Z2855 u115 115),(R Z3901 u72 72)⟩,⟨Z903,Z1870,Z3215,(R Z4013 u62 62)⟩,⟨(R u21 Z1080 21),(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3524,Z4109⟩,⟨Z1294,(R u51 Z2649 51),Z3745,Z1294⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R (R Z1312 u28 28) u58 58),(R u51 Z2654 51),Z3753⟩,⟨(R Z455 u75 75),Z1563,Z2863,(R Z3913 u72 72)⟩,⟨Z923,(R u37 Z1879 37),(R Z3236 u59 59),Z4018⟩,⟨(R u21 Z1085 21),(R u112 (R u76 Z2268 76) 112),Z3560,Z4142⟩⟩,⟨⟨(R u1 Z39 1),(R Z1390 u75 75),Z2687,Z3813⟩,⟨(R (R u11 Z533 11) u12 12),(R Z1630 u16 16),(R u57 Z2925 57),(R Z3956 u78 78)⟩,⟨Z979,(R u37 Z1911 37),Z3319,Z4038⟩,⟨(R u21 Z1145 21),(R u43 Z2394 43),Z3610,Z4164⟩⟩,⟨⟨(R Z139 u75 75),(R u21 Z1456 21),(R u101 (R u85 Z2745 85) 101),Z3841⟩,⟨Z690,(R u42 Z1732 42),(R (R (R Z3074 u28 28) u58 58) u59 59),(R Z3976 u79 79)⟩,⟨Z1026,(R u37 Z1972 37),Z3385,Z4062⟩,⟨Z1193,(R u57 (R u51 Z2490 51) 57),Z3654,Z1193⟩⟩,⟨⟨(R Z272 u5 5),Z1517,(R u51 Z2811 51),Z3881⟩,⟨(R u85 (R u65 Z862 65) 85),Z1819,(R u121 Z3138 121),Z3993⟩,⟨(R u85 Z1062 85),(R u112 Z2045 112),Z3495,Z4092⟩,⟨(R u57 Z1242 57),(R Z2593 u122 122),Z3713,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1331,Z2658,Z3775⟩,⟨(R u42 Z477 42),Z1573,Z2881,(R Z3917 u72 72)⟩,⟨Z930,(R u37 (R Z1888 u5 5) 37),(R Z3259 u128 128),Z4022⟩,⟨(R u85 Z1107 85),(R u37 Z2285 37),Z3568,(R Z4146 u62 62)⟩⟩,⟨⟨(R u1 Z45 1),Z1422,Z2691,Z3823⟩,⟨(R u76 (R Z615 u75 75) 76),(R u37 (R u1 Z1666 1) 37),(R u121 Z2936 121),(R Z3960 u78 78)⟩,⟨Z992,(R u101 Z1932 101),Z3325,Z4046⟩,⟨(R u85 Z1159 85),(R u43 Z2401 43),Z3615,(R u85 Z1159 85)⟩⟩,⟨⟨Z157,(R u21 Z1464 21),Z2766,Z3860⟩,⟨(R Z697 u16 16),(R Z1760 u106 106),(R (R Z3099 u122 122) u128 128),(R Z3980 u79 79)⟩,⟨Z1038,(R u101 Z1995 101),Z3412,(R Z4066 u96 96)⟩,⟨Z1199,Z2548,Z3661,Z1199⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u79 79),Z1544,(R u51 Z2823 51),Z3885⟩,⟨Z883,(R Z1842 u44 44),Z3204,Z4006⟩,⟨(R u85 Z1068 85),(R u112 Z2054 112),Z3508,Z4098⟩,⟨(R u121 Z1265 121),(R u51 Z2613 51),Z3719,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1340 u122 122),Z2662,Z3783⟩,⟨(R u76 Z488 76),Z1597,Z2886,(R Z3943 u78 78)⟩,⟨(R u51 Z943 51),(R u101 Z1895 101),Z3263,Z4030⟩,⟨(R u21 Z1130 21),Z2325,Z3574,Z4156⟩⟩,⟨⟨(R u65 Z70 65),Z1429,(R Z2698 u115 115),Z3827⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),(R u101 (R u65 Z1698 65) 101),(R u121 Z2941 121),(R Z3964 u79 79)⟩,⟨(R Z1013 u28 28),(R u101 Z1937 101),Z3331,(R Z4050 u96 96)⟩,⟨(R u85 Z1170 85),(R (R Z2434 u79 79) u107 107),Z3620,(R u85 Z1170 85)⟩⟩,⟨⟨(R Z165 u12 12),Z1496,Z2791,Z3864⟩,⟨(R u11 Z741 11),(R u43 Z1770 43),(R (R Z3104 u122 122) u128 128),Z3984⟩,⟨(R u21 Z1044 21),Z2011,Z3428,(R Z4074 u96 96)⟩,⟨Z1206,(R Z2563 u58 58),Z3668,Z1206⟩⟩,⟨⟨(R Z377 u16 16),Z1554,Z2841,(R (R Z3897 u72 72) u79 79)⟩,⟨Z898,Z1866,(R Z3209 u122 122),Z4010⟩,⟨Z1076,(R (R u42 (R Z2139 u41 41) 42) u44 44),Z3515,Z4102⟩,⟨(R u121 Z1277 121),(R (R u51 Z2619 51) u59 59),Z3733,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u11 Z1358 11),Z2667,Z3789⟩,⟨(R u43 (R u11 Z528 11) 43),Z1621,(R Z2909 u128 128),(R Z3947 u78 78)⟩,⟨Z957,(R u37 Z1906 37),Z3282,Z4034⟩,⟨(R u21 Z1141 21),(R (R Z2353 u48 48) u62 62),Z3589,Z4160⟩⟩,⟨⟨(R u11 (R u1 Z102 1) 11),(R u76 Z1436 76),(R u37 (R u21 Z2719 21) 37),Z3832⟩,⟨Z677,(R u42 Z1723 42),(R u121 Z3029 121),(R Z3968 u79 79)⟩,⟨Z1019,(R u37 Z1960 37),Z3352,Z4057⟩,⟨Z1188,(R u112 (R u80 Z2474 80) 112),Z3639,Z1188⟩⟩,⟨⟨(R u76 Z187 76),Z1506,Z2796,Z3871⟩,⟨(R u21 (R u1 Z836 1) 21),(R u51 (R u43 Z1785 43) 51),(R u57 Z3124 57),(R Z3988 u96 96)⟩,⟨(R u21 Z1053 21),Z2030,Z3454,(R Z4078 u96 96)⟩,⟨(R Z1230 u96 96),(R Z2588 u122 122),Z3707,(R Z1230 u96 96)⟩⟩,⟨⟨(R u11 (R u1 Z417 1) 11),Z1559,(R Z2858 u115 115),(R Z3902 u72 72)⟩,⟨Z906,(R u37 Z1873 37),Z3231,(R Z4014 u62 62)⟩,⟨(R u21 Z1081 21),(R u43 (R u11 Z2188 11) 43),Z3528,Z4110⟩,⟨Z1296,(R u51 Z2650 51),Z3746,Z1296⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z1313 u58 58),(R u51 Z2655 51),Z3756⟩,⟨Z459,Z1566,Z2868,(R Z3914 u72 72)⟩,⟨Z924,(R u37 Z1880 37),(R Z3237 u59 59),(R Z4019 u96 96)⟩,⟨Z1102,(R u76 Z2269 76),Z3563,Z4143⟩⟩,⟨⟨(R u1 Z42 1),(R Z1391 u75 75),Z2688,Z3816⟩,⟨(R u80 (R u76 Z602 76) 80),(R (R Z1631 u16 16) u28 28),(R u57 Z2927 57),(R Z3957 u78 78)⟩,⟨(R Z985 u115 115),(R u37 Z1912 37),Z3321,Z4042⟩,⟨(R u85 Z1156 85),(R u43 Z2395 43),Z3611,(R Z4165 u62 62)⟩⟩,⟨⟨Z141,(R u21 Z1458 21),(R u101 (R u85 Z2746 85) 101),Z3854⟩,⟨(R Z692 u16 16),Z1735,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59),(R Z3977 u79 79)⟩,⟨Z1031,Z1983,Z3388,(R Z4063 u62 62)⟩,⟨Z1194,(R Z2537 u115 115),Z3656,Z1194⟩⟩,⟨⟨Z308,(R Z1524 u62 62),(R u51 Z2813 51),Z3882⟩,⟨(R u85 (R u65 Z868 65) 85),Z1822,(R u121 Z3143 121),Z3994⟩,⟨(R u85 Z1064 85),(R u112 Z2048 112),Z3496,Z4095⟩,⟨(R u57 Z1245 57),(R u51 Z2606 51),Z3715,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1336 u122 122),Z2659,Z3776⟩,⟨(R u42 Z478 42),Z1574,Z2882,(R (R Z3940 u78 78) u79 79)⟩,⟨Z932,(R u101 Z1889 101),(R Z3260 u128 128),Z4026⟩,⟨(R u85 Z1109 85),(R u37 Z2290 37),Z3569,Z4147⟩⟩,⟨⟨(R u65 Z64 65),(R u76 Z1423 76),Z2692,Z3824⟩,⟨Z621,(R u37 (R u1 Z1672 1) 37),(R u121 Z2937 121),(R Z3961 u79 79)⟩,⟨Z995,(R u101 Z1933 101),Z3326,Z4047⟩,⟨(R u85 Z1166 85),(R Z2406 u48 48),Z3616,(R u85 Z1166 85)⟩⟩,⟨⟨Z160,Z1470,(R Z2777 u62 62),Z3861⟩,⟨(R u11 Z735 11),(R Z1762 u106 106),(R (R Z3100 u122 122) u128 128),Z3981⟩,⟨Z1039,(R u101 Z1996 101),Z3424,(R Z4067 u96 96)⟩,⟨Z1200,Z2551,Z3663,Z1200⟩⟩,⟨⟨Z359,(R (R Z1547 u78 78) u96 96),(R u51 Z2824 51),Z3886⟩,⟨Z894,(R Z1843 u44 44),(R (R Z3205 u122 122) u128 128),Z4007⟩,⟨(R u85 Z1069 85),(R (R Z2112 u106 106) u107 107),Z3509,(R Z4099 u62 62)⟩,⟨(R u121 Z1268 121),(R (R u51 Z2615 51) u59 59),Z3721,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1341,Z2663,Z3784⟩,⟨(R u76 Z499 76),(R (R Z1600 u79 79) u96 96),(R Z2906 u128 128),(R Z3944 u78 78)⟩,⟨(R u51 Z945 51),(R u101 Z1896 101),Z3269,Z4031⟩,⟨(R u21 Z1131 21),Z2329,Z3575,Z4157⟩⟩,⟨⟨(R u65 Z71 65),(R u76 Z1430 76),Z2700,Z3828⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),(R u101 (R u65 Z1703 65) 101),(R u121 Z2943 121),(R Z3965 u79 79)⟩,⟨(R Z1014 u28 28),(R u101 Z1939 101),Z3339,Z4051⟩,⟨(R u85 Z1171 85),(R u112 Z2462 112),Z3632,(R u85 Z1171 85)⟩⟩,⟨⟨(R u76 Z175 76),Z1500,Z2792,Z3866⟩,⟨(R u11 Z743 11),(R u51 (R u43 Z1773 43) 51),Z3105,Z3985⟩,⟨(R u21 Z1046 21),Z2017,Z3445,(R Z4075 u96 96)⟩,⟨Z1215,(R Z2565 u58 58),Z3670,Z1215⟩⟩,⟨⟨(R Z378 u16 16),Z1556,Z2842,(R Z3898 u72 72)⟩,⟨Z899,Z1868,(R (R Z3210 u122 122) u128 128),Z4011⟩,⟨(R u21 Z1077 21),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3517,Z4106⟩,⟨Z1288,Z2647,Z3735,Z1288⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1363 u28 28) u59 59),Z2684,Z3791⟩,⟨(R u43 (R u11 Z530 11) 43),(R (R Z1627 u16 16) u28 28),(R Z2910 u128 128),(R Z3949 u78 78)⟩,⟨Z967,(R u37 Z1907 37),(R (R Z3288 u48 48) u62 62),(R Z4035 u96 96)⟩,⟨(R u21 Z1142 21),(R u112 Z2358 112),Z3598,Z4161⟩⟩,⟨⟨(R u11 (R u1 Z103 1) 11),(R u76 Z1440 76),(R u37 (R u21 Z2720 21) 37),Z3833⟩,⟨Z678,(R u42 Z1726 42),(R u121 Z3038 121),(R Z3969 u79 79)⟩,⟨Z1020,(R u37 Z1969 37),Z3357,Z4059⟩,⟨Z1189,(R u112 (R u80 Z2476 80) 112),Z3641,Z1189⟩⟩,⟨⟨Z261,Z1511,Z2797,Z3872⟩,⟨(R u21 (R u1 Z842 1) 21),Z1798,(R Z3129 u62 62),Z3990⟩,⟨(R u21 Z1057 21),(R Z2032 u48 48),Z3458,Z4079⟩,⟨(R (R Z1232 u72 72) u96 96),(R Z2589 u122 122),Z3708,(R (R Z1232 u72 72) u96 96)⟩⟩,⟨⟨(R u11 (R u1 Z420 1) 11),Z1560,Z2859,(R Z3904 u72 72)⟩,⟨Z908,(R u37 Z1875 37),(R Z3232 u59 59),Z4015⟩,⟨(R u21 Z1082 21),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3547,Z4111⟩,⟨Z1305,(R u51 Z2651 51),Z3747,Z1305⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
