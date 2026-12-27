import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 876579) (lf 155653) (lf 155653)) (lf 1044928033423917192) (lf 1695823) (lf 1153060609606910172)) (node (node (lf 110512261243017) (lf 139651399532616) (lf 110512261243017) (lf 110512261243017)) (lf 11289668610479358230546) (lf 14967087323) (lf 3293467)) (node (lf 18143619768341) (lf 139100905906333) (lf 61029808136231) (lf 3539287)) (node (lf 53330676293649) (lf 1026930679425286276) (lf 1957999) (lf 125353990062096))) (node (node (node (lf 4630585349) (lf 16912810024) (lf 4630585349) (lf 4630585349)) (lf 11879686309) (lf 53331750412361) (lf 9445881521099733975230)) (node (node (lf 927837190414786694) (lf 136354877866086) (lf 927837190414786694) (lf 927837190414786694)) (lf 99517749035156) (lf 1826911) (lf 3309867)) (node (lf 10404369013426366930962) (lf 17114341567) (lf 57731273498697) (lf 3506533)) (node (lf 811043) (lf 1646665) (lf 7315529777) (lf 10201333784))) (node (node (node (lf 4764803079) (lf 109964048269376) (lf 4764803079) (lf 4764803079)) (lf 7449468943) (lf 6241853509) (lf 141304359002305)) (node (lf 14161191059) (lf 8120705065) (lf 139652943691934) (lf 3506497)) (node (lf 6936696433977169445004) (lf 96718788228421268288176160) (lf 7047028777) (lf 3391859)) (node (lf 1026919682362613892) (lf 8560262142083443769540) (lf 2056419) (lf 10469769244))) (node (node (node (lf 40134926082057) (lf 15436636262) (lf 40134926082057) (lf 40134926082057)) (lf 4362477613) (lf 729113) (lf 3350935)) (node (lf 86321931657363) (lf 11658630518499585654812) (lf 1876069) (lf 3244363)) (node (lf 999903581619609742) (lf 811075) (lf 909419) (lf 3383707)) (node (lf 22542605918217) (lf 1925339) (lf 1153058410315186392) (lf 125354929586206)))) (node (node (node (node (lf 548871) (lf 17046683683) (lf 548871) (lf 548871)) (lf 483363) (lf 6375989319) (lf 1153060608667254972)) (node (node (lf 95118293082253) (lf 1925216) (lf 95118293082253) (lf 95118293082253)) (lf 1532083) (lf 9224371956933029675162) (lf 3408159)) (node (lf 1677893641) (lf 69823350956091) (lf 13208364209916567142438) (lf 3318163)) (node (lf 106113677910173) (lf 6912811079) (lf 8523735119) (lf 136349106503696))) (node (node (node (lf 4630814725) (lf 13087703092) (lf 4630814725) (lf 4630814725)) (lf 12684992677) (lf 5436448841) (lf 2105473)) (node (node (lf 7674566190327676371080) (lf 16644923512) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12752142502) (lf 6510338127) (lf 3375413)) (node (lf 102814874558611) (lf 12819325087) (lf 7047274537) (lf 3457383)) (node (lf 55528088969221) (lf 99135754527527676485877828) (lf 13577299093589848621104) (lf 15771828248))) (node (node (node (lf 4765048839) (lf 12885778496) (lf 4765048839) (lf 4765048839)) (lf 16040468655) (lf 1531274456746983444) (lf 141304291885248)) (node (lf 1677893651) (lf 1405189058732556312) (lf 53332555735073) (lf 3227973)) (node (lf 1302559) (lf 141300197744817) (lf 136904835915977) (lf 3375481)) (node (lf 10846892702916925472774) (lf 8560262142083443769480) (lf 1728691) (lf 15771861020))) (node (node (node (lf 110510650499207) (lf 16644595832) (lf 110510650499207) (lf 110510650499207)) (lf 106114751783081) (lf 8120901705) (lf 3293449)) (node (lf 99516339658901) (lf 103916399665309) (lf 13134568226422339960868) (lf 3440975)) (node (lf 35736342749213) (lf 1859779) (lf 1958123) (lf 3506559)) (node (lf 89464347790445215167578120) (lf 7315529805) (lf 140754200363224) (lf 136350046027806)))) (node (node (node (node (lf 1204357) (lf 13087604776) (lf 1204357) (lf 1204357)) (lf 1925293) (lf 100949364644900102929432590) (lf 14093889002893577404478)) (node (node (lf 918828892453707908) (lf 126459138850916) (lf 918828892453707908) (lf 918828892453707908)) (lf 3557187605) (lf 6510321741) (lf 3211559)) (node (lf 119307280490633) (lf 69823216705567) (lf 127008828350631) (lf 3473761)) (node (lf 88521223381137) (lf 98531217785703672605851654) (lf 140203773452495) (lf 86871619387416))) (node (node (node (lf 13221568645) (lf 126455917625396) (lf 13221568645) (lf 13221568645)) (lf 15906349229) (lf 5436416017) (lf 8658083937)) (node (node (lf 7674638256168252833928) (lf 17047576702) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16510337190) (lf 8523604059) (lf 3211577)) (node (lf 981886983952621714) (lf 17114325167) (lf 8121032805) (lf 3309935)) (node (lf 125905692598437) (lf 99135754527527676485861384) (lf 1007715) (lf 86871887822876))) (node (node (node (lf 13356032135) (lf 139650862661696) (lf 13356032135) (lf 13356032135)) (lf 12819226767) (lf 188022797303878) (lf 3187075)) (node (lf 1946361877) (lf 12819341499) (lf 106390194929471084095471648) (lf 3342663)) (node (lf 34636696838159) (lf 869299194305052832) (lf 136904835899561) (lf 3473785)) (node (lf 11342766215) (lf 1695949) (lf 2040055) (lf 10603487262))) (node (node (node (lf 84122371432581) (lf 17047249022) (lf 84122371432581) (lf 84122371432581)) (lf 97318390276241) (lf 6510288921) (lf 3178773)) (node (lf 810733704834072708) (lf 106115557138589) (lf 1062977070778040516) (lf 3473749)) (node (lf 53330676293663) (lf 4899512325) (lf 7315693645) (lf 86871082516496)) (node (lf 97318121824393) (lf 14027432133) (lf 13946306040904549089338) (lf 12080021539)))) (node (node (node (node (lf 1597587) (lf 126455112319016) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 13893165199) (lf 141304358985919)) (node (node (lf 96216999387271) (lf 16913301604) (lf 96216999387271) (lf 96216999387271)) (lf 11363464594523139899412) (lf 139103053766813) (lf 3375401)) (node (lf 118757524668552) (lf 106115691405471) (lf 9076870067985174806694) (lf 3342691)) (node (lf 864779649745649808) (lf 1035941177416278210) (lf 1144045712696787118) (lf 105563317338136))) (node (node (node (lf 13221798021) (lf 16912908340) (lf 13221798021) (lf 13221798021)) (lf 4228259887) (lf 114912724066449) (lf 8658034753)) (node (lf 3422740499) (lf 3557105689) (lf 140202699612319) (lf 3350935)) (node (lf 85837127663781805736280084) (lf 1581121) (lf 66527500738601) (lf 3457393)) (node (lf 125906229502117) (lf 128107668906181) (lf 2056439) (lf 105563585773596))) (node (node (node (lf 40134925950983) (lf 1597536) (lf 40134925950983) (lf 40134925950983)) (lf 35737416622121) (lf 1777753) (lf 3260675)) (node (lf 1946329093) (lf 35738222026805) (lf 6913040483) (lf 3457353)) (node (lf 122608365592719) (lf 1153027620096835744) (lf 1117020816129425576) (lf 3219847)) (node (lf 15503581351) (lf 1695939) (lf 2039929) (lf 10603749406))) (node (node (node (lf 110512261111941) (lf 13422649416) (lf 110512261111941) (lf 110512261111941)) (lf 797232803100295312) (lf 16644776136) (lf 3293463)) (node (lf 2080563219) (lf 139101174472861) (lf 1062977070777794724) (lf 3408215)) (node (lf 53330676293661) (lf 125907840344261) (lf 139104127590573) (lf 105562780467216)) (node (lf 128104447385737) (lf 13758931085) (lf 17114816699) (lf 13422362659))))) (node (node (node (node (node (lf 286725) (lf 1925155) (lf 286725) (lf 286725)) (lf 1044931881915957384) (lf 5436465223) (lf 1153060609606910140)) (node (node (lf 7379454313395251101828) (lf 15301640288) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1482931) (lf 14967070931) (lf 3326235)) (node (lf 2214797335) (lf 9298023808194401632412) (lf 13208364209916567371846) (lf 3359067)) (node (lf 87045020344130017658339344) (lf 1026932878448541828) (lf 8523735143) (lf 126453501706256))) (node (node (node (lf 1409392645) (lf 139649252048936) (lf 1409392645) (lf 1409392645)) (lf 12685025453) (lf 5436465225) (lf 9445881521099197104318)) (node (node (lf 82208726765350394861289480) (lf 16913317990) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 846776247694688404) (lf 6510338139) (lf 3326251)) (node (lf 87421711769747) (lf 106115691307167) (lf 57731273498665) (lf 3359079)) (node (lf 1351717) (lf 44535120453701) (lf 7047094321) (lf 125354526933016))) (node (node (node (lf 1543626759) (lf 12885688384) (lf 1543626759) (lf 1543626759)) (lf 91277957943850287122137102) (lf 5973254165) (lf 141304358969537)) (node (lf 14161240211) (lf 8120705049) (lf 53332690051153) (lf 3522881)) (node (lf 8117414157133615939732) (lf 106115691421873) (lf 136904835916005) (lf 3424627)) (node (lf 1026919682631049348) (lf 7969930299079227113608) (lf 2056371) (lf 125354795368476))) (node (node (node (lf 79790579942186610048679940) (lf 1925187) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4362477609) (lf 6510288969) (lf 3416479)) (node (lf 99516071190675) (lf 106115557187765) (lf 13134568226422340206660) (lf 3293515)) (node (lf 999903581552459918) (lf 1614019) (lf 876643) (lf 3408255)) (node (lf 3288670247) (lf 1053962173398220994) (lf 140754200477928) (lf 126454441230366)))) (node (node (node (node (lf 286739) (lf 98967321215016) (lf 286739) (lf 286739)) (lf 10994736881380318609442) (lf 7449731143) (lf 2089087)) (node (node (lf 112710479126669) (lf 16643981408) (lf 112710479126669) (lf 112710479126669)) (lf 1466515) (lf 1810525) (lf 3522847)) (node (lf 84628054144109948558278664) (lf 35738356146207) (lf 13208364209366475784230) (lf 3375457)) (node (lf 88521357598865) (lf 4899528711) (lf 8523735087) (lf 16912613392))) (node (node (node (lf 9463472261) (lf 109963242962996) (lf 9463472261) (lf 9463472261)) (lf 11611185293) (lf 6510223437) (lf 8658083961)) (node (node (lf 7674638247921714299016) (lf 2064491) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 135252682358950) (lf 8523620447) (lf 3391797)) (node (lf 120407060603027) (lf 17114325179) (lf 66527500755017) (lf 3506535)) (node (lf 55528894341157) (lf 99135164195684672269221896) (lf 13577380159482921353264) (lf 136349643374616))) (node (node (node (lf 11208302727) (lf 15772155968) (lf 11208302727) (lf 11208302727)) (lf 12819226791) (lf 186923151458324) (lf 141304291852480)) (node (lf 29139004465171) (lf 1531963) (lf 106390194929471084095537232) (lf 3260741)) (node (lf 18144022454295) (lf 141300197744801) (lf 136904835915945) (lf 3408249)) (node (lf 11745435815) (lf 647245) (lf 1126035161941164210) (lf 136349911810076))) (node (node (node (lf 92919001325703) (lf 2064451) (lf 92919001325703) (lf 92919001325703)) (lf 97318524493969) (lf 8120901657) (lf 3326223)) (node (lf 99516071190661) (lf 139100906021045) (lf 130307497681061) (lf 3178833)) (node (lf 53328528793629) (lf 1613893) (lf 1925347) (lf 3539327)) (node (lf 97318121824421) (lf 6241755205) (lf 2056315) (lf 16912728094)))) (node (node (node (node (lf 1597573) (lf 109962437656616) (lf 1597573) (lf 1597573)) (lf 1925295) (lf 14966989007) (lf 14093889002893577273406)) (node (node (lf 1171471) (lf 15301697636) (lf 1171471) (lf 1171471)) (lf 29140480991253) (lf 6510321693) (lf 3227943)) (node (lf 87971199090824) (lf 69823216607263) (lf 9076870068535266394310) (lf 3490145)) (node (lf 106113677893785) (lf 127007486189767) (lf 140203773452463) (lf 10200834072))) (node (node (node (lf 11074117765) (lf 12080472116) (lf 11074117765) (lf 11074117765)) (lf 15906218125) (lf 6510223377) (lf 8658083905)) (node (node (lf 1204243) (lf 16913465464) (lf 1204243) (lf 1204243)) (lf 4362510377) (lf 8523604047) (lf 3277117)) (node (lf 1286173) (lf 17114325151) (lf 7047258185) (lf 3375473)) (node (lf 99517145063557) (lf 128107668906183) (lf 1007667) (lf 10469269532))) (node (node (node (lf 891803995215036551) (lf 13422362691) (lf 891803995215036551) (lf 891803995215036551)) (lf 16040583343) (lf 1540282755513368598) (lf 3195139)) (node (lf 1677893637) (lf 16845889723) (lf 106390194929471083827036192) (lf 3375433)) (node (lf 86441664369572614550798358) (lf 1153027620231151792) (lf 128108474212521) (lf 3506553)) (node (lf 15503532199) (lf 1679555) (lf 17114783975) (lf 92369580261406))) (node (node (node (lf 110510650499205) (lf 13422559304) (lf 110510650499205) (lf 110510650499205)) (lf 106114751766673) (lf 8120901705) (lf 3211543)) (node (lf 1677910035) (lf 139101174472885) (lf 1062977070778040484) (lf 3490133)) (node (lf 53328528777241) (lf 6778626117) (lf 7315693613) (lf 9663963152)) (node (lf 128104984289447) (lf 15906513101) (lf 17114833147) (lf 12885426211)))) (node (node (node (node (lf 106662426886276) (lf 11275165736) (lf 106662426886276) (lf 106662426886276)) (lf 3288703013) (lf 16040845519) (lf 141304358887615)) (node (node (lf 113809185431687) (lf 139653278580836) (lf 113809185431687) (lf 113809185431687)) (lf 103915996881045) (lf 139103053652125) (lf 3522857)) (node (lf 118757994471560) (lf 140200686117051) (lf 1908841) (lf 3375461)) (node (lf 303139) (lf 927851487757353094) (lf 7449976913) (lf 10201096216))) (node (node (node (lf 7231862348606289805445) (lf 139650057355316) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449485359) (lf 114912791199944) (lf 70926620958785)) (node (lf 10109040946669330530323) (lf 8120606761) (lf 140202699514015) (lf 3375425)) (node (lf 88521223348365) (lf 4362592289) (lf 57731139051561) (lf 3482023)) (node (lf 125906229436549) (lf 119310502109321) (lf 2023651) (lf 10469531676))) (node (node (node (lf 22541666164741) (lf 15301640259) (lf 22541666164741) (lf 22541666164741)) (lf 4362477615) (lf 794713) (lf 3293443)) (node (lf 3557007381) (lf 35738221977645) (lf 106993846205060452603936802) (lf 3490121)) (node (lf 855771900802187406) (lf 1597507) (lf 1049465172316979368) (lf 3309947)) (node (lf 15503515783) (lf 1794255) (lf 1693423836756508760) (lf 13087522846))) (node (node (node (lf 92919001391241) (lf 15772221512) (lf 92919001391241) (lf 92919001391241)) (lf 864788446912544912) (lf 14564262040) (lf 3326231)) (node (lf 2080563207) (lf 103915996946589) (lf 1892455) (lf 3424599)) (node (lf 35736342700049) (lf 125907571875973) (lf 139104127393965) (lf 13087408144)) (node (lf 128104984289417) (lf 15906611405) (lf 141304224768237) (lf 786467))))) (node (node (node (node (node (lf 548869) (lf 16643981347) (lf 548869) (lf 548869)) (lf 1044931881915941000) (lf 7449747535) (lf 1153060609606779068)) (node (node (lf 86321394720901) (lf 15435874400) (lf 86321394720901) (lf 86321394720901)) (lf 12550840499) (lf 14967070875) (lf 3522845)) (node (lf 1677910025) (lf 1564735) (lf 13208364209916567371814) (lf 3391835)) (node (lf 88521357631641) (lf 1630279) (lf 7449927759) (lf 9664552976))) (node (node (node (lf 2483200005) (lf 105565196386356) (lf 2483200005) (lf 2483200005)) (lf 11879686285) (lf 6510223439) (lf 9445881518900173848766)) (node (node (lf 82209907429028706310520840) (lf 139653412798566) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 103366241058964) (lf 69825498701915) (lf 3457327)) (node (lf 102815008792731) (lf 140200686117039) (lf 8121032807) (lf 3408231)) (node (lf 29139809902597) (lf 57729259987013) (lf 13577380159482921549904) (lf 126454038577176))) (node (node (node (lf 2617434119) (lf 125357211287616) (lf 2617434119) (lf 2617434119)) (lf 11879702695) (lf 6241689621) (lf 141304224751809)) (node (lf 945853788618653843) (lf 8120508441) (lf 70925010329693) (lf 3547567)) (node (lf 8117414157133615939724) (lf 141300197744829) (lf 128108608659657) (lf 3506547)) (node (lf 1368103) (lf 8560226109437932765320) (lf 1859795) (lf 126454307012636))) (node (node (node (lf 84122371432583) (lf 1925315) (lf 84122371432583) (lf 84122371432583)) (lf 3288670225) (lf 8120967257) (lf 3547567)) (node (lf 99516339626131) (lf 106115557187741) (lf 13134568226422340206628) (lf 3342667)) (node (lf 1318945) (lf 1630403) (lf 1007723) (lf 3441023)) (node (lf 26940786663433) (lf 5436448837) (lf 140754200477912) (lf 10604077086)))) (node (node (node (node (lf 9518817198302440767492) (lf 105564391079976) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433773) (lf 5302181903) (lf 69827243663423)) (node (node (lf 95118293049477) (lf 2064480) (lf 95118293049477) (lf 95118293049477)) (lf 12550824083) (lf 6510321755) (lf 3244321)) (node (lf 88520954912905) (lf 69823350956079) (lf 131407277777063) (lf 3408225)) (node (lf 106113677910169) (lf 6912860231) (lf 69826438291535) (lf 139647641436176))) (node (node (node (lf 10000343173) (lf 12080382004) (lf 10000343173) (lf 10000343173)) (lf 15906218149) (lf 6510223433) (lf 70927023808609)) (node (node (lf 7674638256168252850316) (lf 2064619) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16510337202) (lf 6510338079) (lf 3506485)) (node (lf 120409073885339) (lf 140200551866527) (lf 66527500754985) (lf 3309933)) (node (lf 99517413531813) (lf 99135754527523827993837576) (lf 13577380159482652917808) (lf 16912678936))) (node (node (node (lf 13355786375) (lf 136352327729216) (lf 13355786375) (lf 13355786375)) (lf 11745419407) (lf 186922882859028) (lf 141304157634752)) (node (lf 1946329107) (lf 4228358203) (lf 106389051217826615441096736) (lf 3211591)) (node (lf 34636831121431) (lf 141300197728433) (lf 128108608430249) (lf 3424633)) (node (lf 96218610196615) (lf 745551) (lf 17114800375) (lf 16912711708))) (node (node (node (lf 110511187370119) (lf 2064579) (lf 110511187370119) (lf 110511187370119)) (lf 106114751783057) (lf 6510288969) (lf 3522833)) (node (lf 99516339626117) (lf 139100906021021) (lf 130307766132901) (lf 3375445)) (node (lf 53328528793625) (lf 5167980613) (lf 2056427) (lf 83572547584016)) (node (lf 92919941079177) (lf 7315497029) (lf 8523833435) (lf 139648580960286)))) (node (node (node (node (lf 1204359) (lf 11275075624) (lf 1204359) (lf 1204359)) (lf 1925307) (lf 14966972615) (lf 14093889002892771967038)) (node (node (lf 9961593105863934074886) (lf 15772450916) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4094074901) (lf 6241755165) (lf 3309863)) (node (lf 972865490711117960) (lf 11732417495893935505438) (lf 9076870068535266394278) (lf 3514795)) (node (lf 106113677893777) (lf 127007083520135) (lf 131407143362735) (lf 92369177608216))) (node (node (node (lf 11074183301) (lf 15772057652) (lf 11074183301) (lf 11074183301)) (lf 8707709976289488437388) (lf 101553310987325458780586000) (lf 70927023611969)) (node (node (lf 1543675923) (lf 139654620758136) (lf 1543675923) (lf 1543675923)) (lf 4362510361) (lf 6375989279) (lf 3326269)) (node (lf 51129237069845) (lf 140200551768223) (lf 7047258153) (lf 3408241)) (node (lf 125906229469349) (lf 119310502125705) (lf 811059) (lf 92369446043676))) (node (node (node (lf 1122313) (lf 13423370312) (lf 1122313) (lf 1122313)) (lf 16040452239) (lf 188022797303830) (lf 3227907)) (node (lf 3556974613) (lf 9224227824150620029082) (lf 106390194929469984315408416) (lf 3408201)) (node (lf 86441664369572614550798350) (lf 1153027620231151776) (lf 136904835670185) (lf 3539321)) (node (lf 127004935774343) (lf 1794253) (lf 2089207) (lf 98966650126366))) (node (node (node (lf 92919001325701) (lf 125357748158536) (lf 92919001325701) (lf 92919001325701)) (lf 106114751733905) (lf 66526963769369) (lf 3227927)) (node (lf 2080579607) (lf 106115557073053) (lf 1044961022799544484) (lf 3539285)) (node (lf 35736342732817) (lf 6778560517) (lf 13429720636300764741676) (lf 92368640737296)) (node (lf 97318121808009) (lf 14832738501) (lf 16980599003) (lf 548899)))) (node (node (node (node (lf 1089541) (lf 15771959336) (lf 1089541) (lf 1089541)) (lf 7315267629) (lf 16040714383) (lf 9445881521099734106334)) (node (node (lf 96217938927759) (lf 15435915366) (lf 96217938927759) (lf 96217938927759)) (lf 103366241173668) (lf 138553297944780) (lf 3195179)) (node (lf 972865490711117960) (lf 12953575599) (lf 7047274597) (lf 3391845)) (node (lf 319523) (lf 1035937878814244998) (lf 7449944145) (lf 13087473688))) (node (node (node (lf 1105927) (lf 12885450816) (lf 1105927) (lf 1105927)) (lf 4228243495) (lf 14698569875) (lf 8657838145)) (node (lf 10403094675) (lf 8120606745) (lf 139652943790286) (lf 3408193)) (node (lf 121506840682645) (lf 4362575905) (lf 8121032777) (lf 3506545)) (node (lf 810742502202318980) (lf 128107668971721) (lf 2023635) (lf 13087506460))) (node (node (node (lf 40134925950981) (lf 15302418532) (lf 40134925950981) (lf 40134925950981)) (lf 35737416605737) (lf 729161) (lf 3318163)) (node (lf 3556941829) (lf 35738221977629) (lf 15504023779) (lf 3162443)) (node (lf 999887088878043278) (lf 565315) (lf 1925227) (lf 3416479)) (node (lf 1035923583082487942) (lf 1925327) (lf 141303956299993) (lf 109961766567966))) (node (node (node (lf 110511187435657) (lf 136352864600136) (lf 110511187435657) (lf 110511187435657)) (lf 1466419) (lf 16644776088) (lf 3375385)) (node (lf 10256524826167014998022) (lf 139100905971885) (lf 61029942616135) (lf 3473751)) (node (lf 53328528744465) (lf 125907840311429) (lf 1067481769849749676) (lf 109960827043856)) (node (lf 792726454291169416) (lf 15906480269) (lf 141304224653533) (lf 15301640227))))) (node (node (node (node (node (lf 286727) (lf 2064419) (lf 286727) (lf 286727)) (lf 368675) (lf 5436465167) (lf 1139548160517701820)) (node (node (lf 95117487743109) (lf 876640) (lf 95117487743109) (lf 95117487743109)) (lf 12148170899) (lf 14698569883) (lf 3359007)) (node (lf 2214797333) (lf 35738356244511) (lf 13208337187768711561254) (lf 3178845)) (node (lf 88521357631633) (lf 5302198343) (lf 7449927727) (lf 15771762704))) (node (node (node (lf 4630683653) (lf 12080144436) (lf 4630683653) (lf 4630683653)) (lf 15906250925) (lf 53331750395977) (lf 9408965512754617893054)) (node (node (lf 6493974569610265067656) (lf 16643981419) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819259559) (lf 53332690034719) (lf 3309875)) (node (lf 120407194837147) (lf 140200686117023) (lf 7047274569) (lf 3424615)) (node (lf 55528894308389) (lf 40136939708425) (lf 13577380159482921549872) (lf 10201423896))) (node (node (node (lf 4764917767) (lf 126456722931776) (lf 4764917767) (lf 4764917767)) (lf 12819243183) (lf 186923151458372) (lf 141304291885304)) (node (lf 1220629) (lf 1405158271601672216) (lf 53332689952801) (lf 3178821)) (node (lf 8117414157133615890572) (lf 106115691323553) (lf 128108608659625) (lf 3252619)) (node (lf 56628003282983) (lf 8560262138234951729288) (lf 1859763) (lf 10469859356))) (node (node (node (lf 92918464454791) (lf 16643981379) (lf 92918464454791) (lf 92918464454791)) (lf 4362477585) (lf 6510288921) (lf 3383707)) (node (lf 86321931657349) (lf 139101174472891) (lf 13134550210374361710628) (lf 3359055)) (node (lf 18144022470681) (lf 1728707) (lf 1941739) (lf 3473791)) (node (lf 2751766537) (lf 6241787981) (lf 136905708339416) (lf 15771877406)))) (node (node (node (node (lf 1106053) (lf 11274838056) (lf 1106053) (lf 1106053)) (lf 1532077) (lf 7449862223) (lf 14093889002893577404510)) (node (node (lf 112711552966797) (lf 17046683744) (lf 112711552966797) (lf 112711552966797)) (lf 1482805) (lf 6241869853) (lf 3326241)) (node (lf 119307817394325) (lf 69823350956063) (lf 128108608413863) (lf 3440993)) (node (lf 106113677910161) (lf 6912794631) (lf 110621361574202983892762670) (lf 85772107743256))) (node (node (node (lf 11074084997) (lf 125356405981236) (lf 11074084997) (lf 11074084997)) (lf 12684992653) (lf 53331750363153) (lf 70927023808577)) (node (node (lf 7674638256168252850312) (lf 17046683755) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16510238886) (lf 69825498701855) (lf 3522869)) (node (lf 981886983818403986) (lf 12819226783) (lf 57731273269289) (lf 3285391)) (node (lf 95119098552453) (lf 99135754527527676485877768) (lf 13577380158383141290032) (lf 139648178307096))) (node (node (node (lf 11208351879) (lf 16913006656) (lf 11208351879) (lf 11208351879)) (lf 16040452263) (lf 6375923735) (lf 3162371)) (node (lf 3556941843) (lf 8254873627) (lf 106390194929471084095537184) (lf 3227975)) (node (lf 34636696870935) (lf 141300197728417) (lf 136904835899593) (lf 3449251)) (node (lf 127005338443943) (lf 12175328519692063703106) (lf 16712130791) (lf 139648446742556))) (node (node (node (lf 110512261111943) (lf 17046683715) (lf 110512261111943) (lf 110512261111943)) (lf 106114751766697) (lf 8120967257) (lf 3391763)) (node (lf 702645114753925252) (lf 106115557138605) (lf 130307497435301) (lf 3391829)) (node (lf 53328528793617) (lf 6778593349) (lf 1941613) (lf 85771570872336)) (node (lf 128104447402149) (lf 7315628109) (lf 8523833403) (lf 11274616867)))) (node (node (node (node (lf 1597575) (lf 125355600674856) (lf 1597575) (lf 1597575)) (lf 128655344124076) (lf 16040714439) (lf 14093884496544365527102)) (node (node (lf 87420906365063) (lf 136354743648356) (lf 87420906365063) (lf 87420906365063)) (lf 3557072917) (lf 12839366271999406604316) (lf 3326247)) (node (lf 118757994471572) (lf 12953575611) (lf 9076843046387410583718) (lf 3539297)) (node (lf 106113677861009) (lf 127007486173319) (lf 1076488969238724782) (lf 98966247473176))) (node (node (node (lf 13221666949) (lf 136351522422836) (lf 13221666949) (lf 13221666949)) (lf 1433647) (lf 114912858284177) (lf 8658034785)) (node (node (lf 1812111379) (lf 17047715966) (lf 1812111379) (lf 1812111379)) (lf 8120705077) (lf 8523603999) (lf 3309887)) (node (lf 51129505521685) (lf 9371810785588751483038) (lf 66527500738633) (lf 3441009)) (node (lf 125905424130181) (lf 119311039013061) (lf 203417839222834) (lf 98966515908636))) (node (node (node (lf 22541666164743) (lf 786499) (lf 22541666164743) (lf 22541666164743)) (lf 1450033) (lf 188022394503190) (lf 3252619)) (node (lf 29139004465157) (lf 1548349) (lf 1859683) (lf 3424585)) (node (lf 86441664369572614550765582) (lf 1153027620231053472) (lf 1117020816129425608) (lf 3187075)) (node (lf 11745419399) (lf 1925325) (lf 2023655) (lf 105563719991326))) (node (node (node (lf 110511187370117) (lf 126457259802696) (lf 110511187370117) (lf 110511187370117)) (lf 864788446912544936) (lf 136903761928345) (lf 3277079)) (node (lf 1677910023) (lf 139101174472877) (lf 1062975421309026468) (lf 3359063)) (node (lf 53328528777233) (lf 97926681079912863791333380) (lf 139104127590605) (lf 98965710602256)) (node (lf 128104984289445) (lf 15906480325) (lf 16980598971) (lf 1597475)))) (node (node (node (node (lf 1409359877) (lf 136350717116456) (lf 1409359877) (lf 1409359877)) (lf 7315365933) (lf 1712209) (lf 9445881521099734106302)) (node (node (lf 113810124972175) (lf 15772467302) (lf 113810124972175) (lf 113810124972175)) (lf 103366241173652) (lf 121510666272924) (lf 3244331)) (node (lf 1269787) (lf 12953575583) (lf 66527500755045) (lf 3457381)) (node (lf 417827) (lf 1035941177349128326) (lf 7449747505) (lf 109961363914776))) (node (node (node (lf 1543577607) (lf 13087801408) (lf 1543577607) (lf 1543577607)) (lf 7449468967) (lf 119860928987282) (lf 141304359002361)) (node (lf 12013707411) (lf 4362412057) (lf 122610177917086) (lf 3473729)) (node (lf 121508719730829) (lf 4362477601) (lf 8121032745) (lf 3359091)) (node (lf 1026915284316102788) (lf 128107668906121) (lf 2023603) (lf 109961632350236))) (node (node (node (lf 40134926016521) (lf 15435874371) (lf 40134926016521) (lf 40134926016521)) (lf 26941055115281) (lf 991321) (lf 3326211)) (node (lf 83417800140907063963435012) (lf 35738221912093) (lf 1053968771944571074) (lf 3195211)) (node (lf 999903581619609754) (lf 581699) (lf 893035) (lf 3359103)) (node (lf 1384489) (lf 1794243) (lf 141303956185305) (lf 10603986974))) (node (node (node (lf 110512261177481) (lf 16913072200) (lf 110512261177481) (lf 110512261177481)) (lf 3959857203) (lf 12765696389844770185242) (lf 3522841)) (node (lf 1253401) (lf 139100905971869) (lf 57731273252903) (lf 3490135)) (node (lf 53330676293657) (lf 918844288368394372) (lf 1135037413930401964) (lf 9664462864)) (node (lf 1044931881915957412) (lf 8707854109071898083468) (lf 141304224653501) (lf 15435874339))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11422f8c5650be1 0x114245cc38908c6 0xac245dc38d0952 0xab2154c2a90b7e) (w 0x6cc15242b18506 0xc9410b48bd81da 0x1d7438e431b8636 0x22fe178829e8e3b)) (q (w 0x1b4c460c7610ded 0x23160f883509187 0x1452050c2550141 0x1842463c5bf0b8e) (w 0x1802308c6330b06 0x3ac00d48c98be6 0x1d843af48cb81c6 0x233e31f88c8919b))) (q (q (w 0x234641b88391076 0x2234469c6451085 0x85a46bc5e911ab 0x46a18cc3190646) (w 0x13642814323831a 0x222c23b887291b3 0x190430248db8f42 0x15542f448dd8be6)) (q (w 0x23863b086ec91bf 0x180c45b48e38dee 0x23962f285b90b9a 0x239e321863f109d) (w 0x239c45b864510a1 0x23ae0c687de91d3 0x17cc30248ed8236 0x23c617988dc91df)))) (q (q (q (w 0x1d7c479c7610e15 0x113247bc4d311eb 0x117c22888f991c6 0x199c39f85b691f7) (w 0x18ec23284d28e7f 0x23fe317861291fb 0x210a480c5250b59 0x190442648ed91da)) (q (w 0x240e47488b3116a 0x2416394873b0df9 0xab2483c3330551 0x1bba484c5d50666) (w 0x2436386890b8eba 0x243e22d84cd0892 0x1e7c3d1854f0f55 0x21042a988449223))) (q (q (w 0x23cc37b4913901a 0x114248ac4cd11e7 0x1c54389491791e6 0xd0426986c10e27) (w 0x246e48684cc9233 0x85a48ec5f30c05 0x247e0d681b5112a 0xb52490c7610d75)) (q (w 0x64c3d849238bee 0x19ce33980fc924b 0x85a493c5bf053d 0x11dc41b492984de) (w 0x6140ae492b9056 0x24be2c18614925b 0x1c8c498c7610e65 0x179a49ac5ad1267))))) (q (q (q (q (w 0x24e62aa89378ba2 0x19e249dc5b109cd 0x170c301465d8cba 0x24f638584d28cf3) (w 0xf3c35087090dc5 0x17442f2493f8416 0x250e143829e9283 0x179a4a2c40d08a1)) (q (w 0x6b415249478aaa 0x252e17986049293 0x1a8e10586610d45 0x116c269890d0899) (w 0x253e2ea82ac929b 0xc7c4a8c1d10551 0x6b418d835292a7 0x744029495585e6))) (q (q (w 0x256617f860492af 0x19d24adc5f7042d 0xfc41e446758e8e 0x198433d43f1878e) (w 0x257611082168cf7 0x6a355c75d0d55 0x1c54356486990d2 0x1cec378495f8de6)) (q (w 0x139c22689618e3e 0x259648684d492c7 0xa7a4b3c5310f45 0x72c154496985fe) (w 0xcae195821692d7 0x1bca490c9210ebd 0x18fc2f146f38e2a 0x25be0c9884292db)))) (q (q (q (w 0x18224b8c1850fbd 0x1d3c3a649738ade 0x25de485874a92eb 0x1c6c391c7610e45) (w 0x25ee2f6861292f3 0x16f62de85c9055d 0xf8a2e4c5d5055d 0x1a84105497d8932)) (q (w 0x26062e685e492ff 0x80a498c9310ebd 0x9ea4c1c54d03aa 0x80c10083310442) (w 0x261e0e989858552 0x122621e812b0911 0x262613781ad0409 0x262e33386f708a9))) (q (q (w 0x263e269898d8e16 0x25323edc7db0035 0xa0c4b44991895a 0x64c17c835892d3) (w 0x2656236879e9327 0x265e125824506a1 0x266607380e10035 0x4624cdc46d1025)) (q (w 0x39c08e499d818e 0x26861fb857e933f 0x1e42242c4850979 0x1d3c37d49a382e2) (w 0x11444d3c765134b 0x26ae3a786d69353 0x26be1d789ad8e1e 0x17cc30e49b189a6)))))) (q (q (q (q (q (w 0x26d63a386549367 0x13c427a822d0afd 0x89c1168204936f 0xbf410b49b98afe) (w 0x26f614f89bb85d6 0xf3c00689b50dc1 0x26fe38984d2936b 0xa824e0c7470dc1)) (q (w 0x12ac22849c38506 0x1bbc3ae86d4938b 0x179a4e4c3a9138f 0xe8428785cf08f6) (w 0x273648684469397 0x13ca4e7c57709e1 0xc0410b49d18aee 0x126c4be49d385da))) (q (q (w 0x15ec01b83fe92fb 0x2f41f182170036 0x51c0a28127024a 0x12222bdc97d13a6) (w 0x2141f1801b0bea 0x12264be857b0116 0x184a2bdc1a709cd 0xc3c25784d311ea)) (q (w 0x197e330865e92fb 0x81427a82271341 0x111a330c1b509e6 0x85a4d0c6630dde) (w 0xa8414f83290452 0x6a4eac2830562 0xa242e549d781ca 0x276e32287ac93b3)))) (q (q (q (w 0x122237fc7150dfd 0x1db43c7879103b2 0x10cc0b2817902e2 0xd9426584cf083e) (w 0x1ebc25587a900a2 0x277607289428913 0x184a4efc0e512d1 0x1e5a4f0c3050bd6)) (q (w 0x27964ef89e38566 0x25a24f3c289042d 0x6c4f189e981da 0x1e3c0e9879513ca) (w 0x199c38584890926 0x1ebc25584510dee 0x276c3cc87ad0c7e 0xe4c314805106ca))) (q (q (w 0xe1422d89cb0f3e 0xacc15887968913 0x172c0e982a70f2a 0x1e6425e84830bea) (w 0x10543d686450c7e 0x120e28885cf0912 0x122624980db0895 0x143c4e5c5cf0bc5)) (q (w 0xc5c1aa44838906 0x245e48b84ce93b7 0x278e422836f1081 0x133a4f2c90d099d) (w 0x17e410b49eb91e6 0x1b6e38a86da8bf3 0xc6233fc6650cfd 0x6241ac835705ea))))) (q (q (q (q (w 0x27b621984d28e2b 0x1eda4f7c36f088d 0x195400649f181a2 0x238c4e246558cae) (w 0x9141a946578896 0x1bbc22549f38496 0x27de092815e93eb 0x27e6415836f105d)) (q (w 0x27ee0ec89e70559 0xa724fec0390701 0x10bc3bb49ff8506 0x280e16985ca9403) (w 0x76410b89fb0512 0x1a6e332869a940b 0xeba503c1cf042d 0x1aba504c42d0a82))) (q (q (w 0x6e44ff46658cca 0x282e21683a88d5f 0x208a34fc69f0415 0xf3a506c2bf03a6) (w 0xb8c10b46e18dc2 0xbec1748216941f 0x1ce639d873885d3 0x13542d78a118e22)) (q (w 0x13544d683a89427 0x2856216836f0a66 0x285e1b785330751 0x286644c863f1135) (w 0xa7a50dc71d0da9 0x8a414f4a1d806a 0x1b6639d86d8943f 0x11324f8c0d513e1)))) (q (q (q (w 0x10cc3be4a21938e 0x28962bc84f29447 0x184a513c36b0899 0x12344da4a298b66) (w 0x1944327800c9457 0x19460e988208c9f 0xc7c1a84a2d8572 0x198e33189f4945f)) (q (w 0x1f344fac4930895 0xa7c01a89d69463 0x275e14182e913fe 0x133a519c493099d) (w 0x275c3e6849302e6 0xafc47484ab03b2 0x18a445681d31042 0x1942516ca2d1072))) (q (q (w 0x1bdc4e288e9057e 0x178c516870b0cce 0x1442e7838506ca 0x1946241845b0a1e) (w 0x17e2333c3210c3d 0x7644eb45f98ada 0x271408389ea93af 0x23a2083c4ab0cae)) (q (w 0xe140834a0d941a 0xae44eb8824820f 0x74c406884b0f72 0x202c4eb87b4945b) (w 0x28b415a82bf103a 0x124c08349d783a6 0x116c028836513ae 0x143c2e785e30c52))))))) (q (q (q (q (q (q (w 0x178c322863f141a 0xb52083c50f0b9e 0x27ac4e249d78512 0x17cc30f49eb8956) (w 0x124c4f28488941b 0x116c1c289c4945b 0x120c0838650946b 0x120e14189bc820f)) (q (w 0x134a328c3330c4d 0x28de22989bd91e6 0x31251cc4ab1045 0xb441584a3b8246) (w 0x270c14f8229042e 0x10fa51ec28303b2 0x864502815d0186 0x17bc38486a10416))) (q (q (w 0x185430986e30b16 0x5c419d83cf0faa 0x134c246849102ca 0x1d3c38587650996) (w 0x271437b86fb0ec2 0x209441d842d0956 0x209c41986450c7e 0x176449588390fe2)) (q (w 0x18a422d8511070a 0x10041ed83dd0bc6 0xd941cd8419082a 0x143c2e785e708ee) (w 0x28220aec051020e 0x26f2200c9c51186 0x28f220ac9c5085a 0xe6c1ee815d1196)))) (q (q (q (w 0xd942e785e708ee 0x576083850f00a2 0x36c20cc4930cad 0x203420088408d43) (w 0x6f2200c64511d2 0x13c427a8579005e 0x285c1d5881706d6 0x271437b87610da6)) (q (w 0xacc4098823085a 0x18fc14780550802 0x28e420a88228803 0x12ac20a46fb9026) (w 0x1bec15988e91082 0x18fc200811302ca 0x26da200c6290c8a 0x285c1d4889906d6))) (q (q (w 0x1d8421685410da6 0xacc47489c50dee 0x178c200887f1042 0x124c32b88e88803) (w 0x105641087cd0566 0x195e47482b31045 0x10643dc82b30f69 0x1054322863f0cae)) (q (w 0x178c20080c71332 0xd941c2839b07a2 0x124c3e6440180a2 0x106603880a8882b) (w 0x4a60918129066d 0x5740e985110801 0x41c28785cf08b6 0x100623b85e682bb))))) (q (q (q (q (w 0x41e2e7850f020e 0x41c0ae83dd0735 0x1222083c05106ca 0x112a0aec49312ca) (w 0x23cc265450f818e 0x195e02a81128a23 0x47220cc0850831 0x283a08ec4770102)) (q (w 0x8a418146fb85de 0x183c49885a69197 0x26de3b0871a9333 0x26f625b830f0c25) (w 0x185a502c221037d 0xaba30bc5030b62 0x13b414e4a0f8506 0x16e42df8a3d8c06))) (q (q (w 0xc6a51fc5e90bca 0xbcc30183550af2 0x9cc18d4a418be6 0xa72521c35506b2) (w 0x89c30185c30442 0x287650e89fe948b 0xc7c1544a478506 0x292e2c1860e9493)) (q (w 0x1d92526c9310b59 0x83c13b4a4f8e9e 0xcda528c247066e 0x145a529c20d041e) (w 0x29562e7854309ba 0x295e18b831d042d 0x9e252cc283053d 0xd5c1aa82490446)))) (q (q (q (w 0x29764e383b094b7 0x112a52fc36f0899 0x1bea530c45511c6 0x85a531c2f3115a) (w 0xab2532c2e505ea 0x278c2264a678ba2 0x29ae4dd884e94d3 0x29b6284890508ad)) (q (w 0x83c14281bf0539 0x175419082b094df 0x283a539c8b514e3 0x1d743924a758ba2) (w 0x14602882ae94ef 0xeb253cc4170b31 0x137428a4a7b9186 0x29fe3a7873694fb))) (q (q (w 0x178a540c7330b59 0xc745324a838ba2 0xaa2542c35706b2 0x25842714a87838a) (w 0x2a2e2b786029513 0x1d7a527ca4f0e4d 0x1cec394475f91c2 0x238653b86ee8e53)) (q (w 0xe844fc845d0899 0x2a3603b899e94ef 0x45a38fc73b0e3d 0x179a547c11b005a) (w 0x232a548c5cf0a86 0x232e150829f05a2 0xd5a36bca7f0dad 0x9cc18c4a93848a)))))) (q (q (q (q (q (w 0xa7a54ac35506b2 0x31c3028a978b86 0x2a66223844d0916 0x68c2e18a8b09d1) (w 0xaaa545c2a5053e 0x23043a44a9b83b2 0x2a7622f85db08aa 0xb5254fc317042d)) (q (w 0x269c22a4aa1824a 0x175419082aa934f 0xb401782a49547 0x2a9e2eb82b0954b) (w 0x25de2ed89770895 0x159c554c6031159 0x88410b8aab8ada 0x2ab653189ff06b2))) (q (q (w 0x115c27389b70ded 0x1bde26c838906de 0x145a4aec24712b9 0xa144ae49b7809a) (w 0x2abe1ac829f054a 0xa72558c4b71539 0x174c28b4ab38b8e 0x2ade21883b0956b)) (q (w 0xd5a55cc5c70541 0x197c0064abb8492 0xc7454982aa8cbf 0x2af60ed82ae9527) (w 0xcaa55fc2d1066d 0x6ec150432b8662 0x2b0e12782aa9583 0x17cc1988ac58c3e)))) (q (q (q (w 0x92c1574ac78baa 0x1852564c2830562 0x18cc2c183411242 0x2b2e56482169243) (w 0xeba566c5b90bee 0x10c42c185ad0dae 0x2b3e26c85048daf 0x2afe1588ac9157d)) (q (w 0x1d3250fca1f0541 0x1d2c2ed474d94fe 0x1bbe377875d0c56 0xeb253fc2631241) (w 0xc3c4904ad19442 0xc141544ad3896e 0x185456bc1c515ab 0x1b0e36286c295b3))) (q (q (w 0x58256dc3050555 0x2b7619782a9049a 0xac256fc2450551 0x13642834ae18656) (w 0x2b4a572c38915c7 0x275455f4ae782d2 0x2756141829f1592 0x1db255fc5d515c1)) (q (w 0x17541584ae184ca 0x2bae2a7884095d3 0x2bb62c1838914d9 0x2bbe1418ac71375) (w 0x29a578c2650f15 0x172a579c04b009e 0x212c5354af58182 0x2bde56489ba94d7))))) (q (q (q (q (w 0x142457cca4f0c29 0x115257dc3890b06 0x1d3c3934afd88ba 0x2ac63158ab08e4f) (w 0x2b7e18e8adf06ad 0x2bfe17b82e7042d 0x2c0657f82491419 0x1462581c5c30c3d)) (q (w 0x1b143454b058b02 0x1e5c16288368d17 0xaec15c87aa960f 0xf0a583cb071613) (w 0x27043644b0b870a 0x24224e0c377079e 0xcb43104b0d8506 0x180a587c5f9042e))) (q (q (w 0xa7c55785c30ace 0x22da557c2f306aa 0x16e43124b118c56 0xdbc44c46238c46) (w 0x8ac0df462590fe 0x10740504b138066 0xe7e1b2839e8143 0xe622cbc5690b2d)) (q (w 0xda426f439986ca 0xe6e1b2839a89bf 0xe0a21fc367087d 0xd8c1bf438386c6) (w 0xe061b1838086ff 0x16621cec3650739 0x159c2be45998ad2 0x15fe2b3857e8afb)))) (q (q (q (w 0x27f258ac5d10561 0x15a453c49fd86c6 0x22fe07488be94f3 0x7222bac55f0ae9) (w 0x67c14041c9833a 0xdde1ae83768503 0x163a1c8c35f0721 0x158c26d458f8ac2)) (q (w 0x260e037898289b7 0x106258bc45b1389 0x148457244198322 0x291617e8a4495cb) (w 0x26e24fdc5d713f5 0x116c0ae49b98ace 0x2a560c78a9482bb 0x28524a2c4b31289))) (q (q (w 0x18d44be4a1588da 0x2c061a68b0092fb 0x2bb257dc52715f5 0x18a44974aed8a4e) (w 0x1b5e29386d69633 0x3232dc65b0019 0x196400646538ca6 0x2ee33780ba801b)) (q (w 0x90a105c69d0415 0x1a9c14042438d4a 0x196636e83ce8503 0xf3a337c6df079d) (w 0x1b941e7469d8dc6 0x1a963738410879f 0x11fa208c6e90821 0x1c1423f46a78e06)))))))) (q (q (q (q (q (q (q (w 0x136e38c84da88ff 0x16da36ec7410b6d 0x1d142db46df8e86 0x17c63ad85f08b6f) (w 0x1a92343c7610d0d 0x1d8435346a58ec2 0x2ee3ae80ba8d4f 0x1b7223fc75d08fd)) (q (w 0x1cec12146dd8eba 0x1b7e3a786de8487 0x19b2342c6c50d09 0x1d5c32c466d8d8a) (w 0x194e3ac86528cb3 0x19ba105c7590415 0x1d1c349466f8eb2 0x1b163a386c88d27))) (q (q (w 0x1b2a364c7470d9d 0x1cbc00646cb8e5e 0x19a63848668801b 0x196a340c7090d01) (w 0x1c2434e465b8e12 0x19ae35c866a8d3b 0x1a5a341c6b90d05 0x1ae435a46978d72)) (q (w 0x1a3e35c868e8d6b 0x6a35cc8650035 0xd9c00d43d987b2 0xd8e1b1801a86cf) (w 0x6a367c7f70035 0xd9400d435b86b6 0xda61b4801a86cb 0x6a1e9c3d30035)))) (q (q (q (w 0x204400d43df87be 0x1b9642e801a8dc7 0x6a373c8550035 0x21b400d46e9907e) (w 0x1c16438801a8e07 0x6a384c8610035 0x216400d47198f3a 0x1cee414801a8e5f)) (q (w 0x6a3a0c77b0035 0x641f1401b8f7a 0x4e00983e28033 0x136a00bc01707c5) (w 0x27ec15443e38342 0x1a8622d86a089b7 0x2c023a1c17112f9 0x154433047458686))) (q (q (w 0x1d1e3208a408cc3 0x13a237bc5210ded 0xbc0df474f834e 0x21a23abc2a1143e) (w 0x22a400980170032 0x1d6e2eb85168eb3 0x2b64567475d83a6 0x8c430247618b06)) (q (w 0x8840e1477b8afa 0x7542a689830402 0x6d414382a08f3b 0x1fde195894e8f7b) (w 0x204641583891061 0x2202414c5831061 0xa8241fc89b06de 0x20ba42ac2830366))))) (q (q (q (q (w 0x14c444d48598a62 0x14c429e887490bb 0x2196298889890c3 0xd9a436c45f08a9) (w 0x18021b3c5bd03a2 0x99c3be45bd8ef6 0x1d1419283568ef7 0x9cc54f474595fe)) (q (w 0x21c61ac835504da 0xd524bec31d06ad 0xd414e47458e8a 0x85c4fdca6f050a) (w 0xd641aa8a45048e 0x2c4c0a34a41955e 0x10b41d84a6f854a 0xfec116857c953f))) (q (q (w 0x180c302829d15b3 0x256a580c5b90b7e 0x256e3048605044e 0x2902589c5f30c41) (w 0x8b40df4a4185e6 0x170c14e829f006a 0xa7a58dc6090c0a 0x85a58ec28513f6)) (q (w 0x2c258fc27304da 0x12944bd4b2180aa 0x109421583ce92f7 0x129e25384ce9647) (w 0x2c962c084a10c39 0x2c9e4548b1f0f11 0x15d634e872d0ae9 0x12944bd88f5099d)))) (q (q (q (w 0xc7c156472d891a 0x2cae063844c9653 0x2cb629f8535112d 0x133a597c48d088d) (w 0x1fb2252c48d094a 0x129a598c31f0642 0x198c38644a7891a 0x242599c4cf0cc7)) (q (w 0x1ee2048c3f904e6 0x2b3a59ac779030e 0xfec3024b378b06 0x5c00c86e89673) (w 0x124449f4b3b8026 0x184c26585890bde 0x2c259ec97b0c2a 0x2c4a039c08500e6))) (q (q (w 0x15bc2d24b3f8c82 0x13642c185029683 0x25c04480a69687 0x2d1621584d4814f) (w 0x1ff2188c3110c25 0x2d1e0cd81a109ca 0x5125a4c5830b49 0x1a8c5914b4b8262)) (q (w 0xd441908646969b 0xd742234b4f86b2 0x8e411d861496a3 0x2d4e320891c8473) (w 0x2c4a375c6590dd5 0x19ec1e74b558666 0x2d66023850696af 0x103e204840f0a05)))))) (q (q (q (q (q (w 0x2d6e17982f10f99 0x2d625aec2f314b1 0xbcc4ff4b59808a 0x2d7c53888b696bf) (w 0x15942b0860e96c3 0xc242f788fe96c7 0x2d9e1f784e296cb 0x18025b4c4d916b1)) (q (w 0xe41b14b6b8ade 0x6400b86e496db 0x1b6c3a94b6f8026 0x2dce182861296e3) (w 0x268259dc84b1675 0x158c2714b7587ca 0x1ca43a84b778abe 0x2dee58e821696f3))) (q (q (w 0x96612c825d12fd 0xd4a12ec31d06a5 0x26b41d84b7d863e 0x13525bfc4d3135b) (w 0x17bc30949af935e 0x2e0e49f83091703 0x181a5bdc9bb16f5 0x291c0df4b858bee)) (q (w 0x3445994b8793fe 0x160430a4b898926 0x2e3631f891c9717 0x26825c7c22d13fd) (w 0x2e462f986050916 0x15a42b6861d1161 0x4f609e80ee9727 0x2e562e18ad90c05)))) (q (q (q (w 0x2cf24d6c9ad0995 0xe0c1e34b978b16 0x15ac26f43f187e2 0xf2401883c089bf) (w 0x27fc17f80ee9733 0x18f44274b9b9386 0x2e7e1298596973b 0x183a59ccb391719)) (q (w 0x2e1a47ac4cf11ea 0xcbc54d4ba195de 0x2e845c786029747 0x2e3e31f85f315de) (w 0x111a207c40f09a5 0x140a5d0c7210de6 0x103e20784050806 0xd7c1ae83a910a5))) (q (q (w 0x2e9e0e582aa974b 0x2ea61ba80d30891 0x1d4a5d5c4ad0fa5 0x3a44b44bad8e26) (w 0x206429285da975f 0x2ec622d89750bae 0x2d4006867701f9 0x3fc223844b004e)) (q (w 0x176a5d9c80f0fde 0x28ca5dac45b12ea 0x2a1c2824a3388de 0x2ee62cb861e976f) (w 0x46a5ddc2f31041 0x117c4bb4bbd80fa 0x38403686e2977f 0x2f0654681170236))))) (q (q (q (q (w 0xab25e1c5d51419 0x17dc5648bc5866e 0x172a5e3c2830b72 0x12c3714bc9887e) (w 0x2f3611382789797 0x1d1619085d50e89 0x16925e6cbcd0c11 0x1da430a4bcf8e72)) (q (w 0xa0c46582b097a3 0x2f5623985da97a7 0x2f2a36bc3890dad 0x12c4db4bcb8516) (w 0x26063218980936f 0x1941d7842f0ee9 0x2c1430a4bd780aa 0x1c2c1c488cd1032))) (q (q (w 0x12ac23184d31362 0x13742eb89b6960b 0x14ac29b8819102e 0xabc025811897b3) (w 0x26364c684ce97b7 0x134a5eec389122d 0x205a5efc5db175a 0x31c14c4be18a62)) (q (w 0x2f965d685da97c7 0x28e45f3c6410e89 0x6345d54be9903a 0x19045064bab97d2) (w 0x2fae485848897d3 0x1ed45198bed8e1a 0x20545d5846f0326 0x204c29e85da97df)))) (q (q (q (w 0x1ed43878bc112ea 0x11bc219815d09a6 0x20544108bab17de 0x14f42168bde97df) (w 0x2fc62498a6097bf 0x2eac5ef8bbd1025 0x2f2a5d5c19708de 0x2424483811b151e)) (q (w 0x2f2e51c84ad0fa6 0x2fbc3ba8bab1041 0x2740ad4bab902a 0x175c3e9877503ba) (w 0x1ed4156816b02ee 0x1b8c07080bd017e 0x45c54782a90096 0x2eaa5f7c1650236))) (q (q (w 0x2eae40a8bef0c6e 0x20845f7c6450bc9 0x2eac40f8bf38ba2 0x19407086e29757) (w 0x5ac0b787b50eea 0x2f045ef881297eb 0x2fd459984930f6a 0x46c08b8a8f018e)) (q (w 0x2f7e316846f095e 0x1ed25fac4931665 0x5940c98a2d945a 0x207c237862d17be) (w 0x208c3e984af17e6 0x20545d58321063e 0x33c2488a2a9757 0x205c1b7894d088e))))))) (q (q (q (q (q (q (w 0xe2c48588191522 0x28dc3868389070e 0x206c40787ef09a6 0x18a42f2494d88b6) (w 0x3741b889909457 0x1b824a6c42d129a 0xeac248848d070e 0x2a4440b836f088e)) (q (w 0x23044d588b91032 0x1c34385870f1216 0x6443ba842f09a6 0x4643da865500aa) (w 0x31c06d80dd022e 0x11b440d880f0fde 0x264646088b88757 0x134c548870b1032))) (q (q (w 0x11341b7842d102e 0x10b42694bdf88da 0x2f7c485870d17e7 0x253407d80f90756) (w 0x207c2e88a2b08da 0x203440a8171056e 0x6443ba43ab9756 0x134c3da84331782)) (q (w 0x242c389845b0912 0x160c30a87630ed2 0x18fc40c8823061e 0x20842f385e50a92) (w 0x174451583ab1026 0x20540b882b7103e 0x20542568bab101a 0x204c5eb86e28757)))) (q (q (q (w 0x2f0436c8a8f0236 0x11443da86fd030a 0x28b24a6c45b0d42 0x2c12516c165030a) (w 0x204c3ba842f0302 0x1b8c02a806d00ca 0xe145168a8f0236 0xc142f3851b129a)) (q (w 0x208c51c85c70516 0x28ac48382af0552 0x2cca4a6c45b0ba2 0x3843da849302f2) (w 0x45c02580c70dc6 0x28ac5e58a8f0236 0x572582c45b0ba2 0x62c3da87750866))) (q (q (w 0x25345828165030a 0x174451583ab0fa6 0x2eac40682b7103e 0x10cc2d743ab902a) (w 0x3a44b48820929b 0x17344114b059016 0x2c12515c6351456 0x12b45ee4b058756)) (q (w 0x46403e88131336 0x2a4440c81790926 0x2eae0c581169337 0x46a4cdc99b0fa6) (w 0x24da5e0c0650316 0xe244098bcb8a9e 0x206422d84ad122e 0x1b8c5e087d31522))))) (q (q (q (q (w 0x124c4cd80eb01c6 0x12bc497499b82f2 0x18fc4104bd7861e 0x1c2c4668bd71046) (w 0x179440985491032 0x111c2e8836f0bce 0x12b4267870d1216 0x205c0bc849308b6)) (q (w 0x2c143da87751336 0x266e40a83ab1016 0x3ac5eec0e30dc5 0x1f4c5d5cbc11756) (w 0xeac40587751336 0x2f7e21984d49337 0x116c225890b0e1a 0x2fde0bc8493018e))) (q (q (w 0xe244d780550231 0x2a442a788191026 0x160c40c49af8a36 0x18fc2a48bf99046) (w 0x205c1b788211026 0x242c2f28447135e 0x1ce428d85ad0e1a 0x10cc13384d50e22)) (q (w 0x173c2e68bf8935f 0x99c28d85ad135e 0x10cc26a87110e72 0x124c5fb845b126e) (w 0x2c143da881502f2 0x120c410499b9336 0x6640388118935f 0x28ca0ccca8f01d6)))) (q (q (q (w 0x242c5d94be597ca 0x245c4c6870d008e 0x11bc2498a391466 0x2f6a5d9cb0d0292) (w 0x120c5e9450f8a1e 0x242c28786e301c6 0x2b242568a330e1a 0xa0c2378179103a)) (q (w 0x1ed424981990fa6 0x1c3a0ccc339102a 0x6642568a331762 0x266c40f8bb30fa6) (w 0x20540bc83ab1016 0x207a0cccb050f6a 0x20540cc863b1456 0x120e31888228333))) (q (q (w 0x18dc40f450f9302 0x92413c450f8a1e 0xc6c0cb83530c46 0x2d4c40e85790e8e) (w 0x1c424cdc64105e6 0x187426a8581179e 0x17cc58085310866 0x5940cb8775102e)) (q (w 0x127c240899b1482 0x1904478856f07f6 0x124c40e82f316a6 0x266e40a846f0f6a) (w 0x5dc3e98bab0ee9 0x266c4104a2b82d6 0x66440688150a1e 0x266e1d5880b160a)))))) (q (q (q (q (q (w 0x2a960758aa50231 0x2a9437180e31285 0x146c5ec49439776 0x135438789750bb6) (w 0x1b43ba8813085e 0x2a96237811900ca 0x2a94063846f1665 0x124c2878a2b1286)) (q (w 0x664406899b1472 0xeac4058b050f6a 0x28fc580450f902a 0x20843228bef05e6) (w 0x664406850f103e 0x140a0ccc3ab1016 0xeae1c488b9164a 0x12b4287cb0d0fa5))) (q (q (w 0x2ae427a49439472 0x28ae03b81129337 0x176c1418ac117c1 0x1164267870f12ea) (w 0x66423b881f0c6e 0x250c5158165102a 0x25a43da4aa5902a 0x2a94582c4931042)) (q (w 0x2c1440a4aa5902a 0x2c9620f83c4960b 0xdda5d5c06d0225 0xa7a5d9c64f0d8e) (w 0x2eac37182871776 0x2f3e05086269777 0x194a552caa51775 0x1ac4223844b004e)))) (q (q (q (w 0x3ec38682c71216 0x12b44c684cf01f2 0x2a940b2818d0fa6 0x3fc40787ef0672) (w 0x207c31b828f08b2 0x2c1440a819908ee 0xddc1e58390858f 0x1b3436385310a4a)) (q (w 0x9c05a86530c9e 0x25d4223844b0bb6 0x1c3438780471216 0x1fbc4c684cf122e) (w 0x5941d08815101e 0x2a9623b881f08b2 0x20742ea8ac9135d 0x26bc5d889d4935f))) (q (q (w 0x1dd40c084cf0e1e 0x250c552811300fa 0x207458282c7101a 0x11dc40f863708b2) (w 0x133a163c8150332 0x1c3431b81791286 0x1ed4249844b1216 0x11dc40f881501d2)) (q (w 0x66422c82c7018e 0x2bc04880a8935f 0x1dd43e983c5012e 0xe140bb816b083e) (w 0x1ed422884cf0996 0x1dd40bb8bde8123 0x1f4c1938161012e 0x2442508a39095a))))) (q (q (q (q (w 0x230438689af101a 0x112c28d86ed1216 0x1ed43718493177e 0x44407580e901c6) (w 0x18dc16380c7021e 0x11dc40f8459102a 0x2f845df40a98332 0x8a41db80c709ee)) (q (w 0x2d3c05881130462 0x1904139808700ee 0x188410b86e30142 0xa2c027824d0c4e) (w 0x5842e185c70512 0x1f4c0c68909120e 0x28e42568b310baa 0x205440e84a10956))) (q (q (w 0x772043c477103e 0x56c156824d0bae 0x5ac3e9831f0552 0x38405e80bf0f6a) (w 0x149440c40bf8dc6 0xc7c15482c783b6 0xb1e1638052876f 0x2c7c4d7c0890161)) (q (w 0x2641548317042e 0x5bc3ba82c7009e 0x2fc04883b70fa6 0xe1420f83c5006e) (w 0x1c3422884cf0996 0x146c376890b1182 0x31c0888bbf0896 0x11dc40f8459103a)))) (q (q (q (w 0x1b3420583908123 0x37446686530c2a 0x133c59980470e16 0x208c0b789eb131a) (w 0xc1418f83210fa6 0x1fbc27d85d7055a 0xbe43da4099901e 0x2efc06d8821017f)) (q (w 0x16ec27a88170a3e 0x265c18e81bd055a 0xa2c40581dd041a 0x176a163c8190dc6) (w 0x23344ba861509fa 0x133c48b870b0e1e 0xc7c41187d302de 0xb1c1548aa3060a))) (q (q (w 0x1f43ba80991032 0x2cc14583bf0776 0x202c1d086e30226 0x11dc40f80911756) (w 0x2460488a2b08b2 0x64c2678bed0f69 0x2054043809102ca 0xab2043c80b08b2)) (q (w 0xd4440e8b1f0512 0x89c30340918326 0xab44cb85c304f2 0xbe404883510552) (w 0x1d342d340918326 0x15bc29285830bb6 0x16e42eb86071032 0x190412b88230122))))))))) (q (q (q (q (q (q (q (q (w 0x18dc22c835506a2 0x24fa048c2f90326 0x184c205858b0bde 0x230446684510c2a) (w 0xdac59581468133 0x137451284f10456 0x14c440c88170af2 0x1d242ed851b0a4a)) (q (w 0x203c3f780990dda 0x208c51c82191036 0xc7418b8321042e 0x64c17c8091060a) (w 0x124c24688210f6a 0x18dc043848b0922 0x2a440582b7101a 0x205440e8477103e))) (q (q (w 0x1852043c19908b2 0x1d4c4668713172e 0x14f431885db0e92 0x206c40787ef0123) (w 0x85c10c8305085a 0x12bc18e881d062e 0xc84411831f0fa6 0x19144ad8a848153)) (q (w 0x207418e80a9103e 0x11e2054c2f90326 0x64c17c83550c8a 0x116440a80a9058f) (w 0x10b404840a99026 0x1ac45c0820a8123 0x18542c580910592 0x18c4265870b119a)))) (q (q (q (w 0x85c41184af0432 0xc7418b83210fa6 0x122c1638305063e 0x203c3f7881d0152) (w 0x66422c80ff1036 0x21c409842d0672 0x43c55640a9902a 0x207c405864516ba)) (q (w 0x203c3f780910912 0xc5c10b82191036 0x1c34485831d103a 0x1164216816b09a6) (w 0x18c418f87d3095e 0x2461908823060a 0x208a163c5d908f1 0x133431881650e8a))) (q (q (w 0x28e2164c81d0996 0x1c3416484a11626 0xac440584891216 0xb1c40f86450ba2) (w 0x2a43da80910926 0x204c216819908b2 0x2f3a048c815010e 0x24441040a98b86)) (q (w 0xb1e17a83508123 0xb2604e841f015d 0xede24980db14c1 0xc9c3ba816f0fa5) (w 0x59440e83551486 0x13f64608afc877f 0x11341d880c70cad 0x150c40b836f085a))))) (q (q (q (q (w 0x26944d588b91032 0x184c3b187651216 0x178c411851b0c6a 0x1ac62dc85eb0be6) (w 0x150c40b836f1341 0x22e440c85cf0bc6 0x1d36386870b1182 0x20544bac42d0995)) (q (w 0x21c409819908b2 0x1814245874d0c7a 0x66422c88150d62 0x24440680871026) (w 0x21c0cc8479060a 0x28ae2458b328d63 0x244406863d1029 0x122c3a689749487))) (q (q (w 0x170c533474d8c0a 0x116440a8a430e9a 0x1ac404388130332 0x1ac6043819908f2) (w 0x25d615b8a591015 0x17dc2f98a2d066d 0x202c125863d0e9a 0x203414f82ad055e)) (q (w 0x18f43a64a2d8ba2 0x207c4068a2d0b86 0x2054358810f12ea 0x21c409819908b2) (w 0x1cd2358c091101a 0x205c2d2836f1342 0x85c2bc863d085a 0xcd4245851b0b02)))) (q (q (q (w 0x178c30e856f065a 0x2e3431087d30c0a 0x28e425685f30b9a 0xcb62508459103a) (w 0x207c15b89431015 0x66440a86b1065a 0x24440680871026 0x21c23c8198865b)) (q (w 0x1cd65238bdc8d63 0x1b8a3a6c17902b9 0x1d343da80e101ce 0x134a39ac7351016) (w 0x24b438987d302e2 0x166430a841d0ed2 0x3142e285130b02 0xc14411880d0252))) (q (q (w 0x44c0388774818b 0x139a094c1650302 0x14cc4bac44d052e 0x144c26e881706de) (w 0x184c30a85b10b02 0x1c2c485871d119a 0x1b8c09484d30e1a 0x202c3a687b5018a)) (q (w 0x41c0ed8735053e 0x7141258afb1032 0x116415682af060a 0x208c51c8091101a) (w 0x21c409842d0332 0x6140b040c5902a 0x1664187841d0fa6 0x1604153824f0c2a)))))) (q (q (q (q (q (w 0x20641c285130a2e 0x230446688b9162e 0x1d343da85c71046 0x4a621682831016) (w 0x41e28981070a29 0x16ac2c085831032 0xcfc24586070ade 0x1c2c39984d30996)) (q (w 0x3142e185c70252 0x18a4048880d08b2 0x208c51c85dd0bbe 0x1ac421681990c7e) (w 0x20540438813065a 0x160c37f8bd0818b 0xcbc26d41299172 0x1664260820d0497))) (q (q (w 0x24f2153c1070836 0x22e409488c10676 0x1c744ba433f885a 0x59408944c19216) (w 0x1c341d884d300aa 0xa7c40584c10daa 0x76c1b785330e6a 0x135c26e82af102e)) (q (w 0xcfc40c82a70b8e 0x208c51c842d018a 0x1ac431f85df0bba 0x205440e832d0c52) (w 0x21c409819908b2 0x134a062c091101a 0x299a153c171095a 0x14cc260432d865e)))) (q (q (q (w 0x206426e881706de 0x1c3438588c11172 0xcb43e984ad054e 0x20743a687b513a6) (w 0x66423c80c508b2 0x10b4048880d0c7a 0x171c40a80871026 0x250c45c44d789ae)) (q (w 0x27bc40b84dd1032 0x1c34385890b1182 0x1ed4249817909aa 0x116426b880b05fe) (w 0x203431e80c50332 0x21c409842d0122 0xcd431044d7902a 0x17cc2e6863f0fa6))) (q (q (w 0x16ae2508a39095a 0x93c28b8a351045 0x173c2a181070b26 0x23042d588b91032) (w 0x202c26a89bb0e16 0x2074249848902f2 0x150c12981068bbb 0x207419f881909b6)) (q (w 0x203431e819908b2 0x205404388130122 0x93c15446b18ba2 0x18fc49ec61f0e6b) (w 0x1ac441185f30656 0x274c18085ab0ba2 0x116440e85dd0f6a 0x18f40cc8479018a))))) (q (q (q (q (w 0x204c2168091101a 0x135e26b8815010e 0xcbc41187430fa5 0x136440c84db0662) (w 0xc0440584c10b62 0x124c3da82ff13a6 0x205c1b7853313de 0x116440e890b09ae)) (q (w 0x2444068199018a 0x20540438813085a 0x274c180824a89af 0x132c40c84930f6a) (w 0x1be4062881d1172 0x135c38682a70fa6 0x18f40438813085a 0x66422c8091101a))) (q (q (w 0x1d343da424b902a 0x16ac4dd89d31016 0x207431e842d0496 0x2444068813102a) (w 0x6640438479018a 0x24626086f8810f 0x31607380710225 0x6662a184dd09e1)) (q (w 0x2b0a043c0871041 0x2bdc14f424b84a6 0x1744410881d0506 0xad440582c3103e) (w 0x291a26bc0870f2a 0x207c2e8881d15ee 0xad440588210586 0x1ed22d5c0870f2a)))) (q (q (q (w 0x16ac37180e517ea 0x5fc26b80c708e2 0x21c3ca82b51016 0x17760ed8a548b57) (w 0x31c238817f1665 0x1412358c0870f2a 0x160c28e8611149e 0x7140ed881909b2)) (q (w 0x208c30385eb055e 0x205c5c38b8f045a 0xc1414185d1103a 0xf1440946e3962a) (w 0x1c4c269841f085a 0x13b42778bd70ed2 0xb4c19486070fa6 0x2b2415782170096))) (q (q (w 0xcac411828300a2 0x177440c881d0372 0xa6c358848b0dc6 0x1744141805102fe) (w 0x202c5cd8471162a 0xb0c40f8821056a 0x5400780870f2a 0x135e31e84d70b56)) (q (w 0x2b1c286841b0b2d 0x17541908be91626 0x2a0c41085ab9546 0x18a431b8283103e) (w 0x1b8e3918ae48d63 0xaa4127850d0b2d 0x2fa4589841b0bc6 0x202c15e881f1042))))))) (q (q (q (q (q (q (w 0x1e5419085d50d62 0x18a426b880d010e 0x164c5818aa28d63 0x2c7c38a494383b2) (w 0x1dd43da82e585ca 0x5f40b983bf0fa6 0x21c3ca881d02da 0x21c2338794877f)) (q (w 0xc6c39a8be888cf 0x173440e82f715fe 0x160412b85a692eb 0xc843208be906a6) (w 0x1c4439c856f0a36 0x2e3446e848b099e 0x1ac42e685e312ea 0x119c4108641077e))) (q (q (w 0x202a1dfc4d7101a 0xefc40f82bd14e2 0x135c40680870f2a 0x1d243918bb6877f) (w 0x1d9430785b10bb6 0x20642928583176a 0xa0c31682ad0bae 0x162c2f78b4c8d63)) (q (w 0x18544bd861309a6 0x1d243a988cd0e26 0x6e440b85310bb6 0x1f4c10b816d0432) (w 0xc1418f831d062e 0x1fbc40e8b5f0d62 0x135c406881b101e 0xefc411862d08ea)))) (q (q (q (w 0x21c3ca82bd1016 0x41a358c81f1042 0x25d62e7854309ba 0x153c28183891025) (w 0x16c42e885e30a36 0x28b632285830c1e 0x290e2e785430bc5 0x28b63228a2d1032)) (q (w 0xefc411851b0ec1 0x1ac45168817149f 0x135c40683bf1046 0x112408489ac954b) (w 0x1524409842d06de 0x178c28d8aa51032 0x191451688170ba2 0x242c39188cd1042))) (q (q (w 0x1e54267870d0e16 0x208c26b880d010e 0x262a084c6b1077e 0x134c5bf870b020a) (w 0x11260438795085a 0x262e39188cd149d 0x197a224c51b0891 0xf3c22a80f301ee)) (q (w 0xe1c4a286a4935b 0x1122352c8c10b12 0x11ec2f4444986de 0x28b63228820928b) (w 0x135c4068087128a 0x112622483a10d62 0x114c527c9050a05 0x25142a1881888a7))))) (q (q (q (q (w 0x134c38588c11172 0x112440b8a2d085a 0x135c40680870742 0x2c7c1ac44498d62) (w 0x10cc3ba4945832a 0x134c30285f7128a 0x262c3da870b05f2 0x152440b88190926)) (q (w 0x20742e885e30a9e 0x122c35884d7101a 0x208422488130212 0x1ac426b880d145a) (w 0x4241df84828213 0xefe49885a48213 0x1ed451682e51529 0x1f4c0be877502e6))) (q (q (w 0x1e54233810902da 0x135c406881d010e 0xb9625681098d62 0x17e2224c5cd1625) (w 0xcac31186210496 0x1f4c1998b1488cf 0x207c15a880b05ca 0x21c3ca880d0586)) (q (w 0x14841b7896285cb 0xb9451c448389b2 0x2c7c1a842e58212 0x28e408444d7831e) (w 0xc9c58988208bf3 0x42425084ad0fa6 0x17e42e682e50c86 0x1ac632186208bf3)))) (q (q (q (w 0xc7c41184af0fa5 0x2ba451c47758642 0x207c15e880b0eea 0x1e5408482e50bf2) (w 0x230422b4087810e 0xb9612486228213 0x13f608584fd0cf9 0x16e42fb822d1595)) (q (w 0x17e64ff86050c12 0x188e4ff831712b9 0x5823bac6d3075d 0x11323e9c2a9009e) (w 0xbec35749319512 0x262e13385ac85f7 0x1392043c0871029 0x267a516c4d90a3a))) (q (q (w 0x354226499f80ea 0x2a262c089749473 0x217c50b861510b6 0x2a9609486d90ed2) (w 0x18d42498179099d 0x252a561c45b0956 0x23044e24ac78c8a 0x282a574c7491597)) (q (w 0x2bde1ae835f0a7a 0x174c2c883930a25 0x14e629c84e68727 0xeb257dc1b50549) (w 0x7ac28a4afd96e2 0xd740d385389607 0xbe4302453986c2 0x2d360c68116960b)))))) (q (q (q (q (q (w 0x11bc5a7c49316a1 0x2dc60c988570f76 0x23ea582c6411609 0x2b8c42f4b81818e) (w 0x17cc17b860295c7 0xac08a4b978af2 0x113208ac0e7028e 0x116c42b4b9b8dda)) (q (w 0x62c03d81129757 0x112631f84489763 0x5525dbc193022d 0x11b45054bbb82ca) (w 0x28e2505c35d06be 0x15242f14a3986ba 0x18745cf8620979f 0x146c2f14b9f8b9a))) (q (q (w 0x251e23b894697a3 0x176a5e9c06b0405 0x2bdc29e86db0ea6 0x2f6618c835095ef) (w 0x2ad25edc165099d 0x2ad61ca84dd03aa 0x176a5eec4dd09e9 0x2bf61ae835f15fa)) (q (w 0x27ba5efc7291685 0x152c2f34bed88ba 0x2fde1108a2497eb 0x2a925fcc2630b59) (w 0x214c37e86ff085a 0xd7c22c847708a2 0x230c5d24aa58956 0x10b423188b90a4e)))) (q (q (q (w 0x2043ab4bfb90a6 0x1ac03a835a8eaf 0x2d3e4858b4e97fb 0x12c27a802f06b5) (w 0xab415485c70516 0x2ffe07187bc86b7 0x12b44378b0d0fb1 0x2e041504c018956)) (q (w 0x3004160880f036a 0xd7c15b88270506 0x2d3c37c4b8186ba 0x22fc60087bb08a2) (w 0x2d3e42b835f0506 0x1f64191c35b0645 0x23ec2ea8321095a 0xd7c35080db10de))) (q (q (w 0x1754191435b86ba 0x12b443787d91662 0x31c08b43238956 0x1eec0c988fb1807) (w 0x2d3c413835d06b6 0xd7c5c0883d0646 0x802191c85708ca 0x1b408d435b83a6)) (q (w 0xc8c49b88668f77 0x21bc2558bfa8647 0x1794435863f10ae 0x2a442a7885f0ba2) (w 0x2cac08c48fb8646 0x2bf43a580551216 0x11ce239835d17aa 0x20f2595c63710ad))))) (q (q (q (q (w 0x45c5a7cb710582 0x1d2c485844d018e 0x203c595845f0bb6 0xc8c28d835d0aa6) (w 0x11ca5b8c8fb10ce 0x214c433851b1656 0xc8e47d8b710646 0x11ce431832b09b5)) (q (w 0xb044138a711079 0x18dc57b48fb8576 0x11642a2885310ae 0x11cc0d884f496e3) (w 0x23ec4074b8189ba 0x23ee1918b711702 0x664239822d09e9 0x137447d88670a86))) (q (q (w 0x136c1828aa491f7 0x215c2f1822d0c52 0x218c2a1819909ea 0x21bc26e85d70646) (w 0x14fc4074aa591f6 0x160428a85db03a6 0x1bfc3a487690c2a 0xd7c4e284ab1182)) (q (w 0x116431b84dd0bae 0x219c47d886f0646 0x136c1828857154a 0x13c427a822d10c6) (w 0x2bdc42b4b7189ba 0x1514429862b15ef 0x21bc552886716e2 0x23ee191845911f6)))) (q (q (q (w 0x18e03186690d29 0x1b6c334ca0b10ad 0x2cac5ea8753154b 0xccc3ec4b718a56) (w 0x16042f985d50c4e 0x21ac43784a1095a 0x1c8c4e284510a06 0xd7c2ed87491182)) (q (w 0x18dc5c0c52506c2 0x217c191845910ae 0x7142834c0591f6 0x21bc3ec8723120e) (w 0x282c25584ad0da6 0x215c429852717f6 0x217c602886708ee 0xd841af832311f6))) (q (q (w 0x15bc467886e8647 0x27bc27189c50916 0x21ac485871d1182 0x14cc50586d50da6) (w 0x216c1b0835d06be 0x18fc2f248cf88b6 0x217c5ef86fc91f7 0x179c4378549138a)) (q (w 0x216c1af886b11f6 0x233c429845b0ba2 0x2f7e28d85e69417 0x233c42984771416) (w 0x2b8a5fdc3230ba2 0x241c40781c503a6 0x12b441387d90a72 0x2714228886f1802)))))))) (q (q (q (q (q (q (q (w 0x1d2438e88c10e46 0x14c431b85db0e96 0x2fec43384650a73 0xc8e191885b06be) (w 0x1f66271848b16d5 0x176a571c2930db9 0xc8c42b4b6b96f2 0x2de60e982ae8647)) (q (w 0x2fee3ae85c7055d 0x214a552caa510a5 0xeac42f48cf919e 0x18fc2f985e30a86) (w 0x271443788cf10d6 0x17445d5836106be 0x215c552872b10a6 0x1bf436c86688757))) (q (q (w 0x282a1d5c8530756 0x19a642b83ab08ee 0x19a4467c4771795 0x17445ef83ab8756) (w 0xd6e1ad880e8cd3 0xe044fe853b0062 0x217c28d832310b6 0x19a423b88530a4e)) (q (w 0x15041ad43818756 0xd6e28d80310072 0xaa41448253042d 0x218c0e981b1055e) (w 0x27f42a0880e93fb 0xd6c1bf83f709e6 0x217c1c0897509ba 0x11dc42b88530a4e)))) (q (q (q (w 0x17441d5851b0cd2 0xaec413435b8646 0xd6c43384730372 0x2eac1af8ae88703) (w 0xeac29f85da8757 0x18dc5d5838110de 0xe0642b835b10ce 0x20f44ff8ac90df5)) (q (w 0xe0415d82c1104e 0x175c1ad886710c6 0xa2c5fe82008703 0x74c28a82af13fa) (w 0x13742eb8381101e 0x2dc41dd88528703 0x219c19181170226 0x2cac2ed432386b6))) (q (q (w 0x2d3c19143ab9756 0x1d2c485844d018e 0x2eac1ae852d0756 0x2e02191c35b10ce) (w 0xd6c43386371756 0xe0642b838110be 0x161c0e4843100c5 0x1b6c2818507174a)) (q (w 0x2bf43a487530e46 0x214c42f8b2b17aa 0xd7c0ef85530a8e 0x3fc1b08009000a) (w 0x146c1ad88671756 0x2eac57b40058702 0x217c595854510a6 0xe04002880f0646))))) (q (q (q (q (w 0x14e2002c35b10ce 0xd6c4338bab06be 0x462002c00510b6 0x1442b40098eae) (w 0x1415e879a800b 0xc8e2ea865080c7 0x21fa1adc1b51385 0xfdc1c1438188ba)) (q (w 0x16621d5c3c11732 0xa1414e44738492 0xe3458b4539836a 0x19a613489288ca3) (w 0x10023abc5d70555 0xdc1c1480f8b9e 0x12240b589e490a7 0x7841d648578926))) (q (q (w 0x276242dcae50712 0x18c44f6485f8bae 0x276617f87b89253 0x140c283823f0391) (w 0x27f626e875c93db 0x2e124d1c17f1345 0x197a505c21713a6 0x1c62552c0cf01ba)) (q (w 0x1ea400980170032 0x2bde1958bc295d3 0x180411882d1042d 0x11942674afd8c0a) (w 0x5bc2694b2b8c76 0x3ac50f4b4f885e 0x45c03e847896e3 0x151c4fe4b818226)))) (q (q (q (w 0x170417c860293fb 0x95420e8596970b 0x2a4e2e18a9284ab 0x11525ccc4030721) (w 0x116c25585b70dfe 0x2d5a2dbc1a1033e 0x124424680fd0b12 0x1c2c3b284cb0c1e)) (q (w 0x67c39f86df0b6e 0x1fd40d0800b000e 0x16de3a184ab1002 0x147c3f7835b0ff9) (w 0xbf440346df8a5a 0x2eae0758ac0974b 0x2b225e1c2bf0f25 0x6b45c74bcb8ba2))) (q (q (w 0x2f2c4dd829d0656 0x2bd25eac2831006 0x1b3c26f8af585a6 0x6b40e881d3042e) (w 0x2f7e2e882831006 0x1fec25786311711 0x59c5e38bef08b2 0x17445ea88090292)) (q (w 0x38c3c980e50f66 0x26ec14f8a470d9e 0x1f4414188031796 0x1fcc322831f0c06) (w 0x1b3c0718793057e 0x2f7c5bd822d0fde 0x291c14f85d1055e 0x200c5e589bb053a)))))) (q (q (q (q (q (w 0x43c09e41678506 0x19145f783590bf2 0xa7c52385d11006 0x291c0774bc78506) (w 0x2cca5fec283053e 0x2b3a600c4590956 0x98c2c18433126a 0x124c6008bc10ee6)) (q (w 0x2ff43fd863502f2 0x148c063819d0f66 0x1ff43f781db0ffe 0x545e383370fe6) (w 0x27ec5bd822102ce 0x174440482af17be 0x26ec14f8a47053a 0x2f5414188031796))) (q (q (w 0x24d60748bc28ee7 0x545e387f30ee6 0x1fbc5bd822102ce 0x291c2e882af17be) (w 0x2f2c4dd829d053e 0x1ffa0b3c2831006 0x24d414f47738b06 0x6e410b83170fe6)) (q (w 0x26ec14e81b50fde 0x59c14188031796 0x1c2c4668bd6926b 0x11b40ed84cf0ffe) (w 0x1fe415784af0926 0x38c46787fb0d9e 0x24d43d981691786 0x20243e887f30c66)))) (q (q (q (w 0xcac3f78329062e 0x59c0dc81b5042e 0x26ec523829f053a 0x174414188031796) (w 0xc745d34167962a 0x2bc09d80aa82d3 0x6741c485068157 0xc14533413b8342)) (q (w 0x59e0b38806926b 0x1ffc4fdc5830a09 0x66c1b784e696f7 0xcac1554bc38342) (w 0x200c1508a1f03de 0x2dea5e3c5d50506 0x1c8c5e187f90a9a 0x176c3a587490e3a))) (q (q (w 0x146c0d0819d08de 0x6d43fe8bcb8c5a 0x2d7c0f78aa31012 0x59c4028283100e) (w 0x1d2c38e8bc297ab 0xb0c3f94bdf8bb6 0x59c4028bd517fb 0x30160e882ae9803)) (q (w 0x2f1c07180eb0d9e 0x2dea5e3c2830baa 0x1ff43a485470e46 0x2f1c4048bcb0bb6) (w 0x18ec2378c010f26 0x6840ce8bd50fe6 0x11be28d8167100a 0x201423782c10fdd))))) (q (q (q (q (w 0x124c5df4b7b82ce 0x2f1e45f80c70f66 0xa0c5bd87f316ba 0x18b43c988070a36) (w 0x15625bdc167100a 0x2afc15781b903b6 0xa7c14e80e30d9e 0x59c1418803143a)) (q (w 0xbf455f4bcb8baa 0x1e4c5bd88091796 0x2dee23788071006 0x2dea2d5c6410b55) (w 0x201423787ef058a 0x2f0c3fc446f82ce 0x3ac42a4b7b8ffa 0x1d2439189fa90ab))) (q (q (w 0x11bc3fd4bcb8bb6 0x1c742b78b4688df 0x176c245874b0c0e 0x147c3178bbf100e) (w 0x6d431187fd0fe6 0xaa410182010536 0x1b3c22f81d100d6 0x200c06380e301d6)) (q (w 0x16e42378167100a 0x175c3ff85d51012 0x18b425584d297ab 0x11640b2841f0ff6) (w 0x2040048113078a 0x141c1b587f9070a 0x1c8c38984e70276 0x1d2c3a487530e3a)))) (q (q (q (w 0xa0c0d0819b033a 0x1b7c2ea880908de 0xd6c3fe85d70ffe 0x141e0b3880517aa) (w 0x116423480090ff1 0x30060b388050506 0x1fcc603cb5d100d 0x30042ed862f1813)) (q (w 0x2f541ad86df0a0e 0x17544048167100a 0x2752283c5d70ffe 0x6b455f8217062e) (w 0xac456488031386 0x3ac36746df8a0e 0x74436f8bd581c6 0x141e1418507055e))) (q (q (w 0x6d410b84df1405 0xa7236fc803035a 0xa72600c28305a2 0x1b7c6008217174a) (w 0xac456488030182 0x1b7e14182af03a6 0x300410b82231439 0x1b3c0d9802d040a)) (q (w 0x2b2415881d10dbe 0x11bc1418803055e 0x6840ce8bca88df 0x18ac3fe851f08d6) (w 0x1e4c0b38805036a 0x1ffc2ea88090a0e 0x25aa235c46f0bae 0xa7437d846f863a))))))) (q (q (q (q (q (w 0x11ae141880308d6 0x1b7e40189bb100d 0x59c402846b17f9 0x2012235c5070f26) (w 0x141c3c981670586 0x1fca235c46b1812 0x11ac3f78c070582 0x2012283c167100a)) (q (w 0x29f25d2c16708be 0xb143c94a7d83b2 0x2ff618e82a89797 0x59c40282c10fe6) (w 0x2f2a600c46b0fde 0x141c60081d717aa 0x11ac3f78167100a 0x2f2e2b784e48a0f))) (q (q (w 0x296415781db17a9 0xb043c987f30df6 0x14b43ff85d7058a 0x59c40282831006) (w 0x14b6283846b0fde 0x14b41418bc7180d 0x1fcc3fd82c50f26 0x201423587ef0582)) (q (w 0x141c36f446b82ce 0x2afc31688088a0f 0x17ac301822d0ff6 0x122c22586ed0e7e) (w 0xa7c14e80c70bf2 0x684401819f100e 0x2e9423586290506 0x59e0b388050a0e)))) (q (q (q (w 0xd52235c1b91449 0x6b40ff4507831a 0x17e657c85048a5b 0x27ea36fc3f706fd) (w 0x178a0cec1a1033a 0x6345ec46fb8c86 0xb8e171853893f7 0x1b3a57cc06b0225)) (q (w 0x44c15780750516 0x2e962eb81d315f2 0xe7657c83a1073a 0x11a42958b6b0275) (w 0x2f1e2c085a496d7 0x2f0a5eac5430ffd 0xa24155497992f2 0x59c15e87f09787))) (q (q (w 0x30060c9835497b3 0x64c4edc9db0cd1 0xd62603c8031326 0x18ac40449db93b6) (w 0x1fcc31488030e8a 0x1d160b387f1056e 0x64c3fd84890f65 0x1fc415b87f30e8a)) (q (w 0x117c403874582ce 0x2f7a604cbd90f26 0xadc3f945378a6e 0x1fcc17c8c0697bf) (w 0x1fc415d82b70fde 0x8cc2be4c0782ce 0x27f43fe43fd87fa 0x14dc1ce8c0b8ffe))))) (q (q (q (q (w 0x44a1cec45f16d6 0xe743fc85378102 0x44c0408478873b 0xe744024b6b822e) (w 0xe7415d87ee873b 0xe7640281670fe2 0x2d12606c18309a5 0xe743c94b458922)) (q (w 0xe764028c0917b2 0x59c3f8819317bd 0x59c15b87f097bf 0x18544c18772981f) (w 0x12ac182834908f2 0x1ac40482a90236 0x301c3f7864103a2 0x1b3c60787f30576))) (q (q (w 0x2f7c1ce80e701c2 0x30243fd84890f66 0x201c4668bd90f26 0x201422f81670fe2) (w 0xddc36586b2873b 0x122429e853105c2 0x113414c83eb0ff6 0x66c001819f0896)) (q (w 0x59c3f88209040e 0x14945d287fe8007 0x31c06d87b30326 0x1fcc3f787930006) (w 0x176c15b82bb057a 0xe22f81670fe2 0x1fc415e87450f25 0x1aa43a4800302ce)))) (q (q (q (w 0x201422f8807073a 0x81e31b87fa8007 0x1fec3e884ad1465 0x1ecc4ed8165031a) (w 0xaec3f78803180e 0x59c3f882bd0f26 0x14c41c28c0a8413 0x1fec4048b170a4a)) (q (w 0x36c14c439d8c82 0x301c10487b305ae 0x1fcc3f78793073a 0x176c15b82bb057a) (w 0x2304386874b040e 0x1bd4376890b0cca 0x67c402845f0006 0x59c3f888070336))) (w 0x7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2031651),(2,1253443),(4,68916741616796748334964884),(6,14794586003383372529668),(9,1053962173398220933),(11,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(40,135253286338695),(49,8120721461),(57,62871559003799854209179781),(67,1376296),(72,103669226409639227658108981),(76,4605278129172081800483877094075854876968321058),(80,131401304367238),(83,435807185773826451725500874887),(84,631423777164660390964994629766),(85,62870636581021727692275848),(93,15384809751750262292499),(95,9334921799940239065116),(98,720662262310903941),(131,75264709141079201391853665),(132,227055057289238),(138,66498889919009148548358277),(142,9187383865151929393300),(148,38690312164586950058647614),(157,1612345848116092963),(158,8154186043692512592004),(174,4722803376017522294813),(179,1482787),(180,1107991623152033961),(204,1121526065091354820),(206,1612358492567167011),(228,1324083581899038726),(261,14499618255385133416482),(284,14093889002891697856559),(289,128452426897000134244352014),(293,135255970693295),(298,16040902799),(300,122105418783587037975224354),(302,1153027620096835759),(320,1819486138784964626),(339,106390194929467784755159071),(340,1556646),(344,16510337205),(355,7121298993149721706653),(356,53199193144132843315724369),(369,1031430430090764457),(370,9445881505702812721327),(372,1053946228801650845),(381,125906229502109),(392,115457138711704185023717407),(396,1053948428495978655),(397,1148546560793501868),(401,1148555359906676895),(405,140203437580460),(406,136901144469663),(415,316951037252296294881447977025),(429,125906229469332),(433,108311694327940),(434,109411205955716),(435,116009819324548),(436,124804368744580),(443,11953940561512800755716),(447,112163609419908),(448,16913072217),(449,125358017388676),(456,12027736546106405347334),(457,9408884439714182586569),(460,126457663258823),(461,113263121064070),(463,126457663250566),(469,71637415128356456089854150),(475,3579091737046694469654),(479,14130782481694208098384),(487,15053020595190753755202),(489,112709740839044),(492,113809252466820),(495,120406322233476),(497,1837524729771876418),(504,70126110225834137407783044),(510,15906668685),(512,1121531562716373145),(519,59490092536499556629272611392586375200),(520,126941269766614630185615374),(522,138548934877277),(524,7674552683927042113669),(543,14631461010),(548,1148557009912316094),(553,272378244514564324466952290326),(563,77380661402828025145737388),(565,9335097462319832539309),(567,12953444521),(569,139654017433777),(575,15385134048311526514714),(577,3800484191129942917140),(578,139652943691931),(580,1531277205525930013),(594,106390195064580722116984864),(595,106390194929469434559201311),(608,126034354072509867390173237),(619,70729281746455554384191633),(621,128658364154028),(623,15436906723),(638,232759326447051777217921187848),(643,9445602264933595340953),(647,1148517422056407070),(648,103670111835338168452448336),(662,8560104498502420471974),(667,905316444572688532),(668,1031427681311695017),(698,269902968788186869195566759980),(701,107598235323386771133603881),(702,130307430383788),(703,138554371571884),(711,13503584176538181550126),(715,131407076245678),(716,139654017433774),(725,1148557008838336690),(731,2596462902913208863812314059792408),(734,9445872513899271258316),(740,17114218662),(750,1121523316177813639),(760,1819523526945357882),(764,2596462899286689726949350430982182),(776,14093884496543895527486),(779,7748766872050519959116362566647870),(785,8633945526240131063985),(786,138553767559237),(807,14351864145614343290884),(808,1540300898462081103),(809,14499438098204019703812),(810,14647012050793696116740),(811,87971199090697),(812,14352044320389790793794),(813,14942159955973048942596),(814,3318039),(815,15089733908562725355524),(816,623997044066210344282984095880),(817,194069977038868),(818,3547445),(819,9445881521099734106305),(820,1053948428160475305),(821,3350799),(822,3547409),(823,14499618272979467206722),(825,14462382474972792766470),(826,3252503),(828,1153060608666992819),(829,3350807),(831,3547417),(832,3318043),(833,3350811),(834,3547421),(835,3383583),(837,3547423),(839,3350817),(841,3252519),(843,3350823),(845,3547433),(846,14942340130748496445506),(847,14610298719827390726178),(848,572010483688054813),(849,15089914065743839068194),(850,124826276771591933368328265),(851,15237560095721850101786),(853,3416373),(855,125906699329709),(856,77078245494001026708545726),(858,3350845),(860,129202415255684),(865,3547457),(866,3252549),(868,3252551),(875,316951037252255750937244737544),(876,3481929),(877,3514697),(878,229256362475570),(879,130305551278212),(880,14610298737421724516418),(881,1860043277731438630),(882,1026900988382969956),(883,900800198816596040),(884,864771401797632064),(885,12433582936723997425730),(887,1535797300042727512),(889,3514709),(891,3800484191129942917142),(893,1148554810687815873),(895,3514711),(897,138548264091780),(898,1143994578694602878),(900,1035908187637710950),(905,3514721),(906,9445786914166779666589),(908,684627416702812184),(910,3416421),(911,3481957),(913,3383655),(915,3449191),(916,3481959),(918,38690312137562053356797984),(919,80273342496864),(922,16040575151),(924,3481969),(925,810728206269186100),(927,227057339220018),(928,657604719426961424),(929,38387896215216009163317279),(931,77078356106902126760206496),(934,4722803376018327773213),(935,107598382910851808959569961),(939,127006345150630),(940,1117012568181407864),(941,1044962122311188646),(942,1044962122311188649),(943,3137877),(944,945894393597824536537906061406),(954,124523196739434889154707464),(957,900799095143669809),(974,571997214337965579348380541060),(989,972888031169290375),(990,1031423831812767891),(1001,999903581619609735),(1004,7221171720673890716718013046562884),(1005,711649014467035166),(1019,140203437473964),(1031,1121523866067869849),(1032,1035937877538168884),(1044,1035926878865449012),(1055,1144039663100477509),(1065,125358017388693),(1066,99517144965253),(1067,38689205319405180285083677),(1068,1026919679208005684),(1069,59489605699247644798197254319509938213),(1070,1144039658134380649),(1071,1126026915603955899),(1072,125357748330601),(1074,138553766912105),(1076,1116972980930379896),(1078,188024609292310),(1080,9445786914167584981137),(1116,1540287703919870025),(1117,1540287703919820879),(1118,846776247090651269),(1119,869294245831483545),(1120,3383639),(1121,2810185),(1122,58337681405923517195878537),(1123,1071984270166614182),(1124,1153061709319864540),(1125,76169411045732989051043988),(1126,3383679),(1127,136904567234713),(1128,8707854093673433071668),(1129,1157564209166024768),(1130,141303955062848),(1131,1121523865060376640),(1132,13208364209916567396422),(1133,977347096280104984),(1134,1148557007965921468),(1135,1153058408301666473),(1136,2941269),(1137,2810197),(1138,9445854491803374813310),(1139,141304358969408),(1140,141303955308608),(1141,869283249036984350),(1142,7969682565358747648030),(1143,1153061709319733436),(1144,1148557007965921461),(1145,2892119),(1146,2596462902913688519698325548236832),(1147,115759370031484459931009056),(1148,188572150300692),(1149,1148557009912512728),(1150,106389936675054051356319776),(1151,115457101795697489711996990),(1152,111225898316024788682407984),(1153,141295700869184),(1154,2941271),(1155,17114120351),(1156,17114218655),(1157,3416405),(1158,2892117),(1159,29319919527915765629190164),(1160,8596867351469420511256),(1161,8597047484457519939624),(1162,103668968123693699798007840),(1163,38689205319407381657468960),(1164,21269615559049534883946869228933873696),(1165,103064505213886385210654752),(1166,1153061709319864508),(1167,6863004042621361627236),(1168,314467903286622320447688409120),(1169,9334908288592877338778),(1170,7121168378863580069916),(1171,135802303979668),(1172,106390158035982936407539729),(1173,8006697660043565269044),(1174,8191070527389791625358),(1175,14093889002892302204990),(1176,32644834507279763644121108),(1177,3023207),(1178,16711565375),(1179,16712007896),(1180,136903694819497),(1181,13134635780416750518308),(1182,9445881521099733713071),(1183,2150158270771006118241827568320546),(1184,17181909208),(1185,77380661402826373932236975),(1186,77379886400860857910403217),(1187,1121531560635736217),(1188,846776247359185044),(1189,9445872513898734166197),(1190,111225898257474694588792849),(1191,17114316978),(1192,12752068743),(1193,106114214781063),(1194,5192928284428055208616731950260389),(1195,891805644482478215),(1196,9445872513898734067869),(1197,77380587561800835915980974),(1198,1053947328648847525),(1199,2793781),(1200,2924885),(1201,31435797993684394429415444),(1202,103065648925529754084966432),(1203,1026904286045216792),(1204,139100368904340),(1205,12752117929),(1206,1148557009912512744),(1207,725165861937872960),(1208,725165861937872926),(1209,1153060607593250925),(1210,1121527164602982497),(1211,4722911475605336424468),(1212,1616849447609245731),(1213,14093889002891899527230),(1214,1153027619291521184),(1215,14905446625006743552034),(1216,140204444418241),(1217,1040442026653720711),(1218,77077581154466859448402056),(1219,77077581330119889500897416),(1220,8560158544446727987336),(1221,111225898266481892702822417),(1222,38689205319407381657157654),(1223,38689205319405182097031190),(1224,1860043277463175241),(1225,9445872482559699689625),(1226,900803494868099096),(1227,869298093920936096),(1228,316951037953331124175222063152),(1229,8560320682280187363476),(1230,118757524570133),(1231,7969754636151019479173),(1232,229254349127748),(1233,711652310518341665),(1234,3449175),(1235,210562785673238),(1236,210562785673286),(1237,3449161),(1238,465523892125557326702786892617929470451716),(1239,62870636653085369849487496),(1240,21269757543346214365297005674597974024),(1241,9445881522749001547998),(1242,2150158270771006118228631549427716),(1243,9076843046387410083975),(1244,9298226493818341236872),(1245,1139539361270243502),(1246,14093889002893577035807),(1247,129662016957052695440130080),(1248,2150183033198643116711202311913476),(1249,12148048020),(1250,1540300898059354182),(1251,2793801),(1252,103064763441275221303672900),(1253,140754200363239),(1254,194069977038916),(1255,9335097462319832735940),(1256,9335097462319832735908),(1257,1139539361270186141),(1258,9372054003608532197524),(1259,1126004373065261210),(1260,9334917296341484306460),(1262,103366241001619),(1263,139100368904339),(1264,14094442980832518856798),(1265,1026930679088717888),(1266,103065648925530853865095200),(1267,128654874362028),(1268,139100368904325),(1269,38690312137562603112677408),(1270,886453928013460644046087454726),(1271,1531279404817907785),(1272,98966515687445),(1273,1153027620096827559),(1274,1531277205525733396),(1275,8191210155471317229725),(1276,1026930678283411508),(1277,70729281737441757120159897),(1278,127008962560169),(1279,12617949348),(1280,6641476438213530296372),(1281,9076816013242425368754),(1282,1026918033095172228),(1283,8634116660276118233255),(1284,99135496273106796059893768),(1285,76473266007791356970631325),(1286,9445881522749001547966),(1287,16510263462),(1288,3023201),(1289,2596415855751549849114834169626656),(1290,38689352906870769209360416),(1291,12101519024299711209542),(1292,1157562008733728868),(1293,2924873),(1294,103366241173637),(1295,99517749108884),(1296,180875568906260),(1297,900799096821522504),(1298,9335097462319832473764),(1299,186930197889044),(1300,14093889002891697963059),(1301,66797874337091978355015700),(1302,1603340847884836900),(1303,869298093987987615),(1304,12544920962997009711124),(1305,106390195037559124553629725),(1306,188029844054113),(1307,316941969976567251741429727254),(1308,1531272256314318873),(1309,7748434239113395339411),(1310,633901773896626827518304231602),(1311,77380587629359780008001717),(1312,633901773306308479369782558880),(1313,140754200355045),(1314,1153060604975915181),(1315,12617949317),(1316,12953370783),(1317,14093889002893577347166),(1318,14130782481693939466288),(1319,12654961887705280823366),(1320,9371810785588147454110),(1321,1144019871287582878),(1322,1121523316177813670),(1323,128655814025388),(1324,12617949332),(1325,77380070868302693309612176),(1326,103064763441275221303656456),(1327,1531279404549349396),(1328,423388948413464596),(1329,106115557138606),(1330,1053948428361777309),(1331,16711663794),(1332,102767107283366575902031892),(1333,864795044452089920),(1334,33249297426088778719870998),(1335,564567155771003225575670390932),(1336,17114341557),(1337,1116998822607700088),(1338,16711590054),(1339,12544812889798481444884),(1340,139654017376430),(1341,103669226351078687398985736),(1342,9076870068535266418863),(1343,314467903286622320447688351776),(1344,15200693637969093460016),(1345,17181909224),(1346,9445786914166779674781),(1347,1556519),(1348,1121523316177100897),(1349,7221171720671603667255883295662148),(1350,7969898751339095335045),(1351,118757994471557),(1352,136904701681880),(1353,9445863504498644082848),(1354,9445786914167584972945),(1355,138001327235220),(1356,102768140539723291105624132),(1357,1108012514678292655),(1358,576527279736995862),(1359,99135754568064471178706952),(1360,75564874335441879278280861),(1361,140200686010534),(1362,15089733919009159684102),(1363,15503704245),(1364,1153058959399936188),(1365,17181794492),(1366,9445602262734102446240),(1367,9445872482560035258516),(1368,572023680109109270),(1369,124807187701924),(1370,77077581330140232613699719),(1371,99135754527523827859202056),(1372,124806717800596),(1373,9445809432165856174240),(1374,135255433822343),(1375,140203437498540),(1376,1031423832416747653),(1377,1585336894332870685),(1378,77380661420849018577502383),(1379,9335178538107838931125),(1380,16510263471),(1381,1860056471602659398),(1382,1139548710138978476),(1383,13208364209916567396390),(1384,31435318265738591692029960),(1385,38387195094810624813957151),(1386,1359935),(1387,516135),(1388,130307430523045),(1389,135251876954175),(1390,122057536045215),(1391,140750441799840),(1392,684626311486185496),(1393,15385134050507932082197),(1394,1612345298226061350),(1395,38387195094810624813948957),(1396,981897982155882520),(1397,9187528013327500902464),(1398,4685936913867256152086),(1399,9445881522748195840181),(1400,138548129177641),(1401,6494006103054195196039),(1402,74357276694911356073320595),(1403,9445881522748464644268),(1404,761196308224704647),(1405,1031427680908943508),(1406,77380587633866128682901678),(1407,1139539361538744494),(1408,9445872512250003554485),(1409,609138438975003871658112262309),(1410,9408979025751315062941),(1411,136351522684969),(1412,136349642825769),(1413,7969930299079092404295),(1414,17114243231),(1415,633902378211967181993612247199),(1416,139654889218169),(1417,9445881522749001416894),(1418,16711663797),(1419,188025011970118),(1420,14094469967244232998974),(1421,77380587534779238151790760),(1422,1026924081684324520),(1423,1053948428160475281),(1424,7674638256168252833801),(1425,15053020599039849799746),(1426,8560194582591139020881),(1427,9150454357554480742416),(1428,135252883685535),(1429,106389936675054052161626144),(1430,136354743525417),(1431,1531277205727543364),(1432,106115690905630),(1433,38689205319407381657157652),(1434,7084274891259944075280),(1435,13208440771110232694822),(1436,77380661434362020442513596),(1437,981897982156210240),(1438,285878490699169169980744263827042853558792227486269474),(1439,9408979023552426025150),(1440,13577871061738043801680),(1441,13208440771110232694854),(1442,12987084341976047919136),(1443,1603406818918072355),(1444,111225898343045287002300496),(1445,4462669911486872350414054800638092),(1446,972883633055670420),(1447,871548476862227118710610714641),(1448,186923151458371),(1449,1148557009039663292),(1450,9445881522749001416863),(1451,10293760624173689438274),(1452,13208337187768711176199),(1453,106115557138460),(1454,139101174407316),(1455,139101174407332),(1456,106115020128382),(1457,1720445434923409502),(1458,14093884495993535733819),(1459,107598235323386772811522116),(1460,13208337187768912502791),(1461,1116985627059101844),(1462,108312969494662),(1463,8634103167071704154212),(1464,815249400700018821),(1465,14094172730220193202270),(1466,1878051628054618189),(1467,1603340298196131908),(1468,135255433822377),(1469,1603406825092087843),(1470,1153027620096835743),(1471,21269757543346214365297005674463756296),(1472,1116980678786973841),(1473,34894779011849069705544278768967055766617581781026),(1474,9445872506202622533789),(1475,1026924081281597608),(1476,38689205319405178875781145),(1477,14094388903002306756670),(1478,1148557009912430780),(1479,77078356174458872298643624),(1480,126039962576347836571123780),(1481,1153056760309465214),(1482,77380587534779787907588261),(1483,9445881522747860328621),(1484,12027736547755672788998),(1485,226505301458964),(1486,138551351058529),(1487,77380661420850670529659086),(1488,196269000294468),(1489,1108012513872961695),(1490,8523156958362037551139),(1491,1107989973884592297),(1492,12544240884268300181509),(1493,1031423832416788613),(1494,3088737),(1495,139100368904345),(1496,761195758468890769),(1497,2028429149014349121198275170451460),(1498,1896085819988181089),(1499,972883632921452692),(1500,633902378359595182179011248302),(1501,86444136377410172380987406),(1502,972888031169290385),(1503,576527279736979476),(1504,972864940955279495),(1505,135252682432678),(1506,76775866208406612676559006),(1507,13577880068937164324944),(1508,9224480046622554079378),(1509,13135149190774271000612),(1510,633901772789619492524257509520),(1511,1153058410315178185),(1512,140754200477801),(1513,8560081976655523029127),(1514,1121524415688654883),(1515,115457138711693739864629279),(1517,106391412554193186776121432),(1518,1044962122512498852),(1520,1026913082138239016),(1521,11363865418738468012068),(1522,316949223900460361085104685085),(1523,1148557008905445536),(1524,9408979023553499766974),(1525,1878054376833458205),(1526,186923755470921),(1527,1139547611432943809),(1528,3579091737045083799572),(1529,106390194929471083826978848),(1530,1121531562649387177),(1531,9335097462319832506541),(1532,111225898266481892702822441),(1533,9076843046385531297958),(1534,12953444518),(1535,1031423831812808851),(1536,9445602264933595324569),(1537,118757994471445),(1538,135251876978823),(1542,3925323181497698153069731107476221057004929040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ab437984890ff5 0xbe43d980db0532 0x1fc40cd819f05ae 0x1c7c5a3420782ce) (w 0x112c3f786f10aa2 0x59c3f880d50572 0x2cc41aa42098a36 0x135425584ad02ca)) (q (w 0x1fec3fc842d0996 0x15bc104879308ee 0x2fbc30286030916 0xe762e885e3040e) (w 0x1ffc2a4854316f5 0x2024392871b033a 0x17ac2f986dd0e7e 0x67628d81a1033e))) (q (q (w 0x68609d8bd5168d 0x1fe2359c96113dd 0x11dc38e87230342 0xe743c9870d0e16) (w 0x180c245856f0412 0x146c103819d0c0a 0xc2e885e317de 0x25e409d41a1900e)) (q (w 0x15543ff87fd0ff2 0x4ee28d854b0aa2 0x1fba104c5d10bc6 0x6843f982090566) (w 0x68600181670fe2 0xe760b382b30fe1 0x59c3f882b50f25 0x68440386450fe6)))) (q (q (q (w 0x12445ab46cb8006 0x115415384cb01fa 0x1ab446086a50e26 0x1fd400580070d52) (w 0x16dc2f684ab1002 0x17444a387f9085a 0x1b2c07f839d0fde 0x20243fd86450fe6)) (q (w 0xc40381a10c7e 0x2c5c1c28bfa800f 0x2f8c5d2400b83a6 0x1c2c2698165067a) (w 0x1ffc003800b1182 0x251c3fc842d067e 0x1fbc09d86cb0ba2 0x1fcc40484ab073a))) (q (q (w 0x684322863f0ff6 0x59c3f8819b033e 0x1fea003c8070006 0x251413c400b88b6) (w 0x120424f82270492 0x2fa41a984490512 0x16ac30286031672 0x1fcc40482070642)) (q (w 0x178c31e8631033a 0x18a410485d11006 0xc403800b000e 0x17b436e40038ff6) (w 0x2e2eb8a7c800f 0x267209dc2891541 0xe41bf416780aa 0x6762fb885e8337))))) (q (q (q (q (w 0xf8a002c0050f35 0xfd4429419f86c2 0x81e51c80048343 0x23ea104c641172d) (w 0x173437d433d8b9a 0xe7628f8ace86c3 0x41a1f1c51f16d1 0x175c5d141078b9e)) (q (w 0x16de2e686b08b57 0x2d0a354c549101d 0x18cc5eb46b18a3a 0x1b3e2f98b388d97) (w 0x1bda379c64112a9 0x3c3ce46f788ba 0x15d62af85748df7 0x2bb23a2c5d71285))) (q (q (w 0x18c4094477388ba 0x1a9625986a48253 0x2e22233c5d508cd 0x12ac4c7479382e6) (w 0xcfe231833e8f37 0x21a3cec63f1721 0x18fc36742c18582 0x1bee03786fa8d9f)) (q (w 0x1d123d9c3e716e9 0x12ac09447458662 0x1a9621186a48253 0x1e6a238c4710f25) (w 0x12ac19f47938c6a 0x207c03f8788867f 0x207c03788688f37 0xfd41fc81448fa3)))) (q (q (q (w 0x1fbe0d68b5e87f3 0x4f600780150279 0x1fc62468491079d 0x11322bdc4d90af5) (w 0xff40a347f395c6 0x297422343fd8c12 0x1fe622e836f0feb 0x178a3fdc0031765)) (q (w 0x238457247fd8b72 0x1c7c42d84e68fff 0x1bb437887230db2 0x122c26c845d13de) (w 0x113455287f09003 0x2d52401c00313de 0x15440ff48058baa 0x20261c48502900f))) (q (q (w 0x22545b7480f89b2 0x17cc2ea85ca90a7 0x23ee58687ea90b7 0x8024a1c839116e) (w 0x13524aac06b03a2 0x3c24bcc5db175a 0x26d2007c015001e 0x115422880f3071a)) (q (w 0xe2422b498f8006 0x58c0c2812e933b 0x18ac2d3412f82c2 0x19c406f41638b06) (w 0x1fb206fc0030c9e 0x189a327c4ad0956 0x643a046718b26 0x26d63c380170026)))))) (q (q (q (q (q (w 0x2a8a4d9c63f1365 0x8742ba49db83a6 0x292a10ec5a50b5a 0x293430a48f791ee) (w 0xfb42b9893e9473 0x293600184e709ca 0x29762f684b10c1d 0x133a53ec6d10721)) (q (w 0x2cf2550c4d307ce 0xc0064ae38006 0x194e0018652801b 0x195232fc0030cbd) (w 0xc32d46558006 0x25fe001897e8cb7 0x1a7a351c0030d45 0xc105469f8006))) (q (q (w 0x2bb60018b828417 0x96249fc003127d 0xc04c42598006 0x26b600189ac8133) (w 0x12fa001c0031549 0x167c2694aa58902 0x1a8c3f884d09673 0x18d4130859f0b12)) (q (w 0x21a259ec23b0ac2 0x7441014b4381c2 0x15444484b4780d6 0x294c0e14b558a96) (w 0xd0422d8b3896af 0x1ab435587130d7a 0x18d4257861502e2 0x2b2c38546ab861e)))) (q (q (q (w 0x16243f88b328d5b 0x8ec10d86a308b6 0x142f786150ac2 0x5c415a86ab0532) (w 0x18d425786131452 0x6ac1bb421b861e 0x1b8449f80290d8a 0x2464550844d085a)) (q (w 0x162c2c4893708b2 0x17bc4bd86150ac2 0x242c30982b5000a 0xd0436087130d7a) (w 0x10b443b40298c6a 0x1af631a89191242 0x1af4236892110ed 0x86c014854b0aaa))) (q (q (w 0xacc04386ab0532 0x18d42578a2902e2 0xfbc49f4029861e 0x10b40d584d10b5e) (w 0x15342a3887d112e 0x24842c585891142 0x1afc39c851b0ac2 0x18d41a086c10e26)) (q (w 0x86e4c8870a8357 0x228403d81d303f9 0x95c13386cb0f12 0x17bc4bd86150356) (w 0x1aac14c81a3000a 0xad43d582b3010e 0x28a430982b70052 0xc3c31a8171095e))))) (q (q (q (q (w 0xfbe46382ae8357 0x2282355c5d703a6 0xa40d586ab0b06 0x160415b82b3010e) (w 0xc3c31a84af0c2a 0x554021865e8053 0x35c09a80cb02a6 0x54c02181548197)) (q (w 0x33c00180438242 0x10141e786830196 0x158426784d31542 0x1b0438986bb0d0e) (w 0x35e15980868197 0x2d6432d86950391 0x2dc0a941ab816a 0x10c32d40b7816a))) (q (q (w 0x1c5c4bf868b0d02 0x33c06e8b3d04c2 0x25ec2b0817101b6 0x8ec00286130bde) (w 0x18d4257830f0c2a 0x8ee07d84548087 0x1406580430681 0x25ec30a8171056a)) (q (w 0x18d425786130bde 0xa622d8029061e 0x13740e985470a29 0x12bc2368bf28087) (w 0x5c401487690e26 0x111414c40cb8c6a 0x82c2d0827f09a2 0x68c34884e509ce)))) (q (q (q (w 0x71402481fd0392 0x9842c1807b159e 0x1dec26c86b104b6 0x32c43c887710ea) (w 0x1d8c38e8665095e 0x1da438987650e4e 0x146c159834104ae 0x35c2aa85510a96)) (q (w 0xc3c014876b0d86 0x1ac2024c63502e2 0x1e943d1879f0712 0x152c2a885550092) (w 0x35c15a87650e4e 0x26545f940498052 0xa62065c4af0742 0x1a8c00181a304fe))) (q (q (w 0x2c8c58b838f040a 0x11643b684d300fe 0x24dc12d826104ce 0x12bc065879f091a) (w 0x1c4c3b289a50cca 0x35c1a082570ed2 0xad43d38049000a 0xc3c014876b0d86)) (q (w 0x133a065c63502e2 0x1db2105c63508b6 0x10b4133879f00fe 0x74c101845b09a6) (w 0x12410580cb0f4a 0xd0412b82b501ae 0x18d4187876b0d86 0x5c401487690e26))))))) (q (q (q (q (q (q (w 0x17444a340cb895e 0x24fc165833684ff 0x1b9c145848d055a 0x96c130842510f2) (w 0x9fc2e88005085a 0x72c0e883390c16 0x17e2130c2570406 0x168c43b887509b2)) (q (w 0x9840db842d0b3e 0x81410181c503a6 0x2a840a482b50416 0x1da438984d304fe) (w 0x35c02480cb095e 0x1dac361834104ae 0x18d40b8830f0052 0x1ec216877a8093))) (q (q (w 0x1c4c269827f0092 0x35c06584af0ed2 0xa43b586c30682 0x116c31a8171061e) (w 0x32e236887c8093 0xe3c2268003079d 0xdac3968b170ca2 0x229c002839f078a)) (q (w 0x282c3e5420b9142 0x124c0d884ef1166 0x22a41e280390706 0x28d43d580810916) (w 0x74c0e5820b07a2 0x2d1c04082050406 0x10b443e40398f56 0x2a8420f80390417)))) (q (q (q (w 0x12bc22d84cf09a6 0x1d944d287631216 0xd0412b87690e26 0xad415b804901ae) (w 0xc3c014876b0d86 0x82a01cc63502e2 0x168451642618aa6 0x10b443e854d1142)) (q (w 0x98444b87630e3a 0x7f40e28b368597 0x146c2a680811142 0xb2c0d1820b073f) (w 0x1d943938261112e 0x1104273420b84ae 0x22841cf84d90346 0x32c2a9854d112e))) (q (q (w 0x146c10584d309a2 0x35c02487ab0072 0xd0412b82b7056a 0x1b0c38e87270e26) (w 0x1dac3b187650ed2 0x12bc31a830f0052 0x72c157402982e2 0x181c50585b90b86)) (q (w 0xabc0e582168073 0x1262dc85c30bee 0x13642c1851d0bf1 0x82e2168a388197) (w 0x2cca130c42d0b59 0x1c92165c4ab08b6 0x1234599439f8982 0x1ac08d44058946))))) (q (q (q (q (w 0x2292220c99f10d2 0x223a257c5cd0b9e 0x1cba268c6330c7a 0x222400c8013002e) (w 0x167e32f83ce89df 0xdcc05a80470806 0x114422a84cb004e 0x2694389844b088e)) (q (w 0x1d8c3b287691216 0x126457445a18956 0xe1c1d445f98936 0x106c57446818842) (w 0x19045f48b130902 0xbcc5a988f107f6 0x1a4621689c08d0f 0x1a1e19085d50d0d))) (q (q (w 0x1aae24586070f59 0x180c30485f5093d 0x80c03c87188d77 0x7fa35ec54d1306) (w 0x114235fc203005e 0x2c1c043446988d2 0x16fc2a685148d83 0x118422a46c58b8e)) (q (w 0x12cc1c384688e4f 0xe2c001819e88d3 0x194c339419f8712 0x19ce05a80de8ca7) (w 0x1dae25484a30dc1 0xab43bdc1cb13cd 0x1fda490c5d10552 0x189a3bdc2a90ef6)))) (q (q (q (w 0xdb42cf49958656 0x279e2eb8b78933f 0xd0e1a183491555 0x22b2505c0f508a9) (w 0x74c28c4a3597de 0x2b2e15d881c9557 0x2cde2b3856d0c05 0xf5c278819b09e5)) (q (w 0x10a0cdc56b0ace 0x1341cd4b398bae 0x15a40fb8b02809b 0x14428c4b038ad6) (w 0x2cf62b5856903b6 0x1b2637086c90721 0x25e25b4c2bb1151 0x1bac21a4b6f8866))) (q (q (w 0x297425584b307d2 0x160c0b184550b5a 0x22b21f4c8630aba 0x181c32344358c8a) (w 0xa0c45f849f129e 0xaec16288350f52 0x15b41a684351152 0xd0c2b383e107ae)) (q (w 0x127c300455d903a 0x15b44568b3705f2 0x1bae2b383e107ae 0x18041f083d7093d) (w 0x218e17c856d0ace 0x2cda2aec55d0dd5 0xbe424f4b758c8a 0x17545f488ac96f3)))))) (q (q (q (q (q (w 0x1cda5bdc5690686 0x13bc2198901176a 0x26d412b85250c56 0xf5c1f083dd04ea) (w 0x15745bd88b10b06 0x19144318b748abb 0x1576456855d1152 0xea239bc5d117dd)) (q (w 0x174c30f48638712 0x26d6162881c9203 0x13ba53ec65f14f9 0x14c42ed4b7b820e) (w 0x240431588b09707 0xd0c2b4856d0c52 0x1802480c55d113e 0x22b45c4c5670ada))) (q (q (w 0x10d41b784470916 0x175c5814b9190f6 0x22542b5856709e6 0x175c15888349607) (w 0x146c581881d0576 0x227c1a18b830bb6 0x2e22480c9010aba 0x22b43228b7516f2)) (q (w 0xf841eb89011152 0x15ac2eb85149203 0x227c581c1d30ad2 0x22a4565855d16eb) (w 0xf741eb856916f6 0x157444f856b07c2 0x15245c888529597 0xf841ee83d70a86)))) (q (q (q (w 0x1d2c485855d113e 0x39c08948539202 0x20744298b689203 0x174c5f448539596) (w 0x214c0f982a896d3 0x227a429c3431596 0x20d41a1855d154e 0x3ac35c434390a6)) (q (w 0x13c097485381c6 0x117c4544acb802a 0x122c30388ac96f3 0x2dee14f80c70896) (w 0x15b4456849f0c0d 0x2e0e2b383e107ae 0x28d25c4c5cf16f1 0x227c1a18b8908b2))) (q (q (w 0xd0e1a18b790aba 0x84c108854d04ed 0xccc3f3455d8686 0x15b425084ad0c4e) (w 0xb044544a358ad2 0xd0c108827696f3 0x247c2794b898426 0x159c10a8213112a)) (q (w 0xadc41a491f8ad6 0xe6c59e82831723 0x14642ae854b1152 0x15a42eb81d31606) (w 0xd0c425856b07ba 0x175c555455d9712 0x2aa2555c56b0ad2 0xd0c2b3856d0c96))))) (q (q (q (q (w 0xfa2554c60b0bb2 0x16c44048503089e 0x14942c186110c2a 0x227c1a1884b04ae) (w 0x233439188c10aba 0x140e16b8aa887d3 0x3a408981f50541 0xadc3e487a9106a)) (q (w 0xd040b2817502f6 0x212c12b83e90a06 0x1d5436185bf0686 0x5ee56a87510e72) (w 0x176c41a851f123d 0x227c1a1884b056e 0x15b45bd41f58aba 0x22c2281c2d70ace))) (q (q (w 0x7d43a4817b0baa 0xd0c15b884a82f7 0x2aa614182aa83eb 0x7d441a817b141d) (w 0xa0c2e4417b88be 0x172615b883503eb 0x212c0bd862f1162 0x17344b6417b8686)) (q (w 0x5ec45488ad12db 0x11dc19f887a9607 0x212c31a855d113e 0x283c41a433f8686) (w 0x212c19f87a9056a 0x22c40bd88a90686 0x5ec45485d11606 0x5ec45489371112)))) (q (q (q (w 0xa84074830282f7 0xcfe10a8211053a 0x84c108817b04ed 0xccc25f417b8686) (w 0x187c1f083dd04ef 0x15a42b685cd0c3a 0xb5c5c688ac9607 0x212c5818b78967b)) (q (w 0x212a581c1df0686 0x1ae25bdc3430b92 0x44c20c86b981c2 0x5fc0bc87a90f92) (w 0x1f9c0ac839900a6 0x1574425816502e2 0x173430e861f03f6 0xd0c13d85690ada))) (q (q (w 0xf5c21d82110426 0x20745bd88a90aaa 0x7ee1ee817b1606 0x7ec2368b3d1231) (w 0xc14250863d085a 0x173443d861f0c3a 0x20745bd88a90aaa 0x159c2b4856d1606)) (q (w 0x5ec1a1884b04ae 0x9ee31f88ac83f7 0x212c13d85c91151 0x203a0fdc34303f6) (w 0x22221ccca170b36 0x29d441a41fb83f6 0x10661a1884b01ae 0x1c8c39982611111)))))))) (q (q (q (q (q (q (q (w 0x21ec28d82571012 0x154444a84d90aaa 0x160c1a1884b0c66 0x7ec458817b0832) (w 0xa7220cc55d113e 0x5d43e4459b8b7e 0x140c17f83e90682 0x1b0c4858739067e)) (q (w 0x1d243a883050b36 0xaa415787550e96 0x1ea4141845f0bb6 0xadc16181f7106a) (w 0x5ec28d82570582 0x212c20c88a90c5e 0x5d60fd88b10686 0x12e02581f103b9))) (q (q (w 0x159c0f981eb09e5 0xa820bdc1750ad6 0x1ea40e8828310a6 0xadc16181eb106a) (w 0x5d41a1884b0582 0x172c060843e83e3 0x15b42e882831386 0x22a40f5856b07c2)) (q (w 0x24da0f5c17503e2 0x7c4454817503e6 0x2b9426c839e83ef 0x21ec44a852106de) (w 0x7dc22c847702f6 0x22a40e2855d113e 0x7ac41a817503e2 0x5ec15a87a882f7)))) (q (q (q (w 0x7ac41a83431096 0xd0c42580d702f7 0x20d41418bc883d7 0x15ac1f0856d03d6) (w 0x5ec2e881dd002a 0x22a42ae81750426 0x10d4541417583e2 0x7ae4618a1682f7)) (q (w 0x10b41c488b9112a 0x66e22d887b0336 0x227c0cd8477126d 0x12ac2b58569020e) (w 0x2a0c444863f1162 0x16c439188088337 0x149c26988f70e16 0x7c62558583085a))) (q (q (w 0xc140ee80cb123d 0x71421f8b15002a 0x15b41418a750b96 0x22c431483e10426) (w 0x2224083889f0c7e 0x17442b585691506 0x7ee1ba898e83ef 0x22c444484ab03ed)) (q (w 0xad441a8a830c7e 0x66c3d4817b1096 0x10d4375417b915a 0x227c1c48a168337) (w 0x21ec2a888950a96 0x1c3c4d5817b0aaa 0x222431e842d0996 0x2e7c19e84a108b2))))) (q (q (q (q (w 0x152c0cd884b07ba 0x122c0bd855510f6 0x7de2b685670c02 0x10b423184ab0995) (w 0x1c944858bec867f 0x22c42c1848b101e 0x159c2b6860103ee 0x22542a5889f0a36)) (q (w 0x5ec2aa887b0aa2 0x286c1d441f7915a 0xcf4456434389c6 0x5ec40e81f70bbe) (w 0x1e1c03d811a873f 0x5940bf81810f52 0x106623181f087d3 0x66c425888907d2))) (q (q (w 0x155443d854b113e 0x20740fb85df0c52 0x7de1cf88b102f6 0x1ea41cfc4771281) (w 0x66c42581f7057e 0x6045de878687d3 0x9ec1f4443582ca 0x212c15f81f684f7)) (q (w 0x23343b044e38336 0x133c38585038e46 0x2b2c0ee455d8956 0x2b4c18287e70552) (w 0x122c30382d714fe 0x138c3d484350aba 0x22c432484bd0956 0x15b41f485df04f6)))) (q (q (q (w 0xf841ee82150426 0x98c0ef851b0ace 0x66c425863d03ee 0x153c44a8549113e) (w 0x2b210ac45b02f6 0x24743008159027e 0x15b431f8a0d1366 0x17340ba85670ad2)) (q (w 0x1e1c3f387c9115a 0x5940c0817102f2 0x128416b8918815b 0x28344d9891d060a) (w 0x98c2b385690c7e 0x66c425863d03ee 0x173410a887b085a 0x85443d846d115a))) (q (q (w 0xf5c10a843b015a 0x2b60cd884b07ba 0xc1458a82b31069 0x5660fb819b1096) (w 0x212c31e8419113d 0x22c410a887b0336 0x56448c427b815a 0x21ec216863d04c6)) (q (w 0x20d45c382d7042a 0x5ec13d85430566 0x77c108819b1096 0x2b445884ab03ee) (w 0x15cc2b8893e82b3 0x21ec23681588423 0x2a3c35c4159842a 0x1fe213dcbc1022e)))))) (q (q (q (q (q (w 0x1804245813f1642 0x15b413d85df166e 0x5ec28d81750ace 0x10b41ee83d70876) (w 0x138c3d4821510f6 0x1f9c0c0878702ca 0x5640bc87c902e2 0x2254456819b1096)) (q (w 0x9844c88732827f 0x4fc2a1889f0b06 0x7dc131817b0a36 0x212c10a887b0c7a) (w 0x2b445884ab0336 0x26a452540ad9112 0x9820acc389027f 0x175433341759422))) (q (q (w 0x139a0bdc5690ada 0x139a0cdc1a906ea 0x1ecc2d741a9804a 0x100c22841f78ae2) (w 0x22a44da87a8842b 0x4045df427b815a 0x3dc32f43e9953a 0xe14555443581e6)) (q (w 0x14945ba443b913e 0x2b4454846d8a36 0x74c154427b84f6 0x5ee320817a897b) (w 0x181c063848b12ed 0x212c41a8b5d14c6 0x22b413d82c3057a 0x18dc2b382130ada)))) (q (q (q (w 0x2b4454888908ea 0x9dc5c942138f52 0xf742b4856d0c3e 0x9de45885d507c2) (w 0x12ac45885d51469 0xc34184897e84f7 0x11d618f835687bb 0x16c40e28ad50c21)) (q (w 0x2e0a271c8090a12 0xa0c10982f3117e 0x15a60748b6a8abb 0x160c52585b10a09) (w 0x12f40e2889f0ae3 0x2b4454862d0552 0x233439188890956 0x24bc21d89c4897b))) (q (q (w 0x18b423284bd060a 0x222425580ad1152 0x20743a488cd1182 0x18b423282bb0bb6) (w 0x2b445488891162 0x180417f849e8877 0x15b42ae864b166e 0x22b42b383e107ae)) (q (w 0xf5e21d8835015a 0xf8642580ad16f1 0xd9c4ef8be50f91 0x15ac2b688550b96) (w 0x175405688a908ca 0x182c13b862904f6 0xa0c109888907ae 0x2c343f38171115a))))) (q (q (q (q (w 0xf84425888907ae 0x212c05688a91722 0x9de03a89008427 0xf5c109817b1159) (w 0x84e018837e82f7 0x9ee1b5841f0785 0x2b4454853f02f5 0x2074236817a87af)) (q (w 0x2b605688a907ae 0x125a0bdc40b0b59 0x5ea1ebc6590e0e 0x11c339417b8806) (w 0x197c1c7845687c3 0x9340ee443b886a 0x2d9c223404f809e 0x1234370424d86e6))) (q (q (w 0x11445508b2b0806 0x119631d845f11fa 0x2762236c373088d 0x29c43dc449785e6) (w 0x18a45a044bd8f9e 0x21442f989590c0e 0x175c18f82b08abb 0x228c42787eb0acf)) (q (w 0x2d7c01a80ee8ad7 0xb14043456d96ba 0x18462f5860e8b93 0x199e30486070c52) (w 0x1ae61798a2f0fbd 0x1f7a375ca490fd5 0x2f1c31347078312 0x1ea65ae88988f0f)))) (q (q (q (w 0xe9e01083a70ff5 0xabc2eb85d51149 0xa0632d82808f67 0x2afa3e4cb0d0fbd) (w 0x38c39747e7815a 0x2dc450f881d83b6 0x223c14187e70f66 0x287440e47b3910a)) (q (w 0xa0c52c85d7055e 0x3a41788a6e906b 0xdc41c3859e9097 0x213c5d787b890a7) (w 0xe340e3893e90f7 0x22265d787ce838f 0x213c24b855d0f71 0x19ec00080fc8abb))) (q (q (w 0xfac00287f11382 0x102c3644895891a 0x6fc11686670ec2 0x145af89e90ccf) (w 0x1eb43c78b5b09c2 0x1234023848b0f2e 0x1a1c3d7489f8926 0x212a343c7970f5a)) (q (w 0xc84156484b8326 0x1f3447887ce9153 0xa0c45f48ad9096 0x12f619c84bd1163) (w 0x247e0c981970edd 0x1edc4bbc5f31609 0x18ac44749919076 0x26d65df8a711367))))))) (q (q (q (q (q (q (w 0x270e2b88ad7125d 0x1d244ecc723119a 0x20d4442862b0bb6 0x223417988f1111e) (w 0x210c4da845f0916 0x20d62e4882d0f42 0x199a43dc87b0f31 0x1f345af8283143a)) (q (w 0x21ec5ad889f1096 0x123424584e1000a 0x11c5b184930922 0x227e32f87f08ccf) (w 0x18543ea840b01f2 0x26d60238305063e 0x95c3b0817b0d91 0xbe40c989b506a2))) (q (q (w 0x1b0441288390f6e 0xdd41b780470cce 0x1ce4226845116c6 0x242c4608723119a) (w 0x2a743a587490ea2 0x117c2ec862d0bb6 0x124424685c9000a 0x5ee16088350926)) (q (w 0x199e43d88ad0d0d 0x22b619082f91801 0x20ec3db89b58c82 0x199c36088251072) (w 0x1764245849302f6 0x138416088350b92 0x286e31b8bbe82f7 0x5ee160883502f6)))) (q (q (q (w 0x16ba51ac0ad1599 0xf04034841f15c2 0x76c28b43c1878e 0x22e43d28a758bae) (w 0x13ac27683c10f3e 0x1c6451a86ab0ade 0xbec4ef89e916be 0x1e8c23e87ad0f1e)) (q (w 0x1f0a1e0c49316b6 0x160c36446ab9096 0xf1420f85a50816 0x29fe1c287bf00da) (w 0x29fc45c8a750f89 0x181c2b784eb09da 0x38c0dc801b146a 0x2ebc5ae8b5f143a))) (q (q (w 0x1f32275c3850506 0xf0435584eb1162 0x2d8c1b58385008e 0x233439c844d08a2) (w 0x1d243a8890b1182 0x18b42ed8a9d0e96 0x1724002845f0bb2 0x2d6c248848d0916)) (q (w 0x12f434343c18926 0x5ec2e4887b0782 0xf0616088350926 0x12f630289e106a9) (w 0x16e42f58b730559 0x2b452b82ac89d7 0x58c0f185708d57 0x15e435585d71062))))) (q (q (q (q (w 0x20ec27586070ade 0x265c5fe416391ba 0xa243038579042e 0x233439c81630b86) (w 0x176c3a487510e46 0x64c46e883b0c5a 0x20e441787b705f2 0x124c1e086c1104a)) (q (w 0x20d422f85d90916 0x286c056817b0582 0x167a0b1c2c1106a 0x5ee06c848f092a) (w 0x78e2b285630e7d 0x29621e0c8890f5d 0x102c2d2449596b6 0xdb41e745a58806))) (q (q (w 0x20d65ae888c8d83 0x58c06382c11086 0x17bc18848b1851e 0x102c2f683ce8623) (w 0x27024f0c6150c26 0xe241c6858314ba 0x17b420583d694af 0x29d631788ff0c2a)) (q (w 0x1cfa10fc21f05c1 0xdb4429819f0bda 0xd520cfc0cf06de 0xaec41642e1863e) (w 0x5ac32948b19162 0x2d40028a3301b2 0x21ee43d88249467 0x134a53fcb5d0f2d)))) (q (q (q (w 0x2aae4f08403029a 0xb362f782cd0c25 0x2d8c2488aab0fe1 0x102c33d87f09557) (w 0x17bc188860f01fa 0x2afe0238b63000a 0xc540c182390149 0x197433a86b70d1a)) (q (w 0x100c20680fd09a6 0x143f88aab13c2 0x2afc248804716c6 0x2e045ae8776814b) (w 0x125441c418394fe 0x8e411f81e8862b 0x2545dd81828473 0xe4428081e8812b))) (q (q (w 0x25fc04a8b4f04be 0x2565b186150472 0x60e53f891f0305 0x5444bf825f0145) (w 0x1b3404a8313029a 0x2d8c002869d0cde 0x100c2694095808e 0xc540c1809502de)) (q (w 0x1a0c33d812101fa 0x21ec55f80a50cd6 0x942238b2f0922 0x37c00f80270046) (w 0x58c51980c7016a 0x114402382c10576 0x242c46088cd0e26 0x1d4c34d868b0cda)))))) (q (q (q (q (q (w 0x2a743aa874b0e92 0x1764458862d0bb6 0x8e2e4800508be 0x2bda04ac5d51151) (w 0x2b419540a3815a 0xc1c185869e814b 0x5ec206815481bf 0x2092090c137026a)) (q (w 0x20d4416413583ea 0xaec1608843026f 0xfac3fd4151818e 0x23720c1c44b089a) (w 0x7d605687ad15fe 0x223211cc6c1088d 0x8fe447882d11e2 0x264412fc8f10781))) (q (q (w 0x124c160887b062a 0x22c401185c90916 0x8e15d8163018e 0x111c228802707c1) (w 0x1d2c3a4890b1182 0x1422f85db153a 0x20ea189c637060f 0x11c519431596ba)) (q (w 0x1d4c460871308a2 0x117c2ed8a9d0e92 0x8c18986370657 0x22c42e482bb02c6) (w 0x58e0b886528047 0x214a189c32b060d 0xa195c36d0716 0xcac1e7845701f6)))) (q (q (q (w 0x2cfa1f0c0cf06da 0x2114206c5d50642 0x223c3208842892b 0x190419187d68a03) (w 0x20143eb43238be6 0x2cc42ea8b3e8cbb 0xc84310466b8cba 0x3f422b466d8baa)) (q (w 0xf3c33b8409096a 0x3740028003001a 0x2d7c416400d819e 0x19aa204c88d1086) (w 0x21ec12f883b0c82 0x12b425584931286 0xaec01184a10b92 0x26ca12fc48b0582))) (q (q (w 0x20b420481b908ce 0x12d605686291106 0x1f7c475831f0fa5 0x38c447872f096e) (w 0x210c4168b5d11e2 0x122c12f87a1111a 0xaec01184a10b92 0x12d45d58bbf0582)) (q (w 0x17243d08883105a 0xb0415d80230942 0x12d4141882c896b 0x97c50d44b58576) (w 0x17cc336425f896a 0x13c225ac83b104a 0x3340bd466b8b82 0x5460a8825e82f7))))) (q (q (q (q (w 0x19de4288b0d0fad 0x190425a468396ba 0x1a0c346c83b104a 0x12b425589430582) (w 0x128412f80c702a2 0x29f20a8c2bb0046 0xec212fc0270656 0x15e40de4683803e)) (q (w 0xc6e056831a8d37 0xc6210bc0ad042d 0x2b43794319815a 0x136e05684da8d6f) (w 0x1982360c0ad0e29 0x2b44e94661815a 0xba605682e88de7 0x1d1a38ac0ad14c9))) (q (q (w 0x2b45424747815a 0x1fee056895c8fa7 0x2bfa429c0ad1529 0x2b44dd48b1815a) (w 0x25760568b0e923f 0x2bba4bfc0ad13a9 0x2b43fb4991815a 0x4e05680128fef)) (q (w 0x21c24d9c0ad1481 0x2b44ad4871815a 0x26ee0568b1e92b7 0x6200bc0ad002d) (w 0x2b45c74019815a 0x27560568be693a7 0x135a233c0ad08cd 0x2b431144d7815a)))) (q (q (q (w 0x251605689448c47 0x19a2519c0ad15f9 0x2b44fd4669815a 0x2486056892093f7) (w 0x265201cc0ad0071 0x2b45034995815a 0x1dee056877a940f 0x1a0a024c0ad0091)) (q (w 0x77c0a840ad87ce 0x1405a865282a3 0x290647587a08d07 0x223a532c1930f81) (w 0x2c343e747c98f92 0x3ec3394a858f62 0x98c2d74a95800a 0x2b2e1258994957f))) (q (q (w 0x2c040c68b130c9d 0x2cc434382f306aa 0x12ac4a1868d0cee 0x223a566c4a1095a) (w 0x190418a4ad3896e 0x1a345df8677018e 0x12ac56689430c52 0x128415d85c9095a)) (q (w 0x54427081df0046 0x2d4c56988ea862b 0x8341168629155a 0x31c58e81bf177e) (w 0x20b409b82f3006a 0x210c44684090f42 0xaec01185c9062a 0xc560a884e103be))))))))) (q (q (q (q (q (q (q (q (w 0x124c4a186670d19 0x122c25084ad0956 0x8fe11f88428ccf 0x8fa346c68d1071) (w 0x138418a86670916 0x172401182bb02a2 0xd4502423f83be 0x28165ae84090d72)) (q (w 0x13a556c0e30dd1 0x15ac375816109f6 0x290450287eb063e 0x28164588354809f) (w 0x20b2566c31f15be 0x8fc25b8843009e 0x128415d85c90cce 0x54427081df0046))) (q (q (w 0x5ec2264023862a 0x261418008809f 0xa7c4ca824b123d 0xa0c2ea85f3143e) (w 0x2943104151911e 0x77c1608022847f 0x8c2e487948047 0xdcc21d83ce862b)) (q (w 0x112c2238b510192 0x176a21dc45f1752 0x276a333c45f0c6e 0x6243b749958506) (w 0x228a4edcb35031e 0x230421d884f132a 0x199c3a587491216 0xc543d684a30952)))) (q (q (q (w 0x27fa333c7c9116e 0xa0c23381ad05de 0x2656256888c8f93 0xaf441c46678cce) (w 0x2b5606a883895a7 0x199c569cad30f59 0x2b8615e87988ccf 0xaf43d74aef904a)) (q (w 0x8c4104af79076 0x21fc0c6853695fb 0x1d2c48589ef0fd6 0x117c57e86370bb6) (w 0x223450d80c70cce 0x8c0434537909e 0xd64177831a8ccf 0xc6c1aa42ef86ae))) (q (q (w 0x9a41378a6315ff 0x265429b42ef85de 0x4d60e881348a6f 0xd744bc8b450d21) (w 0x1a462ed87530e26 0x1eb457d80d116b5 0xc5429b80c71132 0x2c4431487c8932b)) (q (w 0xc542508995177e 0x265656a87ac8f93 0xd541ac826f0635 0x1f263e48ad295ab) (w 0x16fc2e1856f0f0d 0x2ae415084f7068a 0xbbc44c81b515f6 0x9c3488165098e))))) (q (q (q (q (w 0x242c39c844706d6 0x18dc2ed874b0ea2 0x128422f84a90946 0x19a2177c88d018e) (w 0xc9c0c9835113ee 0x128e3f580db0f9a 0x1f3417a83270ef5 0x20e406d84a30fd6)) (q (w 0x2bf417784a1095a 0x22dc44685370f92 0x2efc31b888c85df 0xccc3bd42ef85de) (w 0x24242e186208947 0x582263c5d50666 0xccc4848bb10152 0x213a054c5d515f2))) (q (q (w 0x128420642ef85de 0x19a41a8453785de 0x624348c3190c43 0xa7c3e781ad050a) (w 0x286c06380d1054a 0x2bdc179888f0c9e 0xc5417785370f5e 0x1adc14286688f0f)) (q (w 0x1ade17982a5053e 0xd5a3e4c2e70cd1 0xbdc173831b0cd2 0x7f2569c64115aa) (w 0x6b44c485970a1a 0x15f430e820d04de 0x43424f83db1602 0x2d4c0748ad507f6)))) (q (q (q (w 0x17cc17988f10d6e 0x634492410d8c82 0xd4a492cad30c3b 0xb8c10486690636) (w 0x43632082f3021a 0x17645b580c71435 0x26260c680231046 0x27ee4fd81b10409)) (q (w 0x19a24c4c9890c9d 0x286e1ac8355062e 0xb9c458866912f9 0x2624447497d9436) (w 0x1ee229bc7870a6e 0x31c068878792d2 0x19724c4caef0f32 0x128457ecbbf0c52))) (q (q (w 0x119a4c4c989095a 0xa0c4c889ff035a 0x128457789890a02 0x14dc4288023101a) (w 0x18dc5b7446785de 0x2dac0b2818b0ef2 0x203422f80c70bb2 0x136427245018046)) (q (w 0x21442808afc9313 0xbbc25084ad0fae 0x2962177c4670a6e 0xbbc42144679322) (w 0x3543ea42ef8a6e 0xce432645018f22 0x2d644f645378bb2 0x14de29b82ee8c9b)))))) (q (q (q (q (q (w 0x266a57ec0a90fd5 0x1faa4cdc1b50aa6 0x14dc25684a1098e 0x1ec3be4537916e) (w 0x2c1603f83c49607 0x20b2587c54717b9 0x165a58fc7a101aa 0x18e45df4b2183a6)) (q (w 0x14dc4464639818e 0x2cbe2bb8ae88a6f 0x80259ac38b08ad 0x143c4114b37839a) (w 0x17cc2ea8aca8a1f 0x2cf619782a89597 0x143c0e58acb0c9e 0x31c14f8a1f123e))) (q (q (w 0x8c256863b177e 0x542287c2830942 0xbbc250850f0c72 0x36c3cb41518a6e) (w 0x1e8a287c9f10f1e 0x19c231cc82f01aa 0x1f02338c5d3066a 0x10cc3b649f192e2)) (q (w 0x25e60b2818712f2 0x49c10b808f15d1 0x17e40a38143024a 0x17cc33885910de6) (w 0x23c12a8160811f 0x1404199862712f2 0x17542f984a10a1e 0x117c5df80c7095a)))) (q (q (q (w 0x5945b78776811f 0x202c3ea80a90316 0x2efc063808f056e 0x117c256863b0586) (w 0x1e5a047c4a10046 0x50e15b81278586 0x20b2338c8e1101d 0xbbc29b8151011e)) (q (w 0x20ea047c2ef056e 0x5440478537856e 0x2b2c48f408f85de 0x19742c0832282a3) (w 0xaaa177c8f10aba 0x15f405283d303a2 0x27fc30381ad036a 0xa0c17f89df13d2))) (q (q (w 0x1e3a191c5f30baa 0x23ec17783230586 0x12b424584a1062a 0x1d4439c84c30926) (w 0x117c04784c50bb6 0x2a145d7894285df 0x23c256849305de 0x15760da8b0e85df)) (q (w 0x542470c1ad0fcd 0x238444689ff05fa 0xbbc2508023102a 0xba44a441518506) (w 0xac4177c331014a 0x95247dc5d501d2 0x61c154816103a6 0x16042d682670eee))))) (q (q (q (q (w 0x17cc3a886270e72 0x1a342ed87b70666 0x124c26187d51072 0x128422f84ad098a) (w 0x1754011880b011e 0x27f4408425582a2 0x95441644c3870a 0x39c397415182a2)) (q (w 0xadc3cc425581c2 0x1eb43c888050c82 0x54425684a1057a 0x252615e87a0898b) (w 0x1f5a262c151098a 0x20824bcc61d030a 0x2a43eb4a8595fa 0x25e454289d5101a))) (q (q (w 0x213c4a987028153 0x2542542c8210fd6 0x20343eb86e90666 0x3840738a8513aa) (w 0x1ee2054c0a912f2 0x2a43da87cd124a 0x23c2498023056e 0x54425084c5095a)) (q (w 0x165c1ed812e8153 0x131615b8842825f 0x22340a884a1081a 0x27f442340a98152) (w 0x249607d8b3482a3 0x85a4bcc1b513fd 0x27b2542c32f0652 0x277c3824acb89b2)))) (q (q (q (w 0x193c24989530f9e 0x223c14182f3143a 0x2bf642888b71076 0x2bf223ac7c908e9) (w 0x8c411808f057a 0x1ebc16180a90f5e 0x49431047c98152 0x1f3c0af82f90c43)) (q (w 0x193c2498b31031a 0x214444784a1095a 0x124c444853695fb 0x208c45b87c915fa) (w 0x223c04780a90046 0x2724226408f8152 0x1f2634387988153 0x2c8233bca710ced))) (q (q (w 0x2fa43bd8a49041a 0x20e425d85d50642 0x19dc3468aef0faa 0x18dc54e4677862a) (w 0x1f2433b80f51393 0x11c1f481628cef 0x2d442288b2b004e 0x242c4608713088e)) (q (w 0x1d2c3a48753016a 0x18ec2ed8a9d177e 0x1e3a0b1c45f0cee 0xc543cb87ad0646) (w 0x122c24986770586 0xb1a0b1c08f02c6 0x9bc3bd42c784de 0x1dea1f4c32106a6))))))) (q (q (q (q (q (q (w 0xc8432083e905ee 0xc5457782bd0f5a 0x211a18ac163051e 0x244c2a68375131e) (w 0x37434146779082 0x58c15b83149227 0x2cac0bc830682c7 0xc1e31d845f0896)) (q (w 0xc5642784671049 0xc52189c313177d 0x4d609a8825155a 0x133c18ac16516d5) (w 0x2efc3a980c70e26 0x119e22f85d90bb6 0x2c4c506841b097d 0x1dee052877a95df))) (q (q (w 0x119a57ec4991675 0x1ed2590c6670c6e 0x26d64068821136a 0xc843bd8193058d) (w 0x10cc3b74b2b8f9a 0x5940c9819709a6 0x1d4c3898b2b15a6 0x26d422f86370bb6)) (q (w 0x10cc3bc4b2b8046 0x2cd60b2819109a6 0x181c116822703f9 0x39c07086e903a2) (w 0x45a59fc3010226 0x1ba423c8b4181c2 0x2cfc03a806b0102 0x1d4c389877b166a)))) (q (q (q (w 0x17cc22f85d90bb6 0x2cac42787b90c6e 0x2c842458493136a 0x26d60b1808f0046) (w 0x1d2c48582b7060d 0x117c2ed87530e26 0x23ec41c43078c76 0x202a47dc8210f9a)) (q (w 0x1dda590c7b5175e 0x5940c888fd0866 0x15e41ba882e9657 0x3e430384650caa) (w 0x74448387d502e2 0x39c070844d0e76 0xc045958b6b018e 0x142ec83230ef6))) (q (q (w 0x117c228804701fe 0x6b44ff43238be6 0xbf63f382fd1657 0x23ec59083230f6e) (w 0x1c4c3a5890b0046 0x176c3a488c10ea6 0x122c31d8a9d08be 0x3fc4da83070926)) (q (w 0x2ee20b1c08f02c6 0x131c2e181d30976 0x17541998909120e 0x26d415b81628647) (w 0x18ee1ad888282c7 0x298c1f448fb905a 0x26d61418aa30396 0x17541588a1f0149))))) (q (q (q (q (w 0x3b438c4aa38506 0x1d02590c78f01ca 0x1ec03a878117fe 0xbf4446474180d6) (w 0x2cfe011881505fb 0x2cfa5a8c1d10e05 0xcac0274b3f82c6 0x13e247845f070e)) (q (w 0x123e0b18b3f1059 0x2cfe44289fd1105 0x223432082f706a5 0x210c190877b04de) (w 0x181a5a9c023102a 0x262a5b3c5790602 0xadc5a9498b8862 0x279a0b1c48f02c6))) (q (q (w 0x3845a5448f8516 0x2d4e18b82169697 0x6d40d983f11101 0x2d841c481ef03da) (w 0x11444528a49070a 0x3d446089e70fda 0x18dc2ed8a9d0e92 0x8c411845f0506)) (q (w 0x23140f983c683db 0xaf441d43f186a2 0x11f40f68af6918b 0x23c3d785d9111e) (w 0x7b60b1885102c6 0xf0431b84930625 0x23c44788b71076 0xc4e0b181ed01fe)))) (q (q (q (w 0x1fb457bc63710ad 0x117c0c9818d0f9e 0xdd42cf4b6190a2 0x154c452889b1176) (w 0x3e423c8b471306 0x25443f6811b0692 0x1c14023895300d6 0x38422684511436)) (q (w 0x242c46082f901ce 0x12443a587490f9e 0x2efc2ed848d0926 0x22dc437845f0c6e) (w 0x27245b08b6b018e 0x208c0478313111e 0x7b40b188510046 0xb0c3d741ed8bb2))) (q (q (w 0x279a189c1ed02c6 0xc1c447486f8506 0xc4c07f81ed011e 0x124c447408f82c6) (w 0x3fc45b83c1011e 0xa9a047c1630626 0xc4e44a8553164a 0x15344f385c70eb9)) (q (w 0x7b404785369307 0x29fc3d6408f82c6 0x100c1e741638f32 0x134c2528aa1086a) (w 0xd7c255810101a6 0x2a7406381630203 0x27143a987130956 0x18b42ed87491182)))))) (q (q (q (q (q (w 0x15aa0f6c45f011e 0x1ea41ba898f16ba 0x10d622f8b5b15f6 0x10d4252c787109d) (w 0x2f2a0b1c16301ea 0x1fbc01c84d90346 0x1e3c3d287a316be 0x2d6c4bc886f0f5a)) (q (w 0x15ac0fd8898886b 0x7e41e141fb88be 0x181c2be83f30756 0x3d40fd8b5f0fde) (w 0xa0c4bc84eb086a 0x1c7454e808f16b6 0x1d2446688c10e96 0x7e61b5845f0bb6))) (q (q (w 0x3941e3806f0dd1 0x213c3dc867713d2 0x230401181f90f32 0xdac22f85db0e92) (w 0x1f744a986e683f3 0x21fc07a89e901ca 0x7e43cf88410f7e 0xd7c2ec847d02c6)) (q (w 0x23044e28047070a 0xfac2558a9d0e92 0x124c246848b089a 0x1d2c48581ed0896) (w 0x117c047862d0bb6 0x10d43cc41638cce 0x58c2348371135a 0x27141af871d0956)))) (q (q (q (w 0x11341f587491182 0x112c249848d0916 0x176c3a5890b03da 0x199c22f808f0c5a) (w 0x29241f8882a82c7 0x1f54195831f0312 0x1edc07a80f305f2 0x58c41287971072)) (q (w 0x2a742ec847d0cce 0x27141c2835f0956 0x11341b587491182 0x7b42258493091a) (w 0x18b42ed874b1216 0x1a420b1c45f011e 0xa0c3554125824a 0x7b61528927035a))) (q (q (w 0xbcc53181cb0dd5 0x72c10b41f983da 0x7ee18c8a4905aa 0x15b405e80490fbe) (w 0xbcc38382830fde 0x2f449143ab911a 0xbcc0d9872f0cd2 0x254c18f82830d72)) (q (w 0x6ce3ef888d0812 0x12dc1d5c1f90756 0xfc63338163011e 0x247c1f9c1cb1679) (w 0x57a21aca590813 0x2a144b54537817a 0xfc4421456b923e 0xfc60b1882d02c6))))) (q (q (q (q (w 0x20d22b6cb5d0f99 0xeaa33bc163018e 0x252a1d5c66702c6 0x972348c2f3152e) (w 0x252c2fb82170cd2 0x122c58882f30fde 0x3d454e8a610c52 0x182c22f83ab0f42)) (q (w 0x19dc0b18667011e 0x344252425d87e2 0xb5410b43ab818e 0x1ba40e580bd07e3) (w 0x2a1402489510552 0xa0c4ff8a1d035a 0x2ac221ac409086a 0x213c21a87d701ea))) (q (q (w 0x199c047825d0f32 0x8e20b1c163105a 0x7e20bdc17b0cbe 0x8120fcc08f096e) (w 0x6d417185530cd2 0x23ac0d981f88473 0x12dc25581630cce 0x3340bd41b3811e)) (q (w 0x15bc274417b81b2 0x12ac0d9884283f3 0x9bc18c41b3811e 0x20b212ec50706b2) (w 0x6ce04784ab0366 0x18b423384930ad9 0x24a218cc8350326 0x124c3a9876f0e26)))) (q (q (q (w 0x117c31684670bb6 0x10d60c9819702ca 0x2544252c31d16a5 0x1cbc44684e98fde) (w 0xc6407180eb086a 0x6cc0b18667011e 0x3ac274801a8633 0x15a45b587cd01c6)) (q (w 0x176431684670926 0x11bc5314435811e 0x141e33381ed08df 0x223421a84e90e5d) (w 0x141c07180eb086a 0x6cc0b186670632 0x18b424984668633 0x125c274c843086b))) (q (q (w 0x25aa283c08f14b2 0x247c0e681fd048e 0x3a427487b8839b 0x199c047884f0a0e) (w 0xc6618c81b302c6 0x20b40c984350f6d 0x17645b544e9904a 0x199c0b181b309d2)) (q (w 0x20c2283c319011e 0x260c1828569925e 0xe1408d847912a2 0x233439d89c500d6) (w 0x1d2407380e11182 0x18b421a85db0f6e 0x13a422f85d9105a 0x141c047866702c6)))))))) (q (q (q (q (q (q (w 0x267a0b1c3190366 0x287c2b541b386e2 0xc6614187ad14b2 0x21bc45189690f89) (w 0x22644b487c2886b 0xb0c18c879089d3 0x12dc33381630633 0xf8c5654507811e)) (q (w 0x1e921f1c7a30f4a 0x154c27a84dd1692 0xf941f687a3036a 0x197c3cf83cf06e6) (w 0xf961b580270366 0x8dc0e485830739 0x2cc0778a1d123e 0x270414183910cbe))) (q (q (w 0x1b3434e8695079e 0x25e21f6c35d0cde 0xdd43d184098812 0x260c1c787a48ad7) (w 0x12cc258879f07da 0x27f43d143ed870a 0x26741b7856d8f4a 0x117c22b838507da)) (q (w 0x1e442b587231182 0x10241f143ed896e 0xa0c1f6844f13ce 0x1c8c01187910f5a) (w 0x12c434e8695096e 0xb0c1ae808f0966 0x12ac3a483d70266 0x12cc2588bbf07d6)))) (q (q (q (w 0x242c063844d06ba 0x23c31785db0e96 0x199c0b1850708be 0xfb632b83b087c7) (w 0x10264468baf0f81 0xe2c22b803f0759 0x1d4c36d87491182 0x25ac19787de875b)) (q (w 0x113e4468a59123e 0x199c04784b70956 0x19de54282a88a0f 0x2a1234ac91f12f1) (w 0x25440e881fd0446 0x1c0c0da897900d6 0x6b454246b99132 0x1bae48f895113fe))) (q (q (w 0x1a5407580e30dca 0xfcc07180eb0d72 0x25e403581cc87e7 0x1fac3f087db036a) (w 0x73607580e307e6 0x7560ea85470401 0x31c226836f0399 0x18bc2ed874b1216)) (q (w 0x254419786ea87e7 0x1a563ef888d0e5e 0x12ac28380e301d6 0xf8c333808f096e) (w 0x194c06c840887c7 0x2d4228804706be 0x176c3a488c1153a 0x3fc047845f0c5e))))) (q (q (q (q (w 0x29d2204c16307c6 0x5ec2238673015a 0x26f418785ed0366 0x23343a5890b0812) (w 0x11c1af87530db6 0x11a454e80b508a2 0x18bc2ed87491182 0xf8c07f808f08be)) (q (w 0x24ec3a040ad82c6 0x2dfc07e842f137a 0x4640b2801f004a 0x2dac33984450cf6) (w 0x2b0c18387f108f2 0x1c742ec80b5015a 0x1d4c38988cd0e96 0x2a74228804706be))) (q (q (w 0xe8433380ff07c6 0x176c3a488c108d2 0x23c22f81630c5e 0x3e40278a74815b) (w 0xc5447e417b861e 0x11341b783a311f6 0x1d2c48585d9015a 0x230422887530e26)) (q (w 0xf8c22f85db0e92 0x199c04781630c5e 0x117c1f9808e815b 0x11c1af88cd02f6) (w 0x2a743a488c108a2 0x1d2c485844d07d6 0x31c5df845f0bb6 0x7320bdc08f0c5e)))) (q (q (q (w 0xdbc1d1817b054e 0x242c05680c7089a 0x11443a987130e96 0x176c3a488c107c6) (w 0x117c04781630c5e 0x27c45b540ad8cce 0x176432980d902f7 0x2304228804706be)) (q (w 0x3fc22f85db0e92 0x23c3178a9d016a 0x197c01381a8839b 0x102c31d824d079e) (w 0xc3c2d885ed0c2a 0x1c7448581cd137a 0xd7c33388cd0e96 0x1d244608451008e))) (q (q (w 0x2a7405a845f0bb6 0x23c0b1862f07c6 0x73636580fc8353 0x119420186750d92) (w 0x12345b5816511fa 0x2d40d483070922 0x23343a987130bb2 0x2304228804706be)) (q (w 0x2a7422f85db0e92 0x23c0b1862f07c6 0x6a6056866701fe 0xc3c07c865f13c1) (w 0x18bc31d8375089e 0x1144023835f119a 0xc1e1f588c108be 0xc3430681c9159d)))))) (q (q (q (q (w 0x2e426c86dd125e 0x1b2436580fd112a 0x119420186750d26 0x12345b5816511fa) (w 0x2efc22683eb060e 0x242c01185d90352 0x1d4c38987230e96 0x1144023835f119a)) (q (w 0x117c2ed87491182 0x58c31783e3153a 0x2b433380ff011e 0x102c49786c88173) (w 0x26f418785ed0c2a 0x11c1af88cd0d2a 0x176c3a488c108a2 0x23c3178a9d08be))) (q (q (w 0xc1449740fd87d6 0x6c4c189510f8a 0x113407e8ac30f7e 0x3a407180eb177e) (w 0x242c05680b9018e 0x1d4c38988cd0e96 0xf8c22883850cce 0x18bc2ed87491182)) (q (w 0x2b622f808f02c6 0xc6205cc86f0f49 0x1d2c485844d018e 0x3f6317845f0bb6) (w 0x1c7448584d90499 0x1e943d18a750353 0x3f4161830f0242 0x1d54345835b10de)))) (q (q (q (w 0x11c1af88cd0cce 0x2b43a488c108a2 0x113405a80c7088e 0x117c2ed874b1216) (w 0xf8c047862f153a 0x25a43d640fd82c6 0x3f456181010f1e 0x1d2c485844d018e)) (q (w 0x114454e87530e26 0x176c3a488c107c6 0x117c04781630c5e 0x1c21d40fd815a) (w 0x10d4274838d09b2 0x23043a5890b06b6 0x11c34180d10e92 0xe341f24121818e))) (q (q (w 0xb0c4de80b90bda 0x1d4439c8749119a 0x117c047862f0bb6 0x1114090430786be) (w 0x11440238307004e 0x1d2454e80b51182 0x23c22f862f0bb6 0x199c05a80270502)) (q (w 0x11c1af88cd16ca 0x176c3a488c108a2 0x58c3178a9d08be 0xf8c07e80ad011e) (w 0x1eb42b587908243 0x2818586 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1842008535035191302),(2,548888),(3,1878070870179274802),(4,8412688185644134113428),(5,1071984270167023791),(6,56826646990458952185835531306115702790),(7,98966516703367),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(17,8121024553),(20,4685909879624235917343),(28,76473265944723369867157661),(33,1108016365720871081),(36,139105066647721),(37,1035925232752582793),(38,113263121064073),(39,56494644254892364997884182707214368774),(40,135253286338695),(49,8120721461),(57,62871559003799854209179781),(67,1376296),(71,69277353590888),(72,103669226409639227658108981),(74,17114341554),(76,562167740377451391660629528085431503536172),(80,131401304367238),(81,1153061709319880876),(82,17114325164),(83,435807185773826451725500874887),(84,31435318297265438485676052),(85,62870636581021727692275848),(86,6678410471953413242932),(91,86441664369572614550757395),(92,815244451487989784),(93,15384809751750262292499),(95,9334921799940239065116),(98,720662262310903941),(101,38690312164589149081813030),(107,11274821685),(111,14610298723676822274079),(126,6678266348518865666100),(128,58488628277434375913352859499209351189),(131,9187550532977523703905),(132,227055057289238),(134,77078356052839139217055897),(138,66498889919009148548358277),(142,9187383865151929393300),(144,6678266348518865534997),(146,477901681024119831346986328219),(147,810731503931105332),(148,572013784035041342),(151,39715351877986009869311789911239704718),(154,633902376219426050121230975028),(155,106112804978740),(157,9224227824150619873437),(158,995384038536683655),(159,38690312250158641513693254),(161,98966248038465),(168,8449500604049652498496),(172,38690312250158641513693257),(174,4722803376017522294813),(177,544993836007948340),(179,118757523628041),(180,1107991623152033961),(186,106692426442927034438590512),(189,74959636504736035951067164),(193,6896266879848449680114073011798020),(204,1121526065091354820),(205,13134550210374361489413),(206,1139537714486067387),(207,562167573797939605874769175981462533611526),(208,125359158239381),(212,15385052988466640126029),(213,487301631484059928958695479796112610729988),(217,262470492037462823644113813510),(227,17614360255191490719705165482711916583),(228,1324083581899038726),(230,63476275623067451492837408460985483270),(234,8523427179288220205191),(241,27716837426),(245,12654921346510997758022),(246,869298094323605652),(248,38690312164586949655994400),(250,9408830375624443101208),(251,1032553218662246607912077729840),(252,13135149190774270754852),(253,619028357250264050325047730330),(259,186922882850869),(260,1148557008569901229),(261,2596462899286689699925552234217520),(264,269902968825080357342314709038),(265,112163609419913),(266,1540282755513458767),(267,12483674284),(269,1589827299820945481),(270,61147084226913641971237213551484043330),(271,11658833182132286210076),(284,8449514115399096279176),(285,1540282755513049095),(287,9445881521099733975212),(289,128452426897000134244352014),(293,135255970693295),(294,107606942200102012205072461),(298,707149264137011296),(300,14905446628855839596585),(302,77378373745318368485040281),(303,17614339972782491530958064045432913926),(304,111225898266481893843738672),(315,761196308493181061),(317,7969898772228406386757),(319,136902687924377),(320,448185376945541549496243306501),(339,106390194929467784755159071),(340,1556646),(344,16510337205),(352,11275280449),(355,7121298991500185829533),(356,53199193144132843315724369),(357,4722938493354809491476),(358,14093889002891697954875),(368,1153027620096704671),(369,1031430430090764457),(370,9445881505702812721327),(372,103915996954781),(375,9408699764637844086932),(381,125906229502109),(382,140199880630368),(392,14093889002891697938463),(393,79613384027758666841413156820854191802814238750495367758068409841880490237958),(397,140200686117036),(401,1153061704017715359),(405,32039854962522750940889106),(406,136901144469663),(414,140204713124056),(415,12987084358469326438473),(417,2190757759251544668352068463411268),(429,125906229469332),(432,140204444549313),(433,108311694327940),(434,109411205955716),(435,116009819324548),(436,124804368744580),(443,11953940561512800755716),(447,112163609419908),(448,16913072217),(449,125358017388676),(456,12027736546106405347334),(457,9408884439714182586569),(460,7261914759720135192425719245905990),(461,113263121064070),(462,13208413752811003355174),(463,140754200109209),(467,247610980067397176060280905734),(469,864790638552621077),(470,13909313454321659576327),(475,3579091737046694469654),(479,14130782481694208098384),(480,9372085499664435216408),(487,15053020595190753755202),(489,112709740839044),(491,262472305979671133941301526556),(492,113809252466820),(494,14905541226988472623148),(495,120406322233476),(496,465523892044422733505524021398534720053269),(497,6678266348518865887284),(500,1153061705292939433),(502,6653026537057192525670795228815428),(503,1108016365787996326),(504,75564874335436931207626906),(508,7564052382712339865754),(510,633901773084911518938060529812),(512,1121531562716373145),(514,4722803382067185057812),(518,140204712902849),(519,59490092536499556629272611392586375200),(520,126941269766614630185615374),(522,138548934877277),(524,4722938496653680255008),(543,14631461010),(544,614083547715527965501539106936),(548,1148557009912316094),(551,815244451219505182),(553,272378244514564324466952290326),(563,418469979413970268087508516956),(564,1540300899669893193),(565,9335097462319832539309),(566,1531279404817907789),(567,106115557138601),(568,576514084925841433),(569,139654017433777),(570,77380587377136207488352415),(575,15385134048311526514714),(577,3800484191129942917140),(578,139652943691931),(580,1531277205525930013),(583,15503532179),(586,9408979013656820613184),(587,1139514621720789020),(593,140199276650655),(594,12953575596),(595,106390194929469434559201311),(599,136905774579814),(602,77380587507735645993304116),(606,63475829722052425678556518479635144798),(608,126034354072509867390173237),(609,8449509604651837218868),(610,105561237225525),(611,140754602934431),(616,17046708289),(619,7121298999747663880337),(621,15503704236),(623,15436906723),(625,7748766872050519959116361157361729),(629,14094442973685693276254),(631,119860593524832),(638,232759326447051777217921187848),(640,810734804546076693),(641,124826313813707666127364190),(647,98966516727829),(648,103670111835338168452448336),(662,8560104498502420471974),(667,8191210140627843063955),(668,1031427681311695017),(686,1040457421158785193),(691,127006546501791),(692,945855709890062768313515622452),(694,7305671845095737688088),(696,945894393597824536537906004006),(698,32946918338680239438708780),(701,107598235332395619655786537),(702,130307430383788),(703,138554371571884),(711,13503584176538181550126),(715,131407076245678),(716,139654017433774),(717,135802303979684),(719,262470492037476332790507159556),(720,63639386761100925068469608393353134146),(722,13577380158383141281863),(725,127005539819679),(731,9408965514402811355326),(734,9445872513899271258316),(740,11275280409),(750,1121523316177813639),(760,1819523526945357882),(764,9335047910074916995096),(776,14094442946197835333726),(779,7748766872050519959116362566647870),(782,869283249036443676),(784,477902286077325449020279333019),(785,869299744060907697),(786,138553767559237),(796,1026919681288339477),(806,886453928013460644046087454743),(807,139648580722783),(808,1540300898462081103),(809,19948382936384840604368900),(810,1787965337157812228),(811,87971199090697),(812,14352044320389790793794),(813,1823994134176776196),(814,77380661434346623453364254),(815,1842008532686258180),(816,76171514145718916993065096),(817,194069977038868),(818,3547445),(819,11275280488),(820,106115355779241),(821,1130533264413204676),(822,1153061709118423233),(823,14499618272979467206722),(824,12581174911410442641481),(825,163423802254450953630540414980),(827,11544084639),(828,1153060608666992819),(829,3350807),(831,3547417),(832,99135754568064471581401156),(833,1106912743459423043588),(834,3547421),(835,869278299422359576),(837,3547423),(838,999898081778991156),(839,3350817),(840,9445872497404247711892),(841,3252519),(843,3350823),(845,76473302878739515617616004),(846,14942340130748496445506),(847,1783483730447679532),(848,572010483688054813),(849,1842030525603495980),(850,1860056470998605897),(851,15237560095721850101786),(852,136904701452441),(853,135252883685548),(854,1589840493960429638),(855,125906699329709),(856,1612358492500041798),(857,1607840598483206217),(858,3350845),(859,9408978994412616229012),(861,9445872506201078988956),(862,571989053166296435671879008280),(863,1044931881915957381),(864,1153027619291390109),(865,3547457),(866,8781690621112601616550),(868,2150187984958800258232302042628102),(869,14093884486098132410399),(871,1148557009912176828),(875,316951037252255750937244737544),(876,3481929),(877,3514697),(878,229256362475570),(879,130305551278212),(880,14610298737421724516418),(881,1860043277731438630),(882,1026900988382969956),(883,900800198816596040),(884,864771401797632064),(887,1535797300042727512),(889,139100905914525),(891,463926291855605782),(893,8523422693281852891271),(895,3514711),(897,138548264091780),(898,1143994578694602878),(900,1035908187637710950),(905,3514721),(906,106115557081245),(908,684627416702812184),(910,3416421),(911,3481957),(913,3383655),(915,188022796787734),(916,3481959),(918,38690312137562053356797984),(919,80273342496864),(922,16040575151),(923,139104932790465),(924,3481969),(925,810728206269186100),(927,227057339220018),(929,38387896215216009163317279),(930,1153061707843117231),(931,9408979014204630933664),(934,4722803376018327773213),(935,107598382910851808959569961),(939,127006345150630),(940,1117012568181407864),(941,1044962122311188646),(942,1044962122311188649),(943,3137877),(944,945894393597824536537906061406),(949,14610298741271156064322),(953,572013782424141846),(954,124523196739434889154707464),(957,17114169513),(969,38386973837475527985987606),(973,9150490359409638965264),(974,126039925673850290874024004),(980,1026926830060470372),(985,815235653650137184),(989,972888031169290375),(990,1031423831812767891),(996,684616416888258584),(1000,74960817064825511073480744),(1001,1153027619291398301),(1004,7221171720673890716718013046562884),(1011,17114243244),(1015,1139516820744937641),(1016,15053020599040051101762),(1017,1032544755960121347877407989797),(1018,31435465907250673673076744),(1019,17114218668),(1020,3837377681476855341064),(1021,105015844151461),(1022,140754334720232),(1023,1535784104560762918),(1024,66796988920401885345120297),(1025,462801633332184017381191570540257448730630),(1026,1153061709319749791),(1027,9187509969790390550692),(1028,13208364209916567371849),(1031,13208364209916567396425),(1032,1035937877538168884),(1038,69822144556284778107666528),(1044,1035926878865449012),(1055,1144039663100477509),(1061,68916889154720540321357977),(1065,1153027620096696465),(1066,99517144965253),(1067,38689205319405180285083677),(1068,1026919679208005684),(1069,1148557008368713906),(1070,1144039658134380649),(1071,1126026915603955899),(1072,125357748330601),(1073,99135754595086069412732996),(1074,138553766912105),(1076,1116972980930379896),(1078,188024609292310),(1079,15503630505),(1080,1153027620096704657),(1085,864726316317114392),(1092,9372085499666247958556),(1098,144296340892049231935111367390089493798918),(1103,262472608211071987802104184836),(1108,140204242903218),(1110,9445881522745444114585),(1112,139101174472878),(1116,1540287703919870025),(1117,1540287703919820879),(1118,846776247090651269),(1119,869294245831483545),(1120,3383639),(1121,2810185),(1122,1144013269855313945),(1123,1071984270166614182),(1124,1153061709319864540),(1125,76169411045732989051043988),(1126,3383679),(1127,136904567234713),(1128,8707854093673433071668),(1129,1157564209166024768),(1130,141303955062848),(1131,1121523865060376640),(1132,13208364209916567396422),(1133,977347096280104984),(1134,1148557007965921468),(1135,1153058408301666473),(1136,140199880630437),(1137,2810197),(1138,9445854491803374813310),(1139,141304358969408),(1140,141303955308608),(1141,869283249036984350),(1142,7969682565358747648030),(1143,1153061709319733436),(1144,1148557007965921461),(1145,2892119),(1146,2596462902913688519698325548236832),(1147,2596462902913430265281293346013216),(1148,188572150300692),(1151,115457101795697489711996990),(1152,720662262310830213),(1153,141295700869184),(1154,2941271),(1155,17114120351),(1156,17114218655),(1157,3416405),(1158,2892117),(1159,29319919527915765629190164),(1160,8596867351469420511256),(1161,1955489992997716795398),(1162,103668968123693699798007840),(1163,38689205319407381657468960),(1164,21269615559049534883946869228933873696),(1165,103064505213886385210654752),(1166,1153061709319864508),(1167,139100905971886),(1168,136901949751465),(1170,1540279455971532807),(1171,135802303979668),(1172,106390158035982936407539729),(1173,8006697660043565269044),(1174,8191070527389791625358),(1175,14093889002892302204990),(1176,32644834507279763644121108),(1177,3023207),(1178,16711565375),(1179,16712007896),(1180,136903694819497),(1182,9445881521099733713071),(1183,262470492037476332793191841836),(1184,17181909208),(1185,138546921242654),(1186,9445602263833949479057),(1187,1121531560635736217),(1188,83571004670005),(1190,111225898257474694588792849),(1191,17114316978),(1192,12752068743),(1194,1044928033289609351),(1195,891805644482478215),(1196,9445872513898734067869),(1197,9445872497403912134830),(1198,77380661402821424854696095),(1199,2793781),(1200,2924885),(1201,31435797993684394429415444),(1202,103065648925529754084966432),(1203,1026904286045216792),(1204,139100368904340),(1205,12752117929),(1206,140204713124072),(1207,725165861937872960),(1208,725165861937872926),(1209,1153060607593250925),(1210,1121527164602982497),(1211,1148557007965921437),(1212,125906699329705),(1213,14093889002891899527230),(1214,1153060605781156000),(1215,1144049558168707220),(1216,140204444418241),(1217,127007083511977),(1218,77077581154466859448402056),(1219,77077581330119889500897416),(1220,13134568226422474448932),(1221,111225898266481892233060369),(1222,38689205319407381657157654),(1223,465523892308108917260798054164442099269636),(1224,1153061709319479477),(1225,9445872482559699689625),(1226,138550545940501),(1227,869298093920936096),(1228,316951037953331124175222063152),(1229,8449514117048363720852),(1230,1540287703315718166),(1232,229254349127748),(1233,711652310518341665),(1234,3449175),(1235,210562785673238),(1236,210562785673286),(1237,3449161),(1238,56826646987983072107273790602774519812),(1239,62870636653085369849487496),(1240,21269757543346214365297005674597974024),(1241,77380587534764394274947232),(1242,1153061705292882089),(1243,9076843046387410083975),(1244,9298226493818341236872),(1245,106115355779217),(1247,129662016957052695440130080),(1248,2150183033198643116711202311913476),(1249,115465624218484440495349854),(1250,1540300898059354182),(1251,2793801),(1253,140754200363239),(1254,194069977038916),(1255,9335097462319832735940),(1256,9335097462319832735908),(1257,9408979025202096021672),(1258,140204712665248),(1259,1126004373065261210),(1260,15237587135462361587806),(1261,725166955476254736),(1262,103366241001619),(1263,139100368904339),(1264,67798375982450341819159346552366448702),(1265,1026930679088717888),(1266,103065648925530853865095200),(1267,15503605929),(1268,139100368904325),(1269,38690312137562603112677408),(1270,886453928013460644046087454726),(1271,1531279404817907785),(1272,725163659088871452),(1273,1153027620096827559),(1274,1531277205525733396),(1275,8191210155471317229725),(1276,1026930678283411508),(1277,4706086062922787807425692389548168),(1278,127008962560169),(1279,12617949348),(1280,6641476438213530296372),(1281,9076816013242425368754),(1282,9445872482560639352992),(1283,1040433780048076967),(1284,99135496273106796059893768),(1285,1540282755513049113),(1286,9445881522749001547966),(1287,16510263462),(1288,3023201),(1289,2596415855751549849114834169626656),(1290,38689352906870769209360416),(1291,12101519024299711209542),(1292,1157562008733728868),(1293,1153027620096778400),(1294,103366241173637),(1295,99517749108884),(1296,180875568906260),(1297,900799096821522504),(1298,9335097462319832473764),(1299,186930197889044),(1300,14093889002891697963059),(1301,66797874337091978355015700),(1302,1603340847884836900),(1303,869298093987987615),(1304,12544920962997009711124),(1305,9445872513898734149806),(1306,139105066721452),(1307,316941969976567251741429727254),(1308,316951037510582237110236332080),(1309,7748434239113395339411),(1310,633901773896626827518304231602),(1311,77380587629359780008001717),(1312,869283245211238424),(1313,140754200355045),(1314,1153060604975915181),(1315,12617949317),(1316,12953370783),(1317,14093889002893577347166),(1318,484579704875981214396874133141171615416356),(1319,12654961887705280823366),(1320,9371810785588147454110),(1321,1144019871287582878),(1322,1121523316177813670),(1323,519972726879255024911623051732337973280772),(1324,12617949332),(1325,77380070868302693309612176),(1326,1720445434923434075),(1327,1531279404549349396),(1328,423388948413464596),(1329,106115557138606),(1330,869283249036984348),(1331,16711663794),(1332,102767107283366575902031892),(1333,864795044452089920),(1334,33249297426088778719870998),(1335,564567155771003225575670390932),(1336,17114341557),(1337,1116998822607700088),(1339,12544812889798481444884),(1340,139654017376430),(1341,103669226351078687398985736),(1342,252563344724350999821138575364),(1344,15200693637969093460016),(1345,17181909224),(1346,12819202207),(1347,1556519),(1348,1121523316177100897),(1349,7221171720671603667255883295662148),(1350,7969898751339095335045),(1351,118757994471557),(1352,136904701681880),(1353,9445863504498644082848),(1354,15717179479236734512963588),(1356,102768140539723291105624132),(1357,1108012514678292655),(1358,576527279736995862),(1359,99135754568064471178706952),(1361,17114243220),(1362,122610379243678),(1363,15503704245),(1364,135252682383526),(1365,37272551673409786611934120211424960327099275796503),(1366,58035117751989548841205824),(1367,9445872482560035258516),(1369,124807187701924),(1370,77077581330140232613699719),(1371,99135754527523827859202056),(1372,124806717800596),(1373,9445809432165856174240),(1374,135255433822343),(1375,111225898257474693448081449),(1376,1031423832416747653),(1377,1585336894332870685),(1378,77380661420849018577502383),(1379,9335178538107838931125),(1380,16510263471),(1382,1153060605781082271),(1383,13208364209916567396390),(1384,31435318265738591692029960),(1385,1148557006153785504),(1386,9445881489759759835296),(1387,516135),(1388,130307430523045),(1389,135251876954175),(1390,122057536045215),(1391,140750441799840),(1392,864774699459543093),(1393,34897276696675924069915071267949567084813504331820),(1394,1612345298226061350),(1395,38387195094810624813948957),(1396,981897982155882520),(1397,9187528013327500902464),(1398,4259616578594857141790073091914923799635935276),(1399,77380661434359819338760350),(1400,138548129177641),(1401,6494006103054195196039),(1402,74357276694911356073320595),(1403,36573585135079579229347869),(1404,761196308224704647),(1405,1031427680908943508),(1406,76472712479359561232523328),(1407,9445881489759759859872),(1408,9445872512250003554485),(1409,7379458821942680289296),(1410,70125372288515545213771921),(1411,136351522684969),(1412,136349642825769),(1413,7969930299079092404295),(1414,17114243231),(1415,1040457421158686884),(1417,9445881522749001416894),(1418,16711663797),(1419,188025011970118),(1420,14094469967244232998974),(1421,77380587534779238151790760),(1422,1026924081684324520),(1423,98966247833621),(1424,6678405983748827086872),(1425,15053020599039849799746),(1426,8560194582591139020881),(1427,9150454357554480742416),(1428,135252883685535),(1429,103366241132713),(1430,136354743525417),(1431,76473302878760408888573976),(1432,106115690905630),(1433,38689205319407381657157652),(1434,58489926435844348162081431877256413248),(1435,8560077473055761301639),(1436,130857387729065),(1437,981897982156210240),(1439,891805641797828704),(1440,972865490979594387),(1441,74959193782878819228614776),(1442,12987084341976047919136),(1443,1044931881915850887),(1445,36558191914900458294591936927297085580),(1446,972883633055670420),(1447,871548476862227118710610714641),(1448,1135000026038288516),(1450,1121524411662123108),(1451,628942455813101224312129699972),(1452,13208337187768711176199),(1453,106115557138460),(1454,139101174407316),(1455,139101174407332),(1457,1720445434923409502),(1459,9335178527112722489501),(1460,9408979019154983493822),(1461,1116985627059101844),(1462,108312969494662),(1464,815249400700018821),(1467,1603340298196131908),(1470,1153027620096835743),(1471,21269757543346214365297005674463756296),(1472,1116980678786973841),(1474,9445872506202622533789),(1475,1026924081281597608),(1477,14094388903002306756670),(1478,1148557009912430780),(1482,77380587534779787907588261),(1484,12027736547755672788998),(1485,226505301458964),(1486,138551351058529),(1487,77380661420850670529659086),(1488,196269000294468),(1491,1107989973884592297),(1493,1031423832416788613),(1495,139100368904345),(1496,761195758468890769),(1499,972883632921452692),(1503,576527279736979476),(1504,972864940955279495),(1505,135252682432678),(1506,76775866208406612676559006),(1510,633901772789619492524257509520),(1511,1153058410315178185),(1512,140754200477801),(1513,8560081976655523029127),(1517,106391412554193186776121432),(1520,1026913082138239016),(1524,9408979023553499766974),(1525,1878054376833458205),(1527,1139547611432943809),(1528,3579091737045083799572),(1530,1121531562649387177),(1531,9335097462319832506541),(1532,111225898266481892702822441),(1537,118757994471445),(1538,135251876978823),(1542,3925323181497698153069731107476221057004929040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11c1af82c30ca5 0x1d24460845f08a2 0x2b41408666860f 0x176c1f18a9d060e) (w 0x23c0b1845f0c5e 0x24bc05c428181fa 0x233414082c3061e 0x117c2ed87490cce)) (q (w 0x58c31783e3015a 0x1d8452b4281811e 0xa0400080f30172 0xd7c33388cd0e46) (w 0x176c3a488c108a2 0xf8c0568a9d08be 0x18bc0908bbf07d6 0x607e808f02c6))) (q (q (w 0x404784ab1059 0x27f453c8042815b 0x16c447f40438bae 0x9415484e7060a) (w 0x130c33981d3105e 0x1c741d0804f1022 0x44058827119a 0x1d244608451008e)) (q (w 0x242c22680b5088e 0x2a7422f85db0e96 0x23c0b1862f015a 0x732012c02301fe) (w 0x20b432887f10cf6 0x9441589831062 0x8c405882701fe 0x11440238385119a)))) (q (q (q (w 0x113405a87491182 0x1d2c4858447153a 0x117c047862f0bb6 0x49c0008163015a) (w 0x27e2012c1630002 0x119c416404f8986 0x2e6011880b088a 0xe144c185031061)) (q (w 0x1d244608451009e 0x8c405845f0bb6 0x18bc00080ad004a 0x20ba07ec08f02c6) (w 0x2efc41680fd0626 0x260c418838d0172 0x1d4c38980ff0102 0xdac54e8047070a))) (q (q (w 0x2304228804f0742 0x58c31785db0e92 0x8c405845f011e 0x49c05680250002) (w 0xfb2000c1630002 0x36c00689f107ce 0x230436d844d018e 0x1d243a983ad1216)) (q (w 0x422f85db0e96 0x23c25884b70956 0x36047862b01fe 0x1d2c4858b1f0899) (w 0x4147845f0bb6 0x23c315808f0956 0x1bbc223400d801a 0x36047845f001a))))) (q (q (q (q (w 0x44a012c6ef0899 0x2b606380db13e2 0x117c4398081004a 0x23c25b84ab0002) (w 0x12ac0008949001a 0x360118087011e 0x9654289f7042d 0x254205cc7150c41)) (q (w 0xadc00040fd860a 0x1d429b80f08243 0x23b45a688eb063e 0xe8409084791086) (w 0x1284000828f0bb2 0x23c25584b70fbe 0x741bb40f18266 0x22143978583073a))) (q (q (w 0x57c0e281d3017a 0xadc421831f1492 0x117c2ed87490e46 0xd7432c86c7011e) (w 0x17643ef8b6b001e 0x3e000828f0266 0x3c4007818d0989 0x128400083eb07ae)) (q (w 0x1f7c1ae84b30962 0x23c25584b70c56 0x31c06d817a801f 0x1764315800f177e) (w 0x23c25b84ab0002 0x162c2d3400d801a 0x1e8415e8000801f 0x36006808f0956)))) (q (q (q (w 0x21a078c6f3028d 0x1142006c023001a 0x25ba093c38914f6 0x2aac0afc7c1056e) (w 0x11c5b586530cbe 0x31c06780db01ba 0x2334389844d08a2 0x1d243a9890b1182)) (q (w 0x17642ed8a9d0e96 0x34000808f08be 0x23c31580ff000a 0x194c32f8aaa82c7) (w 0x35406780dd008e 0x2334389844d08a2 0x1d243a9890b1182 0x176c0318a9d0e96))) (q (q (w 0x4047845f0c5a 0x40b18949001a 0x5460a88a6880c7 0x1c220b1cae10001) (w 0x46c03586e513fa 0x194c30e80b3151e 0x124c19580f901fe 0x4840a88b3f091a)) (q (w 0xdc41b7838908f2 0x11141ae85d90742 0xe143a5890b00c6 0x1d244608451008e) (w 0x3454e845f0bb6 0x2d1c19487fa8243 0x1b9a0a8c95112aa 0x45408d828b00d6)))))) (q (q (q (q (q (w 0x21dc17c819313ce 0x11e4420887f0f7e 0x185407e8708822b 0x2dac20580e701c2) (w 0x1f1424681930d92 0x4544c18847110a 0x221207ec3850916 0x3f424488731306)) (q (w 0x11c09082b71386 0x1c8c4668451070a 0x1d2c3a4890b1182 0x117c2ec85db153a) (w 0xd740068001011e 0x23c315806307d6 0x12344d6856c81fb 0x11a41c28389167e))) (q (q (w 0x1e8208ac45f08a2 0x176c090c2bd0c5a 0xdc41b7811482f7 0x221208ac3eb06ba) (w 0x73643989831386 0xd5c1a888b10c8d 0x594182825712d6 0x102c26986150b5a)) (q (w 0x58c4e186c90806 0x176415b81cd091a 0x1c8c1f5835d0c16 0x1ce43a98713119a) (w 0x114402383850ea2 0x1d24460811510da 0x3f422f800102f6 0x484047800d00c6)))) (q (q (q (w 0x18e000808f01fa 0x3f60e486930dc1 0x27842d9814f0d4d 0xdb4234819f0366) (w 0xc46680cf088e 0x112c4608451008e 0x57c5b5411588be 0x2efc23380c701b6)) (q (w 0x23c31580010bb2 0x2e62090c063001a 0x4543d084cb1386 0x11c00189130da2) (w 0x1c8c466871308a2 0x1d243a9890b1182 0x176c54e8bbf0e96 0xaf4002800d011e))) (q (q (w 0x48422f800100c6 0x8c043808f0c56 0x74c282889c8003 0x362b18561038a) (w 0x176c3a48723055e 0x1754011881b08be 0xccc1554063915e 0x12b445787e50baa)) (q (w 0x1c8c00688870956 0x1b7413e80231036 0x1d2c3a485630aca 0x36000845f0bb6) (w 0x1584006860f00c5 0x1b7413e8749119a 0x159422f85db0e96 0x1c52006c0010ac6))))) (q (q (q (q (w 0x8e50d87d304d2 0x221c00040638326 0x2e9a000c00d0c6e 0xa7c50f82e9150a) (w 0xac2006c2830ba2 0x2414572408f950a 0x4864158115933a 0x53e3e580d10f55)) (q (w 0x12ac25b844f1059 0xba452c415f818e 0x175417782ab0396 0x223a0b1c283116a) (w 0x72c15583310c9e 0x1744006829f05d2 0xf12006c28302c6 0x28442d6417b86d6))) (q (q (w 0xccc2248838833f 0x20ec41684ad0faa 0x1284000800d106e 0x2c3425687e8801b) (w 0x25fa0e6c8b51116 0x174450f87e7018e 0x414181cd0503 0x4ba0e6c339018e)) (q (w 0x170c14586270142 0x25ac1078bb103a6 0x128c4a882a9129e 0x20b425687d50666) (w 0x20dc41d850f0ba2 0x12840af800d039a 0x22ca006c001018e 0x406380a192d2)))) (q (q (q (w 0x197c18789e0825f 0x11c0d488cd0d06 0x2634386870b122e 0x222c0b28ac30926) (w 0x33443788a116d6 0x1f2c0a780d101b2 0x44338897025e 0x346063835b001a)) (q (w 0x344097c5d112fd 0x3463058339018e 0x6044d8804f16fd 0x2ec4089877700aa) (w 0x2a7a0a7c82b030a 0x2a544d5801f004e 0x5c415387930e1e 0x20ac216814f0faa))) (q (q (w 0x174406380ff128e 0x7e0998001106e 0x7c42f3854b1061 0x9e416882b08f6) (w 0xaa40afc25314f1 0x74c4c189e70d8a 0x11540808450839b 0x270a080c6ff0e26)) (q (w 0x20c408087690e56 0x1e5c0bf8027039a 0x182c006882d003e 0x406888370ba2) (w 0x251c0278446803f 0x5e438689eb1216 0x143c4168ac30926 0x20dc2e8801f0f6e))))))) (q (q (q (q (q (q (w 0x22da00fc00101a2 0xba40e582ab0662 0x25a40b185d1053e 0x22d2013c2830002) (w 0x31c1418a1f0fce 0x31c00082830502 0x28040a7404f8672 0x20ba068c82b1762)) (q (w 0x15442458811142a 0xc0454186050a96 0x5c441c863f0be6 0x20ac3bd80d10faa) (w 0x174441d80c7128e 0x3464168001106e 0x53e23d833d1071 0x58e541863f1071))) (q (q (w 0x3440a781f18aaa 0x7c02788371076 0x752068c001001a 0x6c42c8839b009a) (w 0x27e4418897513fa 0x242c46084471172 0x1c34385882b0ef6 0x124c0bc84cf128e)) (q (w 0x3443db850f105a 0x13c41b883b0ba2 0x36000800d003e 0x213400fcb5d1165) (w 0xbc4427404f818e 0x346141829f12d2 0xa0c50f86ab12fd 0x31c02785d103ab)))) (q (q (q (w 0xc14094404f8c16 0xa2c4f382ad1062 0x20b408980750e76 0x64c57c811d1056) (w 0x155454142818ba2 0x19145f7847b05df 0x209406382811072 0x106441842818ba2)) (q (w 0x25f454181650a96 0x251c41588390c8a 0x1744140850f105a 0x13e0278837104a) (w 0xa0645a8a711099 0x298a183c7e710a1 0x287c183831382d2 0xa0c14085d1053e))) (q (q (w 0x15540a74281818e 0x190c01181931506 0x1f520a7c8251076 0xc1e25084ad098e) (w 0xd5c41781651429 0x24ac2a585511022 0x260454189470cd2 0x20b424988a90512)) (q (w 0x190c0a787b70a1e 0x20ec41285d10642 0x340278281106e 0x4050400d8002) (w 0x2a141748b2a809f 0x1da44e140a1865e 0x53e37e86ff0e52 0x225c0d1871d1311))))) (q (q (q (q (w 0x25e44ff856f0df2 0x3d417f80390e4e 0x1fa452988b30916 0xaa445080a10596) (w 0x222c255817f10de 0x3b43d5886903a2 0x3402780e901ca 0x13e30580010672)) (q (w 0xa0656184930cc5 0x13c00087cb1116 0x247c459404f801a 0x2b240d6829d0002) (w 0x13c45a85d50ef6 0x280a027c2830002 0x3b419b836706d2 0x7440ea80a101ca))) (q (q (w 0x182c58a8ac9055e 0x13c2e883390506 0xc563248a828143 0xba438288e113fd) (w 0x3b456482af03a2 0xa0c050802701ca 0x13ba013c04f0ba2 0xf7c1e983d90502)) (q (w 0x6e07580e30036 0x2232050c1b30899 0x172a0d9c7cd0502 0x6b426f80c1146a) (w 0x291c4ff897901de 0x75400d81b3123e 0x21bc56482af03a2 0x1744141800d0c16)))) (q (q (q (w 0x232a00dc027009e 0x11ea0d9c29f123e 0x13e42f382050776 0x3d408a43198aa2) (w 0x228c44c87eb10fe 0x2a0c2aa81158f5a 0xc6426f85cb0c32 0x38c06088b70666)) (q (w 0xaba194c5d10506 0xccc08a435d96a2 0x8142a88555116e 0xca41ae80eb005a) (w 0x247c10b82230462 0x714437829b05a2 0x174456482af0366 0xb61418339162a))) (q (q (w 0x1dec10b8af50e09 0x27fc4bc81ad09be 0x7440d9802d148e 0x21bc58a8ac9055e) (w 0x13c2e880270036 0x129200dc2830672 0xaa42cd8027835a 0x39443481d1055e)) (q (w 0x213417888bd03da 0x1ba2016c2830002 0xba40e889ff004e 0x3b458a8ac9055e) (w 0xb42e880d101ca 0x25aa013c01b0506 0x2f4434402d894a 0xaa410b81d105aa)))))) (q (q (q (q (q (w 0x1aac25285b912d6 0x11bc50e89ff035a 0xa0c000884d003e 0x298c2528ba6803f) (w 0x1744141829f143e 0x2f61418312809f 0x137c0608a03042d 0x27fc4bc86e9035a)) (q (w 0x21bc0d98a6b148e 0xabc0e88ac9162a 0x346141801f0ba2 0x34405e8b2b0d55) (w 0x6c013801f0ba2 0x484417401b8506 0x23ba00fc5510aaa 0x298424588390c7e))) (q (q (w 0x3460c28af8804f 0x152c463815f0eb9 0x174415785c70552 0x107c5828776822b) (w 0xdac1c284d31252 0x1e5c226845102fe 0x251c48589a50e26 0x1d8c3b287690aaa)) (q (w 0x12ac094892f1056 0xc142e8882d0243 0x3430581151062 0xaa4000801b106e) (w 0x15544fc844c82bf 0x1be40ff88071216 0x9c22a82290446 0x9c256882c804f)))) (q (q (q (w 0x9e3ea8001106e 0x234441c857914ed 0x245c37c848b1216 0x20b425688b902e2) (w 0x1e5c4a3882b1022 0x20dc418802701ea 0x9e3ea883b0002 0x152c463861b1505)) (q (w 0x20ec3bd8907004e 0x3415782a902be 0x400d88370ba2 0x20bc3ff8a76804f) (w 0x248410c893e82bf 0xc1418683090922 0x12ac090898d080a 0xe343cb882d02fe))) (q (q (w 0x1dcc53685e71256 0x20c42e88827003e 0x20dc00681c51052 0x6c01381d30002) (w 0x1bfc58b882c803f 0x71440885090e56 0x6ce0e988291062 0x1cec1ee801d0cb5)) (q (w 0xab4490828b0432 0x3cc07b8121060a 0x6cc4a38797105a 0x1744413800d003e) (w 0x20c40e88001106e 0x7600d802703a6 0x20ac0af855102c5 0x7c44188001106e))))) (q (q (q (q (w 0x7140e9801d1076 0x6c41b800d004e 0x19c4226401d8002 0x155441789f91056) (w 0x191454188290aa2 0x441b88311072 0x9e0e98114803f 0x441b860b003e)) (q (w 0x2a1c0af401f904a 0x15442aa88311056 0xc843218a830a96 0x74412801f1076) (w 0x4006801b106e 0x6e000888a801b 0x17442f3855510e5 0x117422d84590036))) (q (q (w 0x91c154400d801a 0x72c0da855303fe 0x7e2a589ca803b 0x247c54181ef13fd) (w 0xc62090c8991432 0x88c11882050222 0xb4448f82e90606 0xd6c0da89790bce)) (q (w 0x2b2415781210aa2 0x4862e88283162a 0x21f44bc801d123d 0x20c200ec8b3112e) (w 0x57e525860f1512 0x258a0b1c1b11449 0xa7414f81a3018e 0x7b613a87888367)))) (q (q (q (w 0x7be25681711319 0x7c64f7842d12c9 0x122c24989590f95 0x19e03380a68453) (w 0x29e35283870ee9 0x14e45598a25042d 0x8041028245123e 0x6d40408553048b)) (q (w 0x85c3e88b368537 0x2894143803706c6 0xa94559829d09ea 0x154c0da81df0a72) (w 0xc0e0ca835085d3 0x13d4184c6df09e5 0x124c0bc81f08627 0x22143e288470633))) (q (q (w 0x2a2c4b08a988653 0x1b3c2be8b8c86bb 0xdc65d084e686cf 0xcfa1bbc90d13dd) (w 0xe8e4f7839d921a 0x13ca1d6c6ad067d 0xf4e1528ab90bfe 0x1f12122c1b50489)) (q (w 0x1bf424987290d62 0xd721efc9c513d6 0x173c5fa43e385fe 0x13cc01b86de87cb) (w 0x16fc150803789ea 0xe3451b42a18b76 0x26321f5c4a9084a 0xe144f643ed82da)))))))) (q (q (q (q (q (q (q (w 0x107c3f883c50d2e 0x1134269840f06d6 0x230448587290e16 0x2621f9c6f90dfa) (w 0x1ff4563440387ba 0x277437444098c8a 0x124c20484970f72 0xc9c2db44098916)) (q (w 0x12b41f643278faa 0x103e2d88a4c87db 0x106635286d30d01 0x185a21ac7d9088d) (w 0x1bf437f87290ed2 0xe34259858d08a2 0x113e0878a1a8877 0x210c446813705e6))) (q (q (w 0xbf426885d10bca 0x3400d87a10c52 0x155423d85e4826f 0x3fc17eca830ba2) (w 0x178a233c62908cb 0x11a62a881b50542 0x3409b84670035 0x26d431888b4826f)) (q (w 0x18a4000863d109a 0x214442a813488cf 0x13c05e844e826b 0x11ec31e8631026a) (w 0x2a0c2e885550bca 0x3409b862908ce 0x13742a38036809f 0x4d643e83891142)))) (q (q (q (w 0x127a09bc0e907c5 0xda1f1c3fb0902 0x22da227cafb1566 0x237a233c5e30b9a) (w 0x1554233446f88ee 0x1adc0878ad488cf 0x12b419344c385e6 0x13c41c43278942)) (q (w 0x131e31e882c898b 0x204421681eb1171 0x25b419385551056 0x116c318883b0be6) (w 0x209400f8831105a 0x20dc314882f098e 0x154454141eb8002 0x20dc26281eb098f))) (q (q (w 0x40068629009e 0x1be448587f283d7 0xdbc22e899d0dee 0xa4c27344c589b2) (w 0x242c38e86dd089a 0x137e00088b28527 0x24c2007c25b001d 0xe34229425b818e)) (q (w 0xad43d644e98966 0x140e542892089df 0x7140e98ae51141 0x152c2aa88768a0f) (w 0xaa430d88c68a6f 0x24fa29cc1d313ce 0x1441b2456b8482 0x16364a3887e8adb))))) (q (q (q (q (w 0x22e22cdc0db0501 0xce432445b791c6 0x176e2a585388b7f 0x115c5ac82a71225) (w 0x23043918711089a 0x1b5436986d91216 0xdbc2168389142e 0x228c2c6845789b2)) (q (w 0x7ac2e885bf0bb6 0x3fc44c888d0c52 0x230c22a460d89be 0x19543f8876b0d02) (w 0x124406780dd0006 0xdbc47c88b88c33 0x10b41c480a88c37 0xad40f540a986de))) (q (q (w 0x183630687ad0c3b 0x26e2310c18504ed 0x13cc1b183f700ea 0x25542e3828b09ea) (w 0x12b410d82a68c4f 0x189c48487eb0437 0x16fc3bd842d0362 0x21fc44685510c52)) (q (w 0x14e401345bf919e 0x18342a885bf1146 0x13be0f584ef09be 0x13be277845b1119) (w 0xb1e18f82c70a05 0x16fe00088d51165 0xa2c434460d89de 0x10b428888b88c4f)))) (q (q (q (w 0x18ae277884e8a23 0x18be089811d1605 0x293a31dc58914f9 0x5641c488b90b62) (w 0x16340acc5830956 0x18a42e880271146 0x448187ad0c86 0x137c315860d09de)) (q (w 0xb1e0c482c68b1b 0x1224249817313c9 0x1fac0a78a0a8cb3 0x1f3401382c71146) (w 0x448184ab0cb2 0x137c31586430b1a 0x7ac31484ef0c1a 0x19a41a48bc2858f))) (q (q (w 0xb1c22d85be8b1b 0x83419142c789de 0x10bc48d43238ef6 0x65c3e587890912) (w 0x572277c1650326 0x152c2f445bf82ee 0x18ae2c1880e8c1b 0x299a321c2b5109d)) (q (w 0x15442f146638666 0x228c31e84568ccf 0x7ac263801f1132 0x11bc43f884f111a) (w 0xad416384df0f5a 0x2b52338c1eb109e 0x1daa339c1930e2a 0x9a41ab46758d26)))))) (q (q (q (q (q (w 0x80a192c673064a 0xed60e9875d076a 0x1f0a339c1a30531 0x11bc43a467b80c6) (w 0x18c3e646938f46 0x7c45183890d42 0x228a34ac46f10fe 0x1a5444646a7803e)) (q (w 0x19c416381eb0f5a 0x2a444c469589be 0x17a42a585511146 0x1ab644683a108f6) (w 0x1ade49488f30e4d 0x35435682ef10fd 0xb1c0f5869501fe 0x64c192469589be))) (q (q (w 0x21fc05486a6864b 0xc943e680db08de 0x119c43f46a7911a 0x1a9c3d680d50d5a) (w 0x22dc2e686671132 0xb1c0f586710d2a 0xe342cf446789be 0x11bc3d6438d871e)) (q (w 0x137c23384610702 0x189c4f342c7858e 0x59c093438184ee 0x49e255836f0c36) (w 0x22840e98a490c95 0x59e000860b024e 0x22d448381d30aad 0x1384000887d02ce)))) (q (q (q (w 0x24445c446788f2 0xdbc0f588a109b2 0xe02048c00110fa 0x192c0c98441002a) (w 0x1f2c23c860b0122 0x1fa431484ad10ae 0x40f5801b08ce 0x285c1c58802802b)) (q (w 0x1c3c48589ab0d02 0x240c21682a70e1a 0x7ac23387e9002a 0x21f41b7862910ce) (w 0xe0200ac01b0002 0x192c0c9858d17a6 0x49c45085d703a6 0x59c3f488570f96))) (q (q (w 0x21f4314860b0956 0x2282048c4790002 0x240c29c800108ae 0x6c00a8091116a) (w 0x21f43d5862903d6 0x2fac3e540158002 0x49e5108a9e8123 0x23342714167818e)) (q (w 0x119e2c183890e46 0x19dc0d8827103f9 0x53c22844df80f6 0x94c15444e38712) (w 0x155e0e98b390086 0x167e45a84e31142 0x222c255860b0c52 0x182c19c864a8c37))))) (q (q (q (q (w 0x430d887c8ce3 0x242414584408c37 0x151c29c4677830a 0x1c2c46088b91142) (w 0x19dc3f484ad054e 0x240c216874d0f96 0x222c23c861b116a 0x443e87ab0c52)) (q (w 0x40f58015112e 0x3840a88868802b 0x5460c28b6b04ee 0x1854203824115d9) (w 0x1bfc345876902ae 0x7bc22a83e70e02 0x5c439684ab0f26 0x2d5c4aa4241861e))) (q (q (w 0x9dc070886912a2 0x2421f3c15116d6 0x14140f9872502a2 0x22c426c858306a2) (w 0x29244b588a1038a 0x182c0c6831f039a 0x3f2048c0011116 0x13a452e838f047a)) (q (w 0x6a4358892f0ae2 0x1be40ef84d90b06 0x1bfc3b486fd0e52 0xdd444f40fd88aa) (w 0x68c48589630896 0xd2449781fd0ec6 0x3e44a881d1060a 0x3f4434823b1176)))) (q (q (q (w 0x31c07084d9029e 0x73413b8b6b1142 0x1fa442b87cb0326 0x18a443381eb0122) (w 0x222c255860b0102 0x41638671109a 0x7ce21985ac8123 0x58a0fec60b0c95)) (q (w 0xe630380390b82 0x8f64a88349168d 0x64c5b582771685 0x12244ec86ec880f) (w 0x228411e84070f96 0x12ac3058629039a 0x154c0fe80011116 0x40f58091112e))) (q (q (w 0x9ac04280f08123 0x10cc3c4819100e6 0x230438582a7083e 0x12b40f784550916) (w 0xb3c2f8407381ce 0x1cfc34e8139010b 0x1bb421584250d0a 0x124c0bc84050dea)) (q (w 0x36c16e84890e9a 0x21a426c86210f96 0x74c13e828b1142 0xccc483890912a2) (w 0x54a078c8b510ce 0x1a7434586dd010a 0xfac24887010df2 0x10142568a6108aa))))))) (q (q (q (q (q (q (w 0x16144d28410810b 0xe3459183cf08a2 0x6a422683750cbe 0x2243c441399216) (w 0x47c219848b028a 0x1c340aa82a7099e 0x443381390d12 0x4e60b88405095a)) (q (w 0xecc22883f3122d 0x4e40498957070a 0x9f426c808501f2 0x1bec18282af1142) (w 0x21a401e895103a2 0x46c5b580c701c2 0x204433828f03be 0xc040b885d509c2))) (q (q (w 0x1fa425688570f96 0x1dec16381eb01e2 0x216000888b116a 0xb6414a8405127d) (w 0x4e60b884ad1232 0xc144a88627129d 0x260c45085870272 0x7dc2d683850816)) (q (w 0x1c44460873908a2 0x99c153870d0e16 0x2140c887890866 0x22d43bd821910ce) (w 0x1fa425688570f96 0x40f5888b01e2 0x1c3426c84c0810b 0x10cc29c82a71142)))) (q (q (q (w 0xec3c4836b0772 0x39c04681910232 0x1f2c04281af04ee 0x3c43f484ad10ae) (w 0x222c3bd808103d6 0x2440008903116a 0x2734153403b8c52 0x181c3f484330916)) (q (w 0x9c411189090f12 0x13e410285c706d6 0x1dec2bc81b109e6 0x154c55a408d8be6) (w 0x225c2a9808c81e3 0x222c31480810076 0xb1c0488903116a 0x43d580150002))) (q (q (w 0xe244d4892e802b 0xf3c00387628077 0x1e26c843b125e 0x85a048c7390b5d) (w 0x222a08cc27104d6 0x54e48181398956 0x7ac00a8001056a 0x7be30e801482ab)) (q (w 0x1543cd817d0215 0x7f62c6820283ef 0x22842eb81d30a9a 0x2134314886701fa) (w 0x11341b7887d03ee 0x1c0433f86f91216 0x5540f789030e4e 0x540f580d50036))))) (q (q (q (q (w 0x275a0fbc00103be 0x9bc33480b90092 0xc7c0c4835112d6 0x7dc07a87e90173) (w 0xb1c0f7884d05f2 0x5400d86590f96 0x40f581550c52 0x1fa413a8a2e83df)) (q (w 0x5940be816d0f12 0x10b421289c083ef 0x8608584d30042 0x242c385844d03ee) (w 0x1c0437c88c10cfe 0x29843938491091a 0x219c15a884d05f2 0x18a432c87cb01aa))) (q (q (w 0x213417c80b884d7 0x9ac07a87e9056a 0x6c32c87cb03de 0x7ac314801502aa) (w 0xa6200ac001058e 0x257c05cc9630b6a 0x201445a4155889a 0x1fa416381ef8956)) (q (w 0x42508015095a 0x524056426f8036 0x14643198b8a859f 0xc142eb89e70b8e) (w 0xe141c482a91142 0x1c8c46684510a0e 0xdbc22686ed1182 0x28cc15442dd916a)))) (q (q (q (w 0xa416d82408773 0x18d443381850fd2 0x90645a859b0f96 0x11e437d814f1141) (w 0x384073844110d2 0x18d43e5824116d6 0x445a84550b36 0x90627081eb051e)) (q (w 0xea21f5c0c716d5 0x1864020c3b10082 0xdbc4f7842f0763 0x18f4039808487e7) (w 0x242c36c83f310fa 0xb1c22a86f90dfa 0x6443c4860b10ce 0x1f2c1f581850fd2))) (q (q (w 0x412081eb01b6 0x8340e883b880e7 0x9dc3bd80e110d2 0x4530848b16d6) (w 0x99c4a643b98be6 0x1ce4464856f0c7a 0x115453086fd0916 0x41dc81910f12)) (q (w 0x1cc1638241002a 0xee65f887ca8483 0x1ce00080730482 0x1fa4120c16f1251) (w 0xbe413a825d0f12 0x12243e581931326 0x1be4460890b0e16 0x1f2a1f9c8b508aa)))))) (q (q (q (q (q (w 0x21341f98325076e 0x5416381eb00e6 0x6c13780010f56 0xede14a802880e7) (w 0x166c3e581850fd2 0x6a43b143f3916a 0x2daa003c92f000e 0x7ac1f9c0c707e6)) (q (w 0x3c0e4440b8002 0x1fc430486970ade 0x242c39c844b0916 0x9443b187670de6) (w 0x22ec029892f0196 0x7440a783b3060a 0xb1c0ef83e712a2 0x18d419c801510ce))) (q (q (w 0x11e437d88a1007a 0x384434806b0236 0x166c3e5827716d6 0x13840f5828f116a) (w 0x83419b403d8002 0x170c2fb8049055a 0x2ccc24586050b72 0x6143f4802905ae)) (q (w 0x1f2c205803d02ca 0x7ac45a859b0c6a 0xce400a8001058e 0x161452788ba807b) (w 0x124424687f1071a 0x10cc14a89188093 0x86406f863d04ce 0x1fa407d86550ef6)))) (q (q (q (w 0x5940c881850f12 0x36c06e87cb07d6 0x443381eb019e 0x21423c40df807a) (w 0x1f2c13b80e10882 0x2dac19187e910ae 0x182c00a800103d6 0x15bc4644085807a)) (q (w 0x1ce422585af0916 0x134c38687111216 0x6443c482670866 0xc8c3f488570f96) (w 0x18f404281650c7a 0x7ac000803d01be 0x1f2a01ec015058e 0x31c06d8b6b0326))) (q (q (w 0x1c3421984cc810b 0x1e240e4c90b01bf 0x5940cb84890926 0x4031897d0f96) (w 0x63423a825c8767 0xf41d9884c84bb 0x7ac137801b00e6 0x43d58015058e)) (q (w 0xc3c319892e807b 0x21f4319859e80e7 0xece0a88553116a 0x85c59182370d45) (w 0x17ac2fb85790e86 0x8de43386050c12 0x8dc24583f30595 0x1cb416b82db05b2))))) (q (q (q (q (w 0x1fa40b88029061e 0x166c31a87cb0766 0x5416381eb0c16 0x9bc00d803d112e) (w 0x1dea165c0010f56 0x29457743b38602 0x18142bc849907cf 0x17542f983b3123a)) (q (w 0x18f442b43b38646 0xc8c3f483b30f96 0xb1c0f582cb116a 0x401e8897002a) (w 0x26201ec26f0036 0x9be4bd84cb0856 0x37e48584ad01bd 0x122424987e90f12))) (q (q (w 0x5940c682cb832e 0xece031897d0f96 0x1eac00d803d109a 0x5400082c703d6) (w 0xde43358600807b 0x12840f743eb8aee 0x7ac15a803c83df 0x12dc20688b48817)) (q (w 0x7bc3f444118942 0x124c0e441ef895a 0x6243c487cb0912 0x7bc4be8165031e) (w 0xfa435b88b4831f 0x59417c81950f12 0x3d41dc81ef12fa 0x3540f7818f0fd2)))) (q (q (q (w 0x102c426801b031f 0x7ac0008015007a 0x6c44414015858e 0x11342ef836f040a) (w 0x62c13882cf0236 0x1ccc4c5877f00f6 0x221423385830dda 0x251c013850310e6)) (q (w 0x6e2e8888f0c52 0x6c01ec2b50f41 0x12dc3ef88d503d6 0x54163863f111e) (w 0x72601388848317 0x1f7c439830f0076 0x223c314801b128e 0x23540f5803d0ba2))) (q (q (w 0x62c00a82c70c7e 0xe424d837e8037 0x15e4310830109f2 0x28643e785510362) (w 0x229421684570e9a 0x251c01385031102 0x23a432786290f5e 0xad4255863f0ba2)) (q (w 0x5425588e903d6 0x1e9201dc01b058e 0x604494403d804e 0x2ec401387828317) (w 0x1da437e87291386 0x53c3d242cf8dfe 0x18a416780270773 0x31c16380150c7e))))))))) (q (q (q (q (q (q (q (q (w 0x44a217c03b08aa 0x1ec43b8807b0322 0x7ac06d842f0f22 0xa54014818b018e) (w 0x230438581eb0036 0xec214ac03b08aa 0x2104216833f088a 0x1e643dc8b35023a)) (q (w 0x230436c870b052a 0x191431484550dfa 0xec00d82c7002a 0x7ac06d80c7000a) (w 0xb3c385818a823b 0x244c02384511182 0x1f8a14ac0c70292 0xec63ee8159004e))) (q (q (w 0xa562e88295128e 0x1ca43b48571007a 0x11422886fd0dfe 0x18a41db8913008e) (w 0x6c16380150c7e 0xf608e81eb0076 0x251c42384e31081 0x1163cc85d1004e)) (q (w 0x18fc3228629007a 0xf601d82c7002a 0x55c30a84250ad5 0xc3c3c9831105b6) (w 0x2d1a08ec1710052 0xdbc138870916aa 0x21dc3c1862101c2 0xb3c28180270f8a)))) (q (q (q (w 0x17444a3814f0762 0x5641f287a482af 0xee2167c79f08f6 0x4740ab82cf039a) (w 0x5431f86290316 0x12442498005058e 0x1a2c00d8a61091a 0x1da4460870b0e02)) (q (w 0x1be4485844d0dfe 0xf40f5803b08aa 0x5640138846823b 0x1e642e889471082) (w 0x18fc3228629023a 0x47600d82c7002a 0x2dfc202832b1361 0x1c2402a81810166))) (q (q (w 0x2ec406881130f06 0x21dc01d801b0c52 0xb1c4a3863f004e 0x5431081850ba2) (w 0x2d1c11089548167 0x55e035811b0bbe 0x10b405980e10e12 0x1f1443b81850c42)) (q (w 0x6c31f80270a06 0x542e882c7128e 0xa2c49a8a388167 0x18bc373843304ce) (w 0xee6310818501a2 0xee407081570dcd 0x1efc28181850c42 0x18a4059858309c6))))) (q (q (q (q (w 0x7ac00d859b0076 0x2ce00a85d1128e 0x1a8c1ba8575001d 0x134c59184250cbe) (w 0x1bb43858733089a 0xb6c16c84910132 0x3ec07c84051666 0x7ac0b88029061e)) (q (w 0x3e01d801b0c52 0x18a44a380b30761 0x174400d82c70c7e 0x67c0c540b3802a) (w 0x5120abc43304ce 0x10dc38c85f90246 0x19c10280b1035e 0x61c03f808904e2))) (q (q (w 0xc042c181570eda 0x9c28185550f4a 0x2cc3c78791059e 0x54163863f0c52) (w 0x6c2cd80050076 0xf4002800f03d6 0x19143148045023a 0xec16380150c7e)) (q (w 0x1162bc8038801f 0x9c426f8af30e09 0x1e3428180e10112 0x6043f6811304ee) (w 0x134c153805502ca 0x230436c870b075e 0x115c45c8a190dfa 0x1f3c01388a50712)))) (q (q (q (w 0x251c440842d0e9a 0x3c47487af0ba2 0xb1c31f862903d6 0x3e01d801b002a) (w 0x242c35282070141 0x10b4269870d0e16 0xad40074067880a 0xf9442340a183d6)) (q (w 0x3fc1d0815908f6 0x9c4e188468163 0x13a2059c723119a 0x292c07e821d0b62) (w 0x20f40e688470b06 0x124439980b11082 0x2cc376844b091a 0x5431486450c7e))) (q (q (w 0x6c0f5800f01aa 0xec22a86ff0ed2 0xb1c00080a11206 0x6060e68846823b) (w 0x474264802101fa 0x19f40588841107a 0x1234248844d0e16 0x240c05986ed0896)) (q (w 0x18fc01d80a10002 0x5431482c70c8a 0x6c0f5800f01aa 0xdd4022884481fb) (w 0x140c0a7898f0602 0x3d401387d7108e 0x124424680fd01ee 0x1bb4226844b0916)))))) (q (q (q (q (q (w 0x20f406a863f0166 0x21042aa86590f72 0x3c00089030162 0x7ac314801b0076) (w 0x5405082c70c8a 0x111c21483d6801f 0x6e37686d30752 0x1f7c44184df0efd)) (q (w 0x1ccc394898b0c56 0x1dcc08486fd038a 0x160c25b8633133a 0x3c00f88850712) (w 0x1b5a01dc0150956 0xfc03d877f04ce 0x221401d8683015a 0x3540078015003e))) (q (q (w 0x12dc25581eb01ba 0x1c8c00d403b8c66 0x1e941b7862b0712 0xec263801f0f46) (w 0x1406d800f002a 0x12cc25581eb01aa 0x11bc439401b8962 0x12ac00d803b963e)) (q (w 0x7ac0078015051e 0xfe00f88848037 0x6c007801509c6 0x54147803b0c66) (w 0x200a01dc1eb001e 0x1bf448586d90082 0xa52020c36f0df2 0x10640208455076e)))) (q (q (q (w 0x182c263889106de 0x6c0f580d5000a 0x10b400a800f003e 0x11601d863502b2) (w 0x55c3be81910c5d 0x1143df88770b06 0x3c00a846f003e 0x6c0f580db018e)) (q (w 0x1e9200dc03b0c6a 0xe840ac847b0c1a 0x114177879e808b 0x35401d86350036) (w 0x6e007801503d6 0xee3d2846f10ed 0x220c1b784671735 0x3c00d803f098e))) (q (q (w 0x8642014045802a 0x124424685030d3a 0x1c34153833f0fc6 0x113420c86ed1216) (w 0x7c263889106de 0x6c0078015000a 0x1140ac842d0956 0x6e0f582b50c66)) (q (w 0xad4022c8db1281 0x3c00a81eb0002 0xa2419b40a18036 0x255c1578251012e) (w 0x384373895103a2 0x6441c2862f04ee 0x53c3be8b1700f6 0x11ec3df858302ae))))) (q (q (q (q (w 0x2a0c2f285550a6e 0xce400780150ba2 0x12ac00d86330c16 0x6e0f580a10b36) (w 0x10d204bc5a113c1 0x1be42f5890b0e3a 0x13641b7899d098a 0xa4c2f584348143)) (q (w 0x6aa056c90b0e3a 0x1c9457288d90b0e 0xdbc26c80a1015a 0x220a058c0dd0712) (w 0x77c05880b3898e 0xe6207ec03f000a 0x24c405686d50e4a 0x3f4059836f09b2))) (q (q (w 0xad401fc03f0712 0x7ac1638015001e 0xc041ea83e68167 0x1c34245879d0b7a) (w 0x1f8c0b882a703e2 0x18f421685f30646 0x224445287c506de 0x3f625784c7003e)) (q (w 0x2244099863d0651 0xce4263801f01fa 0x4260ef80b081fb 0x10b4191821b0fc1) (w 0x476263889b0c7a 0x3f408e81090151 0x11ec4a040a9800a 0x2cc05480ff01fb)))) (q (q (q (w 0xb1c00a81eb0742 0xe32059c01b001e 0x1c342288b45094e 0x28b2084c4ad0df2) (w 0xc04301856f052e 0x374084871d0ef6 0x17cc31e81eb019e 0x4260b8800f058e)) (q (w 0xf441ea84bf173d 0x424599848b0b7a 0x12b40b888570f7e 0x22042f983230fba) (w 0x7c34985550a6e 0x1142638a830c7a 0x540f58001000a 0x2cc00d800f058e))) (q (q (w 0x257200dc1eb056a 0x180c2fc85790976 0x2ce2f986f30c0a 0x12ec57485f907d5) (w 0x2cc19a84490972 0xfc02240b38b9a 0x19ec42240458002 0x13641b780ac8213)) (q (w 0x4763188158815b 0x1be405684c70211 0x12ac1c488b90d42 0x1f140b2815c82b3) (w 0x18c4be8631085a 0x56600f8159108e 0x22e432684270ce9 0x1b5437c87250752))))))) (q (q (q (q (q (q (w 0x1364050836f015a 0xe2400781eb03be 0x122425085b68143 0x28444d8109092a) (w 0x165a050c00f03d6 0x17cc30f841b12d6 0x211c2578321081a 0x2a0c2a880a1114a)) (q (w 0x141d080fd02b2 0x7ac0078045003e 0x122406f877c8143 0x5940cb87dd0926) (w 0x18c4be825d0f7e 0x25042aa847b1082 0x7ac02280a11506 0x126c57e4045801e))) (q (q (w 0x2b616b86728143 0x11600784650089 0x3f64428a431105 0x4263e28a430f85) (w 0x5663df86a90f89 0x1e7c3d285491395 0x61e2b7874e82bb 0x173c2a484770bc1)) (q (w 0x1e942a4847a8357 0x81e2e885e317de 0x1b7410dc5ed0719 0x115422986f90352) (w 0x86c47a41a989b2 0x1c1b8814d06e6 0xe3c48980030fe2 0x6a40a789c50ca2)))) (q (q (q (w 0x12ac06780dd000a 0xa44318858309b2 0x11ec1d08911034e 0x2fbc1478b1f0bb2) (w 0x1e10385d10bc6 0x1e3c51682f912e5 0x1c6c22584890916 0x69c31889d90dda)) (q (w 0x12ac23d83a11222 0x17442f18bef0bb2 0x1e5400387a1040e 0x536023863a800f) (w 0x18c448b898d1472 0x122c3be843302de 0x11dc3ee895b10e2 0x91c2e8831f17de))) (q (q (w 0x64c12b8355060a 0x12ac0ac82f91326 0x81e1bb84ca8353 0x1c3419f421b8916) (w 0x200c001890b0fe2 0x106402089c50716 0x8761b78631085a 0x36c06e80cf0352)) (q (w 0x1fd4396825e84a3 0x17c0b785890716 0x122c3c08a39075a 0xff44388631085a) (w 0x12ac06380050fc2 0xbe41aa831f060a 0x13dc1b587f484bf 0x15e4245805f170a))))) (q (q (q (q (w 0x12944ad842d0f06 0x1fec12f854310e2 0x95c1aa8247062e 0x42417c89930326) (w 0x33c0d48a8304a2 0x11400380db01ba 0x87440b4251800a 0x6a412888190a86)) (q (w 0x1140038a83000a 0x6a606780dd01b6 0x1dfc02f84310ff1 0x21cc1fe88710916) (w 0x3f40d5854305f2 0x205453288850f82 0x2a0c06380db0352 0x28aa0d4c045000e))) (q (q (w 0x1df44ad87dd02de 0xd544388247063e 0x94617c89930326 0x2ccc3ee81651599) (w 0x9443df849310ae 0x17445f784770c62 0x17c55b42518956 0x170c31884ea84bf)) (q (w 0x2e42b782d70c06 0x1bd433281a70e9e 0x1bc438f86ed119a 0x12f2133c36f089a) (w 0x122c2498165017e 0x18c4216833f09a6 0x242c466870d04ce 0x12ac1b7844d0dda)))) (q (q (q (w 0xe7422540bf84a2 0x15bc04842678c62 0x122c25e86090ece 0x95c318842d04ce) (w 0x42417c89930326 0x124c13340918956 0x94405f809104e3 0x1dfc0cb88708123)) (q (w 0x1b6414c82d704be 0x1bd437885b50cca 0xdbc0d3844d12c6 0x6ac2a188731106) (w 0x6a40488815110a 0x24602280071506 0x2fbc05fc4770ab5 0x16b20d4ca830ba2))) (q (q (w 0x95c43887331446 0xbe44c9819313b2 0x153c3df85830c62 0x12ac27d8a830352) (w 0x1bb431889d88353 0x12ac02281a90912 0x2440228007023a 0x176446d8736800f)) (q (w 0x142456b86168353 0x1bf437f87290ed2 0x2b7450241ab88a2 0x12dc3ef8a41063e) (w 0xe242c181ab0942 0x1e04880070352 0x2462a1821d1089 0x1d3c35a82cd043d)))))) (q (q (q (q (q (w 0x1a9424987f10172 0x99c33288cd0e3e 0x1bd437686f10c62 0x21144f18a69034e) (w 0x47442385430122 0x179425584771082 0x20342e888430bc6 0x1402280070f32)) (q (w 0x82418d8aee800f 0x176448887a30166 0xbe446e84990b9a 0x12b426640918f3e) (w 0x1db43c881650866 0x251436083590e26 0x139410782270e42 0x69c0ae84d906ce))) (q (q (w 0x24742b7809109c2 0xbe43d088dd0916 0xc6a048c28f0a1e 0x11ec19e40b98412) (w 0x2463ca80910742 0x122424589770f1d 0x9f456241a98896 0xbdc45882990636)) (q (w 0x28b42b7891d05ae 0x1bd437886650e3e 0x236c48881a9034e 0x17644c0896d02ba) (w 0x26020aec5cd0be6 0x2440ae83a108f6 0x1c02287950f5e 0xc6c113891c8123)))) (q (q (q (w 0x64c23b83551102 0x5645f782f91326 0x2fc2f1415d895e 0x2fe0ae84fb17de) (w 0xbe40aec19315fd 0x11dc44087bf0412 0x15f205fcbef017e 0x1814113854f0936)) (q (w 0xbe44c988e50bd2 0x173444087cf08ee 0x1fe205fc0bf0b72 0x150c44d842d0cae) (w 0x17c36c8a088353 0x21c4228878d0dfa 0x22941c48b31095a 0x91c4ad848b0352))) (q (q (w 0xbe44c9819306aa 0x31c41187cf111e 0x6a62f180db017e 0x122c0d5c6b30e9d) (w 0xdbc48e88dd0ade 0xc6c2c9861e843f 0xbe43e282519162 0xd9a12fc5f305ee)) (q (w 0x1ed4149c993044e 0xa4c0844295923a 0xa4e48e8295043e 0x15e4270815d0211) (w 0x42612f891d0526 0x127c18d84811625 0x23742ad820902ba 0x28220aec5e30d9e))))) (q (q (q (q (w 0x1b643da825f80be 0x11440cb86fd0ede 0x2c4c12484a106ae 0x1f04458831b0c3e) (w 0xe240ae82f705f2 0x6a42f9810909f6 0x11406d80bf0742 0x120433641a98ba2)) (q (w 0x17cc36788dd093e 0xa4c17b82508527 0x17cc5f7847710ee 0xf6c2408b9e852b) (w 0x1b3c46e8297893e 0xc6c49e42c78be6 0xb1c17b82cd9162 0x22042f9829509f6))) (q (q (w 0x2fc0998bef08ee 0xb5c43842958ba2 0x19943c68299032e 0x258c37a805f0b6a) (w 0x20fc0d3844d024e 0xa661d085431136 0x230459884ad1171 0x256c245844b0dda)) (q (w 0x264c0c98355048e 0x193c429878c859f 0x230436c88b904be 0x1f3c24486ed0de2) (w 0x193a12fc389059e 0x230445c8adf031a 0x22c43e784890dda 0xa64452825f05f2)))) (q (q (q (w 0x178c14a8823111e 0xdbc0d3815484bf 0xd5c0b284cc82ab 0x187c58982490942) (w 0x1c34458831b085a 0x3f424484931216 0x206207ec2f70be6 0xbdc07e815504a2)) (q (w 0x424099829305ae 0x17cc16640fd8be6 0xe8427d815d05ee 0x6a414a825f01fa) (w 0x1c04885d1008a 0x42623b833c8123 0x210442289e30355 0x187c20d8b128353))) (q (q (w 0x15e405281ab8be6 0x15bc24580a10352 0x17342f9891d0c0a 0x203406d87b90212) (w 0x164c05141a9808a 0x14240f285a884a3 0x1b6439487391412 0x180421686fd0ade)) (q (w 0x160425080a11172 0x17cc30f8b130356 0x211c05280a18712 0xc04379884304a2) (w 0x1ee408488410352 0x1734022880d01b6 0x1c7c0c3891c8353 0x29a40aa86f105ae)))))))) (q (q (q (w 0x556420884513c6 0x8fa0c3c54312d9 0x1bb446084510942 0x18142bc848b0896) (w 0x2820f2c5f3123a 0x1972050c6f30662 0x230422884a1095a 0x2843dc84890dda)) (q (w 0x211c1c481e51086 0x4244208155030e 0x203442885cd0352 0x11400380910f32) (w 0x180c2a78ad8800f 0xa7c49385c30bc6 0x1e7c1798691054a 0x2d7449540918f2e))) (q (q (w 0xe32050c5d917de 0x42631889c514ba 0x31c04885d10141 0x18c45994091800e) (w 0x26cc58d81650916 0x178c46d854f0956 0xbcc3cf85d917de 0x55634387970ba2)) (q (w 0xbcc1aa862306b1 0x2fbc050892b021e 0x2440aa85d10bb2 0x2fba048c007008a) (w 0xbcc49380a188f6 0x1558f2e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,991336),(1,1842008535035191302),(2,548888),(3,5192923331454249480126631890034712),(4,8412688185644134113428),(5,1071984270167023791),(6,761178712884183092),(7,1157518020081156184),(9,119860593524869),(10,1116985623434821720),(11,119860593524871),(12,119860593524883),(13,761166618121928769),(14,9150400305009278091336),(15,140754200354985),(16,17678034977645317694117620348804052021059865956137472540983316),(17,1153027618821636253),(18,8191138089630942093469),(19,139654688727209),(20,4685909879624235917343),(22,106114617540777),(27,8560320698774136848533),(28,626468995062080377695061221533),(29,77380439969805804411355160),(30,636352261994514612844018991125),(31,42540427931292252322892340845166895128),(32,466885021796092413994473420688564867842101),(33,1144041314314469545),(34,76473745330340620778799168),(36,555358437195541366557671514991200508723204),(37,1035925232752582793),(38,113263121064073),(39,815244448400998452),(40,135253286338695),(49,1153027618821611673),(51,1427420573762594288438741338902993564975906822),(57,14093884486097931083807),(66,74960522020511918437343253),(67,1376296),(70,2843689419778752395658888389095560437371174977),(71,135252078330015),(72,42540427931299505951633033712005283864),(74,17114341554),(75,305313539461216559838162696966442076839531949911982142),(76,562167740377451391660629528085431503536172),(80,9335174032857601941656),(81,1153061709319880876),(82,17114325164),(83,38387232091892560859570184),(84,2854839792542893159862446100724869895408754712),(85,62870636581021727692275848),(86,11364045620447923290132),(88,348491182672033329507466594360975149039637),(89,348491518001472824769528195240929344552984),(91,86441664369572614550757395),(92,1148557008569901247),(93,15384809751750262292499),(94,1107991623890280617),(95,5192923331457459501861571792535580),(98,720662262310903941),(101,38690312164589149081813030),(104,6235715655576512004231),(107,11274821685),(111,103064505204876983174160401),(120,9408879935013365555335),(126,191585238111964298289305123168454260366091660489564180),(128,8701470671003929588632694506594325),(131,9187550532977523703905),(132,4259907860301022624467703000053778818743287812),(134,77078356052839139217055897),(138,1144051210053296294),(140,102266461036689),(142,4685941425714831753289),(144,9187343339352956584036),(146,477901681024119831346986328219),(147,31435650374687562141958152),(148,572013784035041342),(151,1144051207436148884),(154,614087477868180381861017485383),(155,5192923310904392335258634611785796),(156,136347965653087),(157,9224227824150619873437),(158,995384038536683655),(159,38690312250158641513693254),(161,98966248038465),(166,2576140873182748549373845620015108),(167,12655042965143024361566),(168,74961960866552968801099896),(169,1157561451729903680),(170,626472922890240337549801717784),(171,2596462899286689699925553240875025),(172,9187181194368711720988),(174,348491518001472829000805452895373025935513),(175,63475687685751986574617681309658234932),(177,9335097462319832473769),(179,45036324140309815610605576),(180,1107991623152033961),(186,106692426442927034438590512),(189,8560226109437932273733),(192,9371851318534012190784),(193,6896266879848449680114073011798020),(197,106390158035982936407810065),(199,42540427928823628197424088992524443673),(204,1121526065091354820),(205,13134550210374361489413),(206,1139537714486067387),(207,13023977837271366369328),(208,125359158239381),(213,9445881522749001294014),(217,465520165232149865465987661892),(227,17614360255191490719705165482711916583),(228,1144051205891997792),(230,139653480521897),(234,139654486990996),(241,27716837426),(245,92915846938676),(246,9150454352606141546512),(247,9445872512792510865503),(248,38689352906870770216017952),(249,111225898266481893843533841),(250,9408830375624443101208),(251,614076597093081968236669706265),(252,13135149190774270754852),(253,619028357250264050325047730330),(254,77682560753265417339060360),(259,316943179013094359008904085577),(260,1148557008569901229),(261,2596462899286689699925552234217520),(264,269902968825080357342314709038),(265,112163609419913),(266,1540282755513458767),(267,12483674284),(269,547208186717044953375140610121),(270,21103644626025583686781949259731607573),(271,348491518001334162182332080471791295176745),(276,633901773896694355119871631453),(283,12857055425155830581111268157990328495261701550282525106339871),(284,8449514115399096279176),(285,1540282755513049095),(286,9482671395114474217607),(288,106390158035982936407531537),(289,128452426897000134244352014),(290,9335097462316812542088),(293,135255970693295),(294,107606942200102012205072461),(298,707149264137011296),(300,14905446628855839596585),(301,45036471745794751182078020),(302,9445872482559229943961),(304,111225898266481893843738672),(307,4685909894469522104340),(309,23478191431483432608607629950603023112141241786390),(311,37729270935075693773895055549087211838553597657132),(312,4685909892269491855380),(315,761196308493181061),(317,7969898772228406386757),(319,136902687924377),(320,4685909892268954984468),(331,633902378359608692978900107420),(333,9335083936124767641753),(336,9113736533433573089444),(339,106390194929467784755159071),(340,1556646),(344,16510337205),(352,11275280449),(355,633902378470289157419278237852),(356,53199193144132843315724369),(357,337592178876828448337274789074821057871901),(366,42208019322212789358673674511078400020),(368,1153027620096704671),(369,1031430430090764457),(370,9445881505702812721327),(372,626472621728732638758105849976),(381,125906229502109),(382,140754199847064),(385,7121298999746992775313),(387,9445881482606826741812),(388,70126147164357731277897860),(392,14093889002891697938463),(393,8560320698774136848516),(394,1144052860529213632),(396,38689352906868570186063901),(397,140200686117036),(402,9445881489758484668569),(403,631424987086617696919968538676),(405,32039854962522750940889106),(406,136901144469663),(414,140204713124056),(415,12987084358469326438473),(417,2190757759251544668352068463411268),(429,125906229469332),(430,5192923313020897940781775589146692),(432,140204444549313),(433,108311694327940),(434,109411205955716),(435,9408979025202096079020),(436,124804368744580),(447,112163609419908),(448,614088081187351520360944156792),(449,125358017388676),(454,262474421489111940856354586628),(456,12027736546106405347334),(457,9408884439714182586569),(461,113263121064070),(463,140754200109209),(465,38690312155579750669811785),(467,247610980067397176060280905734),(469,864790638552621077),(473,42540427928823628197572720425215655989),(474,70126220951343372233474217),(475,4685909879623765975061),(479,14130782481694208098384),(480,9372085499664435216408),(487,15053020595190753755202),(489,77682819007702241287372948),(492,113809252466820),(494,14905541226988472623148),(495,4665340484822453391733386723770400),(496,465523892044422733505524021398534720053269),(497,130307094978716),(498,136904701575337),(500,1153061705292939433),(502,38689205310397979553898518),(503,1108016365787996326),(504,75564874335436931207626906),(505,42208019322222763697675280801077829653),(508,7564052382712339865754),(510,633901773084911518938060529812),(512,1121531562716373145),(514,4722803382067185057812),(515,74960522020514119675854968),(516,5132066193987812599193653675270208),(517,9150346227178059530305),(518,140204712902849),(519,484582529526044505097337471571690489495588),(520,9335169500115546923039),(522,138548934877277),(524,38387232132429355552415812),(543,14631461010),(548,1148557009912316094),(551,70126147047257542822797476),(553,272378244514564324466952290326),(562,140754199846937),(564,9445854487954010316969),(565,9335097462319832539309),(566,1531279404817907789),(567,1153058407294771353),(568,576514084925841433),(569,139654017433777),(575,15385134048311526514714),(577,3800484191129942917140),(578,139652943691931),(580,1531277205525930013),(583,15503532179),(587,1139514621720789020),(593,140199276650655),(594,12953575596),(602,77380587507735645993304116),(609,633902378470145021889431806105),(611,140754200338601),(616,17046708289),(619,7121298999747663880337),(621,15503704236),(625,38690312169093848221024329),(629,14094442973685693276254),(631,337592178876816058962395359715393226219573),(638,232759326447051777217921187848),(640,810734804546076693),(641,136900741767327),(647,98966516727829),(648,38689426693848164834410569),(662,8560104498502420471974),(683,139653480751273),(686,1040457421158785193),(691,127006546501791),(692,945855709890062768313515622452),(694,1107994921686679684),(698,32946918338680239438708780),(701,107598235332395619655786537),(702,130307430383788),(703,138554371571884),(711,13503584176538181550126),(715,131407076245678),(716,139654017433774),(717,4685909892268955181085),(722,13577380158383141281863),(725,127005539819679),(735,4722803376017522270225),(740,11275280409),(749,1157565308678758569),(750,1121523316177813639),(776,14094442946197835333726),(784,761195758737367173),(786,138553767559237),(796,1026919681288339477),(801,138551350435865),(807,139648580722783),(808,1540300898462081103),(809,19948382936384840604368900),(810,1787965337157812228),(812,38689205319405180285067289),(813,1823994134176776196),(815,1842008532686258180),(816,76171514145718916993065096),(817,140204444106911),(818,3547445),(819,1153058410315161769),(820,106115355779241),(823,14499618272979467206722),(828,1153060608666992819),(831,3547417),(837,3547423),(838,999898081778991156),(839,3350817),(840,9445872497404247711892),(841,77380439960798605022396440),(845,76473302878739515617616004),(846,14942340130748496445506),(847,1783483730447679532),(848,572010483688054813),(850,1860056470998605897),(852,136904701452441),(853,135252883685548),(855,125906699329709),(856,1612358492500041798),(859,314466089897996464800332431377),(861,9445872506201078988956),(862,571989053166296435671879008280),(863,1044931881915957381),(865,3547457),(868,2150187984958800258232302042628102),(869,14093884486098132410399),(871,1148557009912176828),(876,3481929),(881,1860043277731438630),(883,900800198816596040),(884,864771401797632064),(889,139100905914525),(893,8523422693281852891271),(895,3514711),(897,138548264091780),(898,1143994578694602878),(900,1035908187637710950),(906,106115557081245),(910,3416421),(911,3481957),(913,3383655),(916,3481959),(918,38690312137562053356797984),(919,80273342496864),(922,16040575151),(924,3481969),(930,1153061707843117231),(931,9408979014204630933664),(939,127006345150630),(940,1117012568181407864),(941,1044962122311188646),(942,1044962122311188649),(943,3137877),(957,17114169513),(969,38386973837475527985987606),(980,1026926830060470372),(985,815235653650137184),(989,972888031169290375),(990,1031423831812767891),(996,684616416888258584),(1000,74960817064825511073480744),(1001,1153027619291398301),(1011,17114243244),(1015,1139516820744937641),(1016,15053020599040051101762),(1018,31435465907250673673076744),(1019,17114218668),(1023,1535784104560762918),(1024,66796988920401885345120297),(1028,13208364209916567371849),(1032,1035937877538168884),(1038,69822144556284778107666528),(1044,1035926878865449012),(1055,1144039663100477509),(1061,68916889154720540321357977),(1067,38689205319405180285083677),(1068,1026919679208005684),(1069,1148557008368713906),(1070,1144039658134380649),(1071,1126026915603955899),(1072,125357748330601),(1073,99135754595086069412732996),(1074,138553766912105),(1076,1116972980930379896),(1079,15503630505),(1080,1153027620096704657),(1085,864726316317114392),(1092,9372085499666247958556),(1098,144296340892049231935111367390089493798918),(1110,9445881522745444114585),(1112,139101174472878),(1116,1540287703919870025),(1119,869294245831483545),(1120,3383639),(1122,1144013269855313945),(1123,1071984270166614182),(1126,3383679),(1127,136904567234713),(1128,8707854093673433071668),(1129,1157564209166024768),(1131,1121523865060376640),(1133,977347096280104984),(1134,1148557007965921468),(1139,141304358969408),(1140,141303955308608),(1144,1148557007965921461),(1147,2596462902913430265281293346013216),(1152,720662262310830213),(1153,141295700869184),(1155,17114120351),(1156,17114218655),(1157,3416405),(1159,29319919527915765629190164),(1161,1955489992997716795398),(1162,103668968123693699798007840),(1164,21269615559049534883946869228933873696),(1166,1153061709319864508),(1167,139100905971886),(1170,1540279455971532807),(1172,106390158035982936407539729),(1173,8006697660043565269044),(1174,8191070527389791625358),(1175,14093889002892302204990),(1176,32644834507279763644121108),(1177,3023207),(1179,16712007896),(1180,136903694819497),(1183,262470492037476332793191841836),(1184,17181909208),(1185,138546921242654),(1187,1121531560635736217),(1194,1044928033289609351),(1195,891805644482478215),(1197,9445872497403912134830),(1203,1026904286045216792),(1204,139100368904340),(1205,12752117929),(1206,140204713124072),(1208,725165861937872926),(1210,1121527164602982497),(1212,125906699329705),(1213,14093889002891899527230),(1214,1153060605781156000),(1215,1144049558168707220),(1218,77077581154466859448402056),(1219,77077581330119889500897416),(1222,38689205319407381657157654),(1223,465523892308108917260798054164442099269636),(1224,1153061709319479477),(1225,9445872482559699689625),(1226,138550545940501),(1227,869298093920936096),(1228,316951037953331124175222063152),(1229,8449514117048363720852),(1232,229254349127748),(1233,711652310518341665),(1234,3449175),(1235,210562785673238),(1239,62870636653085369849487496),(1241,77380587534764394274947232),(1243,9076843046387410083975),(1244,9298226493818341236872),(1245,106115355779217),(1247,129662016957052695440130080),(1250,1540300898059354182),(1251,2793801),(1255,9335097462319832735940),(1256,9335097462319832735908),(1257,9408979025202096021672),(1258,140204712665248),(1260,15237587135462361587806),(1261,725166955476254736),(1263,139100368904339),(1265,1026930679088717888),(1267,15503605929),(1268,139100368904325),(1269,38690312137562603112677408),(1273,1153027620096827559),(1274,1531277205525733396),(1276,1026930678283411508),(1277,4706086062922787807425692389548168),(1278,127008962560169),(1279,12617949348),(1283,1040433780048076967),(1284,99135496273106796059893768),(1286,9445881522749001547966),(1287,16510263462),(1289,2596415855751549849114834169626656),(1292,1157562008733728868),(1293,1153027620096778400),(1294,103366241173637),(1295,99517749108884),(1298,9335097462319832473764),(1299,186930197889044),(1300,14093889002891697963059),(1303,869298093987987615),(1304,12544920962997009711124),(1307,316941969976567251741429727254),(1308,316951037510582237110236332080),(1309,7748434239113395339411),(1310,633901773896626827518304231602),(1311,77380587629359780008001717),(1313,140754200355045),(1314,1153060604975915181),(1315,12617949317),(1317,14093889002893577347166),(1318,484579704875981214396874133141171615416356),(1320,9371810785588147454110),(1322,1121523316177813670),(1324,12617949332),(1325,77380070868302693309612176),(1326,1720445434923434075),(1327,1531279404549349396),(1328,423388948413464596),(1331,16711663794),(1332,102767107283366575902031892),(1335,564567155771003225575670390932),(1336,17114341557),(1337,1116998822607700088),(1339,12544812889798481444884),(1340,139654017376430),(1342,252563344724350999821138575364),(1344,15200693637969093460016),(1345,17181909224),(1346,12819202207),(1348,1121523316177100897),(1350,7969898751339095335045),(1351,118757994471557),(1352,136904701681880),(1353,9445863504498644082848),(1354,15717179479236734512963588),(1357,1108012514678292655),(1359,99135754568064471178706952),(1361,17114243220),(1362,122610379243678),(1363,15503704245),(1364,135252682383526),(1366,58035117751989548841205824),(1367,9445872482560035258516),(1369,124807187701924),(1373,9445809432165856174240),(1374,135255433822343),(1375,111225898257474693448081449),(1376,1031423832416747653),(1377,1585336894332870685),(1380,16510263471),(1383,13208364209916567396390),(1384,31435318265738591692029960),(1385,1148557006153785504),(1389,135251876954175),(1391,140750441799840),(1393,34897276696675924069915071267949567084813504331820),(1395,38387195094810624813948957),(1396,981897982155882520),(1397,9187528013327500902464),(1399,77380661434359819338760350),(1400,138548129177641),(1401,6494006103054195196039),(1403,36573585135079579229347869),(1405,1031427680908943508),(1408,9445872512250003554485),(1411,136351522684969),(1412,136349642825769),(1413,7969930299079092404295),(1414,17114243231),(1415,1040457421158686884),(1417,9445881522749001416894),(1418,16711663797),(1419,188025011970118),(1420,14094469967244232998974),(1421,77380587534779238151790760),(1422,1026924081684324520),(1423,98966247833621),(1424,6678405983748827086872),(1425,15053020599039849799746),(1426,8560194582591139020881),(1427,9150454357554480742416),(1428,135252883685535),(1429,103366241132713),(1430,136354743525417),(1431,76473302878760408888573976),(1433,38689205319407381657157652),(1434,58489926435844348162081431877256413248),(1436,130857387729065),(1437,981897982156210240),(1440,972865490979594387),(1443,1044931881915850887),(1445,36558191914900458294591936927297085580),(1447,871548476862227118710610714641),(1453,106115557138460),(1454,139101174407316),(1455,139101174407332),(1457,1720445434923409502),(1459,9335178527112722489501),(1460,9408979019154983493822),(1461,1116985627059101844),(1462,108312969494662),(1464,815249400700018821),(1467,1603340298196131908),(1470,1153027620096835743),(1471,21269757543346214365297005674463756296),(1472,1116980678786973841),(1475,1026924081281597608),(1478,1148557009912430780),(1482,77380587534779787907588261),(1486,138551351058529),(1493,1031423832416788613),(1495,139100368904345),(1499,972883632921452692),(1504,972864940955279495),(1506,76775866208406612676559006),(1510,633901772789619492524257509520),(1511,1153058410315178185),(1512,140754200477801),(1517,106391412554193186776121432),(1520,1026913082138239016),(1524,9408979023553499766974),(1527,1139547611432943809),(1531,9335097462319832506541),(1532,111225898266481892702822441),(1537,118757994471445),(1538,135251876978823),(1542,3925323181497698153069731107476221057004929040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xff20c3c6310745 0x122c24987b70326 0x6a6416882f030e 0x1a441528b95053d) (w 0xdbc1ae41a98352 0xa7c276867883cb 0x474416423f854a 0x150c11f82519062)) (q (w 0x226a0d4c5e30352 0x6a441d81e5047e 0x61c41741a98bc6 0x474418425f905a) (w 0x20b4249825f0a86 0xbe417987b71076 0x17442f181a90527 0x2820aac3a102aa))) (q (q (w 0x256a0d4c5d10742 0x26cc41d825f0916 0x97e1ac8355048e 0x85c2fb82851479) (w 0x94441d4285948a 0x91c12f8543050a 0xa4c2f1835506b2 0x17445f785e3021e)) (q (w 0x11404881550352 0x150c4e94091800e 0x4cc17982c702ab 0x182c2ec80bf1256) (w 0x2fe4b685cd17de 0x43c24082a50d19 0x8b44c98359093e 0x5742a18367044e)))) (q (q (q (w 0x182c48e86cf11ba 0x25b42e68bef08ee 0x22e40b289148267 0x9244188357085a) (w 0xc9c249861f0b26 0x20b43db88b10636 0x4cc17b82f905e6 0x17cc2e687c9017e)) (q (w 0x1c02280910c16 0x4dc24987b88123 0x150c42289e3030e 0x178c420811d108e) (w 0x274c42840bf9086 0x3a414b4137817e 0x17cc3678605047e 0x214409b89910a86))) (q (q (w 0xe7c2e885e3017e 0x1c0488799104a 0x171451d4007808a 0x1ba2048c3690b8e) (w 0x2cd43dd8a8d1682 0x1bb438584890f72 0x11dc354884713b2 0x12ac32287990c52)) (q (w 0x2fe00388e911a6 0x115438680f91819 0x104485868f0cbe 0x17c02c805d0fe2) (w 0x49c20c8a690926 0x21144f1821d030e 0x210421684ab000a 0x28945b684f08083))))) (q (q (q (q (w 0x24b401281230af2 0x150c2ca841d0836 0x93c52a402589ba 0x9c2091c5990736) (w 0x94091413781b6 0xaa41978a78804b 0x9601281db0bba 0x5762e185f71789)) (q (w 0x282454f8a5d0655 0x1bf437f86d90ed2 0xf844668a5c8353 0x1fc419f87f50e16) (w 0x33c0d489250006 0x6f2053c42d014e 0x181c27a82330056 0x49c245836b028e))) (q (q (w 0x1bcc0ae80a704ce 0x1544db81230b2a 0x160426e85430226 0x1772053c975004a) (w 0x6f4374820d14f2 0x150c01b80e701c2 0x29c3eb412389ba 0x1ee40918005004a)) (q (w 0x20340208975026e 0x18a442084e3108e 0x2fc47488d30956 0x19144738799104a) (w 0x982012c045000e 0x1de438882650e72 0x1ee40128191166a 0x1044ba8581026e)))) (q (q (q (w 0x2fc42084e3108e 0x20343cc8629104a 0x234c25580450c8a 0x1de2012c00711d2) (w 0x5940c88b7f00be 0x125c3dc80e914de 0x278c0c3848b0926 0x10b4255880d108a)) (q (w 0x177455640419082 0x2eac1258a7912fe 0x1aa402089750506 0x234c32288e70c52) (w 0x2b240ee404191d2 0x2f6c14187bb055e 0x21ec24989d90e16 0x211c08e884108ee))) (q (q (w 0x18a4012828f0082 0x12ac02286450f32 0x174400388e911a6 0x1da43088604800f) (w 0x115453086ff0916 0x2843228bce804b 0x21a020c00701fe 0x1c02280a18572)) (q (w 0x29741c686b0814f 0x40406487690e56 0xaba05fc6310956 0x2c6c09e820d03ba) (w 0xa0c5ae89b3170e 0x263a091c64505e6 0xbe401280f7029e 0x112c249848d0f6e)))))) (q (q (q (q (q (w 0x1c6c126819b017e 0x136431889d90dda 0x202c4138829105e 0x11ec2a781231062) (w 0x10405385e50bc6 0x1c07f80450956 0x153c09140258c8a 0x1794416847b179e)) (q (w 0x9405086450bc6 0x174400380ff008a 0x28fc2a7847a804b 0x127a020c6450bc6) (w 0xc842408aef0312 0x12d436788dd13aa 0x153c09186451076 0x178c2f2847b0a92))) (q (q (w 0x1cd4051413d8c8a 0x20ec45880a50147 0x11409e82f705e6 0x94322800701fe) (w 0x13aa012c5d1014e 0x13c209ec6290b86 0x12341b5832b15d6 0x2694225844d138a)) (q (w 0x4f43b187651216 0x12ac41e85c10bf6 0x183c5448846827b 0x115437f87691496) (w 0x2c6a0aec6310956 0x112c2458493092e 0x1c6c126819b017e 0x12ac2c189d90dda)))) (q (q (q (w 0x274c26c88510c62 0x15242a78847108a 0x17942f1884308f6 0x114406800701fe) (w 0x940538825107a 0x76c4ef86e8808b 0x32c23888470f72 0x27fc52381b9108a)) (q (w 0xc14542891f038a 0x17745268844817f 0x16242c585b10bde 0x2c6430a8613108e) (w 0x68c0288b15060a 0x277c4f489ff0dd2 0x124c24687b9092e 0xa0c314883d14c2))) (q (q (w 0x9405388250756 0x1da437c871d000e 0x23a425584550dfe 0x1f5a065c04511a6) (w 0x2b2415882af017e 0x12ac14180cb01ea 0x11431488d311d2 0x9400380a7104a)) (q (w 0x130c09940078ba2 0x11608e889c804b 0xdbc49840a78a86 0x96a065c893017f) (w 0x29c44981e506de 0x3f2099c5630abe 0x2fc44986671012 0x36c24486ed0e46))))) (q (q (q (q (w 0x11dc45688790f8e 0x158c2b0855f17de 0x3f600388490c8a 0x212432284650141) (w 0x78c38d41a9800e 0xdbc05f8b770522 0x21e445780a71126 0x6a43d3847701fa)) (q (w 0x178c5f785630abe 0x29e00388490c8a 0x21e40998025115d 0x19142f18bef08ee) (w 0x2124053883305e6 0x15240914025800e 0x9423d80410aaa 0x2fbc053883305e6))) (q (q (w 0x1c42486450bc6 0x1e2e88007110e 0x1c28d86450bc5 0x1065e88006804b) (w 0x20342a086a91081 0x29e3058027000e 0x149c40689471081 0x1c05388470a52)) (q (w 0x178a053c0250f32 0x146c05380fd91d2 0x2b6c51440a7800e 0x9c050412384fa) (w 0x29c3058025108e 0x4ce3af86148143 0x13e20d4c5790a05 0x1f5c0d48607015a)))) (q (q (q (w 0x11341b5802102da 0x19fc332890b0e16 0x124424685b30bd6 0x1c0437c88c10916) (w 0x146c22a8a6102ba 0x18a406a84ab107a 0x14744228529101a 0x2d9c2814021800e)) (q (w 0x2ccc09e87d70916 0x8408180f301ea 0x14a428e880d108a 0x10431486590f72) (w 0x9400380d50142 0x23a010c4ab014e 0x16ac48f89ff0372 0x21bc40640418506))) (q (q (w 0x23e42380070a6a 0x3d41f68a470811 0x29e43eb891f0bba 0x21144ba80410496) (w 0x146c4238283011e 0x18c430580a7000e 0x1060128021104a 0x13d427c85ff1565)) (q (w 0x6d412285e70776 0x203442088450bc6 0x10429485270a3a 0x1c28d8021104a) (w 0x1c28d80fd004a 0x8446985e28043 0x862e880070a36 0x8442486451505))))))) (q (q (q (q (q (q (w 0x1d62003c0070a36 0x247446e83fb0902 0x2da40d585931162 0x86104831b1626) (w 0x13c401985fd028d 0x634170402589ea 0x242c23680988067 0x1824386870b0916)) (q (w 0x864113872d09a6 0x1294318816f0866 0x21c41aa8789060a 0x1fa40f781931326) (w 0x18c442b40418066 0x1043f487cb011f 0x136a020c1ef0066 0x29e17b80a1894a))) (q (q (w 0x2f32020c8a10082 0x22c457783530902 0xc843a2818d032e 0x10445a89d5081a) (w 0x22843d580050bae 0x1060038001002a 0x38c15781db10d1 0x2c045ae828301d6)) (q (w 0x1eac020883705e6 0x138400380011142 0x2b624987ca8083 0x222a07ec4ef0326) (w 0x10600380010082 0x1292010c5d30041 0x264c1aa813d97ee 0x1fa442b87cb0326)))) (q (q (q (w 0x1eac31880a70066 0x8445a84ab09ba 0x10444b887d0a8a 0x29e00380011142) (w 0x5760c980e9155d 0x6a627883790d75 0x6f614185d70d55 0xbcc0ae81a90af2)) (q (w 0x21f42a280a7106e 0x10444b84dd0f56 0x29e00080071142 0x122c0d4cc0304cd) (w 0x264c1aa824712b6 0x3f409b87cb05f2 0x11e401088b50956 0x6e435541e38742))) (q (q (w 0xa0c5af85d703cb 0x1eac05381e3106e 0x44508041112e 0x4f41ac4041800e) (w 0x2aec00540a786aa 0x29c17b88b1094a 0x10444540a789ba 0x2402020c0070002)) (q (w 0x76c145886900ee 0x1de2eb82a9055a 0xdcc212858b127d 0x132c188897b0c2a) (w 0x242c3858769088e 0x4f637c88c10dfe 0x184c2c58589081d 0x2cca0f7c3110c2a))))) (q (q (q (q (w 0x2c9c06d849302ee 0x136c03b820f0f96 0x8ce18f822786a2 0x29f41e583cd012d) (w 0x7ba001c0dd0006 0x1bc4466871f12f6 0x33c00140978dda 0x4f4225823b138a)) (q (w 0x39c0e082348007 0x9943c48b810112 0x10942d28a390ade 0x8ec4e286c90b12) (w 0x1ccc0f78765134a 0x124424680990e36 0x129410c80970006 0x1f2c11383050692))) (q (q (w 0x228411987e910ae 0xa3c43e888b0c52 0x5440f81a709c2 0x215c3f440038002) (w 0x4f60c9818d0f96 0x7061a282f709b5 0x961bd80e70049 0x242c466870d04dd)) (q (w 0x4c20f7c4470dda 0x51c0a285f501c2 0xdac0f7848b0c0e 0x15e451284f10456) (w 0xc1425283170432 0x151442b87cb00ee 0x8cc44b87e909ba 0x1409e81c10006)))) (q (q (q (w 0x54c31488a10f56 0x21f402089031116 0x532001c001000e 0x271422a85ad016a) (w 0x230439c844b06ea 0x1c2c388890b1342 0x1f2a05ac4cb0e1a 0x4c624584931096)) (q (w 0x2c9c05ac4330169 0x2d20a2c00104ae 0x25c22540b584ca 0x2d745af80c70346) (w 0xd441828a2f0fd2 0x222c270813105e6 0x1e240cb8001002a 0x2c740988145016a))) (q (q (w 0x222c00a881f09c2 0x6f204bc2f30002 0x13742a280b588d6 0xc41b8097112e) (w 0x22843d5800510fa 0x1040a989030c52 0x46a001c001000e 0x8741b7812700aa)) (q (w 0x426d88a0812f 0xdac0b34127800e 0x2c9c27b814700be 0x83c2bc8221044a) (w 0x207c1a4812705f2 0x137409b87cb002a 0x22840028097112e 0x11e407e81a90916)))))) (q (q (q (q (q (w 0x54c44580030742 0x43d580411206 0x2d2c0a34127800e 0x17d45a787890112) (w 0x1fa404c86070e16 0xc7c18b82190af2 0x49c1a88305094a 0x6a42458491091a)) (q (w 0x1f2c17c8097112e 0x1eac00280fd026e 0x240c44581530c52 0xc1d084790002) (w 0x45a04bc0070082 0x6a424987cb01d2 0xd2c55341278002 0x11e404b8837024e))) (q (q (w 0x240c44580030742 0x43d588a10082 0x29743644003800e 0x132c21582150b3a) (w 0x13c434d84f48083 0x14d44be881e812f 0x1eac2558631027a 0x29c44b4127800e)) (q (w 0x146c318813d024e 0x1c45087ab0006 0x1c3402040a78956 0x242c02388c1119a) (w 0x12243508a610dda 0x7f2020c4ab01b6 0x49e04085d703a6 0x228428d8535103e)))) (q (q (q (w 0xeec089413190fa 0x124c0204145822e 0x123404c86ec8083 0x31c0f7844d0922) (w 0x12941b581450432 0x73403b8097060a 0x1043e582f9004a 0x4f4098889709ba)) (q (w 0x1425580a70c52 0x22843d580030a36 0x182c003887d051e 0xb2a012c0071116) (w 0x2b4c12e87cb02ca 0x2cb440f87ab064a 0x22d444580070042 0x228400180251206))) (q (q (w 0x14ec44b4025800e 0x3f44be881f03c6 0x1c3d5888b0956 0x46c035840680ef) (w 0x150409b881f0f96 0x54c4458479027a 0x1c3d580770c52 0x14cc44b40778742)) (q (w 0x1dc48188b50042 0x1c4508003004a 0x1de26e80b4804b 0x1dc596886f103d) (w 0x6ec27a40a78a36 0x29c00140b586f6 0x1c01288371142 0x2bec0da8036804b))))) (q (q (q (q (w 0x14cc40f889709ba 0x29e1d0851b0a82 0xd4a098c53f0f29 0x51602184a504d2) (w 0xa2c3ab414d8c16 0x281c35e8167894a 0x58c0a682e70cd2 0x146c29887a309ba)) (q (w 0x943d2879f0262 0x2cbc48e41318006 0x164c0fa88b10902 0xc6c5898b690356) (w 0x174c29887a30412 0xc3d281310f5e 0xaec0434131804a 0x6a629f8be0829b))) (q (q (w 0x1d5a0dec14d0049 0x80c33483470512 0x70628d8a1b03a6 0x2ce414585d70495) (w 0x1d443086e70086 0x182c0e0808100d6 0xc0128131037a 0x78e334820280d7)) (q (w 0x1efc439862d0081 0xbe450381e30102 0x6f403582f705ce 0x94001851b000a) (w 0x18b442b406b8262 0x12dc03187c5110a 0x1ac0a6825d0fc6 0x208a035c131004a)))) (q (q (q (w 0xd8c04b414d8a7e 0x120400b80190026 0xfec05c8b130356 0x5342e988dd123a) (w 0x4e28d81a909ba 0x22c400bc59316d1 0x4c0d4814d0172 0x1f0c25688568027)) (q (w 0x6629886370fc2 0x640dec5311105 0x6612e885d064a 0x193c42b80630f9d) (w 0x120457740638fda 0x174c05c88dd1626 0x7bc31b806283df 0x9740f7406384ba))) (q (q (w 0x64031888f03df 0x18e2c985148033 0x20426e88810ba6 0x1afc0ff82030386) (w 0xb9c4588669140e 0x146c009801905ee 0x12b457b4019851e 0x9743e287e3110a)) (q (w 0x229429f8819064a 0xc098806b0032 0x31c5ae4019804a 0xc29f808680d7) (w 0x58c0a24131804a 0x182c28d885909ba 0x19a450381fe828b 0x137417181b502c6)))))))) (q (q (q (q (q (q (q (w 0x2ccc06387a88387 0x1f843e1849302d6 0x7d6255862d0a62 0x259c12e815d037a) (w 0x9428d81450386 0x51600181310032 0x1e5c415808103c5 0xbdc17382f3140e)) (q (w 0xc28d8131028a 0x7d444241458032 0x14fc40c825d0536 0x1e9443b883102ba) (w 0x640128003028a 0x6ac0c68aa4828b 0x174c47887471626 0x4c0d4814d0172))) (q (q (w 0x6a629f8818829b 0x7bc42c414d829a 0xf8c48e41bd9076 0x70c42e88f1021a) (w 0x43628d81bd02ba 0x20c414d85311121 0x20410141bd90ee 0x19a4503882b03df)) (q (w 0x43417b82e705e6 0x5143e4814d037a 0x94001851b0032 0x6601280030a7a) (w 0x4361bd81b7161d 0x1e7c00c86410399 0x49c43041458262 0x3845b541278a36)))) (q (q (q (w 0x8f41b289fc829b 0x6f60c9810d029a 0x49c26e81630141 0x281c0f141278a36) (w 0x94093814483eb 0x49e00181310032 0x8f40a682770e11 0x20c402087c50326)) (q (w 0x229404088910472 0x1e9443b8531110a 0x49c28d8629000a 0x9400180070262) (w 0x9429e80190c82 0x2040e040038006 0x22743d3853f1036 0x21e400388a70002))) (q (q (w 0x6f43e340198006 0x70c48588330912 0x2d8c40d88930ec6 0x22bc29f85310956) (w 0x643148641110e 0x428d889d0f4e 0xc43c8007114e 0x9604081f48033)) (q (w 0xb9c012853f1035 0x1e9c43c801905ee 0x229c000851b113a 0x429e80070006) (w 0xe0038003114e 0x1ccc12b81f30f11 0x4f44ec835910e2 0x104444585830c62))))) (q (q (q (q (w 0x663d580330fd2 0x6ac5f482490b2d 0x22d419085d506a6 0xf1a00cc4fb0032) (w 0x2c6c028810f0342 0x2d742ac8b011366 0x9e2012c06d0506 0xd54154819713e6)) (q (w 0x940dc84a506a6 0x2d7c07580e310d2 0x1204172402596ba 0x65c1a9849f04f2) (w 0x6401288368067 0x1eac45384fb002a 0xecc445401990fa 0x147444b829b106e))) (q (q (w 0xc00c8529103e 0x66003887d0f56 0x12c1c28b250b59 0xd444cb89c504ae) (w 0x13ec18f82a9029e 0x964ec87330b06 0x2b3c52e8311038d 0x1bf437f87290ed2)) (q (w 0x10626c845508a6 0x133c2f6814b08fd 0x194402483cf0ec6 0x3e40a7865f0212) (w 0x943f4804101f6 0x934272836b0ae6 0x13640d3857b0336 0x160c27d8559112e)))) (q (q (q (w 0x4f44538015103e 0x276438d870b0dda 0x112c44a844c804b 0x271422a838f1226) (w 0x1bb4453814f0ca2 0x18a40a7404193b2 0xf140638a268093 0x16b4025841f0226)) (q (w 0xd441548257132e 0x181c2e080968097 0x112c226848b06d6 0x12942bc80c701ce) (w 0x27141c2804b1702 0x160c44584fb0092 0x1ccc37688a7002a 0x1152024c62913b2))) (q (q (w 0x7140f4404b829e 0x25e1a882a904ae 0x4261a489af0949 0x12441d381a5012e) (w 0xef4225844d0306 0x2e0408d89c5018e 0x12c07d80f9029e 0x9043c4807d0092)) (q (w 0x1f2c01284e10082 0x1a64376870b0912 0x14147813d13b2 0x207c445887d0f56) (w 0x9631488a7002a 0x31c3e586ed13e9 0x20dc5ae8baf13b2 0x222c31487ab004a)))))) (q (q (q (q (q (w 0x5dc0f689fa804b 0x124c42b8b330fd2 0x8f404284070f96 0x225c040829b106e) (w 0x146c294851d103e 0x240c0a9888b004a 0x1eac43e80190c52 0x200cc003000e)) (q (w 0xc00c80258a4a 0x1060c68ade8033 0x1fa425b808f1115 0x28a020c7ab0082) (w 0xbdc02088b50636 0x20dc17c87cb1162 0x106003801905e6 0x1e24265807d0591))) (q (q (w 0x2ccc48581770e1a 0x23c24984890fd2 0x54c1a6834f1116 0x36c02086291206) (w 0x21f43e588371162 0xbcc17c80070f56 0x6600180250032 0x9644584ab01f9)) (q (w 0xd5418281291115 0x14bc10f4025804a 0x1fa425680fc8083 0x225a024c18d1116) (w 0x22d402083550172 0x52012c049004a 0xc012881f0a4e 0x1c3d588a70032)))) (q (q (q (w 0xdbc4008b1a804b 0x10629781df09c2 0x216297811d1115 0x82405c83fb0065) (w 0x22d448e88dd0e8e 0x77c0208897010a 0x149c0f5403382ba 0x9441b8033103e)) (q (w 0x1eac45380190006 0x1a844454025800e 0x275445a40338712 0x1f2c41b80490066) (w 0xc01282f905e6 0x9600387ab0032 0x222c019c5270239 0xc00380251206))) (q (q (w 0x14ac00040258032 0xe0018019004a 0x6625586310cb1 0x2c22012c2490015) (w 0x106003800301fe 0x22d2024c60b0399 0x10440f804907d2 0x10600388a110fa)) (q (w 0x29845be80f50fd1 0x2c6c0df848b148a 0x28740f2808596be 0xa0c5af85d70956) (w 0x2284001806b1116 0x77c0038041106e 0x15f41168b5e811f 0x84478891d07f6))))) (q (q (q (q (w 0x20dc450808f116a 0x1d5a010c0070082 0xa0c0e987ef094a 0x20dc010881f011f) (w 0x8600388a10082 0x1c01082f3160d 0x5a020c00301fe 0x5e45882f70636)) (q (w 0x78c35f81670fa1 0x207c2a68a070cd2 0x8417b82e70082 0x8600388a110fa) (w 0xc020c0ff160d 0xfe205cc0070147 0x2ec2a28383023e 0x197c1e483c30246))) (q (q (w 0x107c591839503b6 0x21a402a805b00ae 0x277c0ca810b09a6 0x1e2433f870b0ed2) (w 0x1be446086ff0f96 0x124c24686b70e02 0x3d41f6816d08aa 0x175c01a85670fd2)) (q (w 0x2e40358b5d16be 0x228443e8867114e 0x11f444581530c52 0x240c003800301fe) (w 0x73440f40358042 0x20da02bc0070c82 0xbe417987cb0032 0x240c4458057006a)))) (q (q (q (w 0x21f400188a10042 0x8a42674019800e 0x27640b285b90e16 0x12943188355055a) (w 0x12ac50e80850372 0x1ac445828316be 0x1c29481df0006 0x1c05c8a730172)) (q (w 0xd60c7888a8043 0x225a02bc0070006 0x20dc174805b8a3a 0x8440f801500ae) (w 0x12a010c007114e 0xc7c04b404b8a52 0x24a43f4849313b6 0x41408180f5099e))) (q (q (w 0x68c34c870b0096 0x14a405c8b5f13b2 0x54c48186290006 0x7ea025c0071116) (w 0x25ac09282170512 0x62418f85fb0af2 0x3d424587e90072 0x7dc1358b330f96)) (q (w 0xba441b80d50cb2 0x5428d851d112e 0x54c445804b103e 0x229c00180210c52) (w 0x6600c800710fa 0x1c00c82f30145 0x84016881e8043 0x1c00c88b105ee))))))) (q (q (q (q (q (q (w 0x4e00981a88033 0xaf441581cd1061 0x4292860b010e 0x205c03b81a88043) (w 0x23c44840398a36 0x1494010803912f2 0x8616280010a62 0x149400983e91189)) (q (w 0x70c45240138002 0xe41f4851b10ba 0x429885250026 0xc00c82c50042) (w 0x22c401680868027 0x6400982c505ee 0xa2c15540138006 0x74c18e839506ca))) (q (q (w 0x43402189fd0bae 0x20ac42c85251062 0xc2e48001057a 0x4e00986410032) (w 0x8600c85310001 0x2242016c5250071 0x25e404780398a4a 0x4c1628021005a)) (q (w 0xbcc00c80010006 0xd440f40138026 0xc00388370172 0x8629e80008033) (w 0x19a00cc0130032 0x9ac07b80f303ee 0x10440f80150a66 0x35409b87cb05f2)))) (q (q (q (w 0x229c41b81531116 0x18a40098003000e 0x6600980210032 0x222c08e8aa71141) (w 0xb65af81b9094a 0x287401681390109 0x77c2a0828300d6 0x6417980130006)) (q (w 0x6d4227402d800e 0x148404788a0806b 0x5428d8035112e 0x4c1d0802d103e) (w 0x1c453801905e6 0x3d40b684fc805b 0x228403585670fd2 0xd6030854109c6))) (q (q (w 0x29c021c5271141 0x222c01a881f002a 0x229c016862902a6 0xbcc0098003000e) (w 0x6600980210032 0x541f480170085 0x29c44538041103e 0xc0038903116a)) (q (w 0x4c01080190026 0x203429281808007 0x1c42680010a7e 0x4e00188410c16) (w 0x174c10b8a0700c5 0x2cec1bc89ce802f 0x5c14685cb087a 0x43437481630726))))) (q (q (q (q (w 0x211c07885d309ba 0x17cc2988525108a 0x14f4420801310a2 0x428d853f101a) (w 0xe0038003109a 0x247c0e7802503fd 0x175c1f7400792f2 0x6609d82168027)) (q (w 0x181a010c2b30005 0x207a012c5f50932 0x2662010c8370042 0x1824302856f0bd6) (w 0xd654284da805b 0x181c2bc8a850031 0x160c4ba87a48033 0x35c00140418b02))) (q (q (w 0x1e5c49589408087 0x10c4058003057e 0x1edc0c8811a8097 0x1ddc385807d1586) (w 0x20c428d815713b2 0x1aa449585e71052 0x12ac15f87970ba2 0x18a431f882d1076)) (q (w 0x10c415880b0096 0x15bc55f404b8006 0x1504271889080af 0x85c1448a6680c3) (w 0x16245404063950a 0x29da033c4230d4a 0x15c468406b89c2 0x144437e848b0e72)))) (q (q (q (w 0x18f4216854108a2 0x15e41883a11022 0x12b422483330fa9 0x15e41d80570942) (w 0xccc506850d120d 0x1c740fc88d080ef 0x2dfc386848b03ce 0x1f540b882a703e2)) (q (w 0xc1c41789f900ee 0x18f402b896d0a86 0x15041d08003085a 0x20b441d85cd0c7e) (w 0x15e02580431016 0x162c2b983dd15c5 0x1ce43868261157e 0x1bc4485869d119a))) (q (q (w 0x1ac248848d0dda 0x19c4138833030e 0x12ac31982630a82 0x264369406b885a) (w 0x86402a83dd153e 0x209c41980350226 0x1563cb84ab0c66 0x82c39e833b137d)) (q (w 0x1de216863304c2 0x1563cb818500a9 0x1e4c5bf805d1529 0x1a7402a87d502e2) (w 0x124424680c70f6e 0x27e40c3806b0926 0x1dc2c08975105e 0x12ac2168251057e)))))) (q (q (q (q (q (w 0x19c41388330742 0xc31982630a82 0x10c4058057105a 0x164c00540438096) (w 0xa2409682d48097 0x15dc10b80a50eb2 0x12c37986070af2 0x22c1ff404b8be6)) (q (w 0x15dc1bc849b0872 0x86021802080ab 0x15e0618487087d 0x1ae144885f05aa) (w 0x15ea03bc2831755 0x18c419f40858a46 0x23e00286528117 0xed204bc45b0501))) (q (q (w 0x157c10840a38a9a 0x2e61af838c814f 0x82a05dc63111ed 0x118c28840c38c62) (w 0x3ce29384e281e3 0x2ca07cc63502ad 0x18c40af40b38a9e 0x3f622d840481f7)) (q (w 0x2ca081c4630239 0x1bcc00c40b38c7e 0x4162a4896c8033 0x173c4e98abd0e09) (w 0x42e4ef89e90506 0x25b438280510bb9 0x27a44ef810b0a86 0x1eba085c2830b9e)))) (q (q (q (w 0x2204354810d857e 0x672087c00313a6 0x92c07782170182 0x223c4408975119e) (w 0x150c26e81b912da 0xa7c50e89ff021e 0x3be08582830b9e 0x247c2a1824b0015)) (q (w 0xa0c2e780ef021e 0x204c082882281df 0xc643d940ef81de 0x1f3c15f87af09a2) (w 0x42c27d89d31136 0x16040ba84d4820b 0x5e44ba8493085a 0x1f3c447854104c6))) (q (q (w 0x150c541896d0c52 0x25b2082c10b020a 0x3bc082882302aa 0xa077c0430006) (w 0x2f043c64105857e 0x3ac07184330e0a 0x193c386800909aa 0x124c2258b331216)) (q (w 0x1ebc1e0847702f2 0x13444478823020a 0x233c08640098006 0xc41188810012) (w 0x2942bc8b8c8013 0x18fc15689d31322 0x1b8a075c2830ba2 0x120c56886ed03c2))))) (q (q (q (q (w 0xe8444d883f14be 0x18a085c52f0712 0x247c32789ff0372 0x223c2498ac901e2) (w 0x42c086888909a2 0x3ac45288230012 0x3bc02180030ba2 0x3ae3ff8a5e8013)) (q (w 0x1e3c4b48abd1641 0x3be14185d1012e 0x3c65d7809702b1 0xc08284fb01de) (w 0x179c2a488728217 0x24085810511b6 0x1e92085c5d10086 0x177c1e140f181e2))) (q (q (w 0x1a4028802d078a 0x107c590848b06d6 0x25a4225844d0eda 0x1ccc07c8bf905fe) (w 0x98c2c1878f0dda 0x1e8c291809713b2 0x12ac14185d10f3e 0x1efa016c0030c6a)) (q (w 0x2c2c1ef410d812e 0x1f4264836b083e 0x1dbc225844d17f2 0x276407c86ed0e66) (w 0x18d425580970b06 0x27643858ac280fb 0x146c03e87c3021f 0x2ebc08684770bce)))) (q (q (q (w 0x12ac2e880f1005a 0x1e92016c0030c6a 0x2aa03ec877119e 0x1a404d8a8514a2) (w 0x945908ae9162a 0xbfc4b482fb00aa 0x2fe43c7856f083e 0x1ccc3b68ac30b4e)) (q (w 0x1044ec80f90e16 0xce43cf852904c6 0xc31a84ab0c16 0x1efc294810e804b) (w 0x1f401288cf175e 0x12ac31a8105005a 0x24cc56740258006 0xabc20f81c517f2))) (q (q (w 0x1cbc028806d0786 0xa7c0d980e306d6 0x18a428d8283148e 0x153c44184d90bca) (w 0x1f7a016c5d10bce 0xb5c48f832d15ce 0x2ebc3e0802d00ab 0x21cc3d082630b06)) (q (w 0x94442810511b6 0x10c00182830216 0x25c3e240258012 0x21a03ec885005b) (w 0x7840754025804a 0x2dc440e409b8906 0xa0c01a897f055e 0x2ae07787a0806b))))))))) (q (q (q (q (q (q (q (q (w 0x160406183050559 0xa0c2e884ab12ea 0x1e94297810281d7 0x247c35740ef8f42) (w 0x3c6533832d150a 0xdbc04d838915a1 0x17b405380be8137 0x1854309858b0b62)) (q (w 0x29e52f86ed119a 0x2fe2558a890185 0x246450982df0ae9 0x19c0bc84930e5a) (w 0x2ebc44187c3085a 0x182c268836f06da 0x17bc05340678006 0x23342288613070e))) (q (q (w 0x134452f86ed1182 0x243a053c0030c16 0x10b43e181790926 0x19c0538883175e) (w 0xd43ef40678006 0xd630584ab096e 0x19a061c3051629 0x2ac01a80c304c6)) (q (w 0x41400283390b9e 0x220a01ac0030a82 0x29a033c8850136 0x19c25580610186) (w 0x4140028541006a 0xd6001860b09a2 0xa0c0718abd0e5d 0x98c075807703aa)))) (q (q (q (w 0x173c548847b0a82 0xd400183a10c16 0x22145d7802c80c3 0xc30584d101e6) (w 0x1f7c14180f0805b 0x3bc01684ab096e 0x21c082803500c2 0x260218009004a)) (q (w 0x11dc012c2b50f5d 0x25b41f2883b1102 0x6a016c0030a96 0xec28e803590f2) (w 0x3fc001869308de 0x229428e800e8077 0xec31f8a19115e 0x25b446788808077))) (q (q (w 0x20ea01dc03b0aa2 0xec17e863f004a 0x960048003005a 0xd2016c2b51075) (w 0xa01ac51b0aaa 0x1fc0bd402d805a 0xe144858785089a 0x4fc3b1841f0866)) (q (w 0x159444e8b630176 0x58c10b40618956 0x6600c85c10bee 0x140a033c2b50005) (w 0x269a03bc019041a 0x26e25586cb01ea 0x124c3ea80770f6d 0x2ccc417848b0136))))) (q (q (q (q (w 0x7ac02488310a3a 0x20ac255863502fe 0xd4033882d1066 0xcec09940a78006) (w 0x2ae31a8b330896 0x1e8c055848b00ed 0x1243d285830a3a 0x251c3d3801b0956)) (q (w 0x2c5a055c0030ba2 0x18541c28765134a 0x107c2ce807f078a 0x62c153836b0eda) (w 0x264376870b089a 0x3f459982db0922 0x1e444d18029061e 0x1e9c3c7801b0156))) (q (q (w 0x18d42558005128e 0x2ae2e880030b36 0x15e424d837f09f1 0x147443a80190362) (w 0x9c2818877041a 0x255c37340bb8c42 0x9dc12180e10126 0xe141c884ff0226)) (q (w 0x1d9c4d289c50476 0x1ec0c886cd0eca 0x1df4337893f0c2a 0x62c212859d0b46) (w 0x124404c870b054e 0xb6c16c80fd1666 0x1f740148171061e 0x1e7c3df801b0176)))) (q (q (q (w 0x182c01a80ab10f2 0x18d425580a7000a 0x24da03dc0030b36 0x24ac49c409391b6) (w 0x24c03d87971056 0xc0048035014e 0x7344524025804a 0x22040f581210a3a)) (q (w 0x25b41478339115e 0x73203dc003006a 0x3014384409992da 0x277c4f482830ba2) (w 0x2ae28187e0814f 0x2ac28e80610019 0x25e40d680a70136 0x18d414782ff13fe))) (q (q (w 0x1f0a030c00302fe 0x1f428e8b330926 0x13e203ec6350956 0x9140da85ff0776) (w 0x124c3e3409b92f2 0x26c03e800d1666 0xa3c541893700c2 0xc0bf86350956)) (q (w 0x11ec49b400d8132 0x220c28e81c880c3 0x221c49b81eb0136 0x1ec030800d05fa) (w 0xd44b6828f01fe 0x9fc3d7400d8006 0x7343d2407b9102 0x7ac04d87a30a3a)))))) (q (q (q (q (q (w 0xa3c3d38a83126e 0x43203ec27f12da 0x1ec03e879f175e 0xd44b6800d0126) (w 0x3600480250006 0x32a012c51d1105 0x1ee00d855f0ac6 0x6a03ecb770035)) (q (w 0x26e45780998a66 0x26c4b6851b00f9 0xdbc52f86f10e3e 0x9c45240a78006) (w 0x2ae457801b0a4e 0x199c28d88930035 0x2ac2e6863f12da 0x240068003014e))) (q (q (w 0x146c2a8807a814f 0x3cc013889080f7 0x182c44184ab0c6a 0xa9c03b87e28187) (w 0xc485870d0197 0x230438580ca81d7 0x3ac22683a5162e 0x166c13387c50916)) (q (w 0x9c001807b085a 0x20c444285270c16 0x30c2688527004e 0x32e001860b0a66) (w 0x6c44380270089 0x29c30580030196 0xa022c009001a 0x44423d409b8136)))) (q (q (q (w 0x11a415083d30bce 0x226a053c245036a 0x14cc03e409b8136 0xdbc52f86f10e3e) (w 0x29c04d80c30006 0xc03d896d0742 0x26004800d008a 0x25c43dd8255022d)) (q (w 0x11625b8072801b 0x116c40a82b31059 0x234c4a040738012 0x2422d845900e6) (w 0x118422d87a080e7 0x15203ec00900f7 0x1565d787c10506 0x1ccc273827b0b59))) (q (q (w 0x2b3c39287230e3a 0x14403682af038a 0xa7c0d180e30e5e 0xa0c02a89ff148e) (w 0x134444785830ba2 0x1aa444284d9067a 0x1aa4442852908b2 0x116c22e887304c6)) (q (w 0x154467888280ab 0x15622d845d10e6 0x153c2f282f31601 0x15446b88d31086) (w 0x117422c881510e6 0x1cc03e805588b6 0x1554049406d8012 0x1b4230887300e7))))) (q (q (q (q (w 0x26004845b08ba 0x22141228025009d 0xa3c2aa8081110e 0x1eac2308066804b) (w 0x2282027c009106e 0x171c0e9816300b6 0x22d42518909120e 0x222c0a887cb0b36)) (q (w 0xc205851b106e 0x13c0108009114e 0x19e0e688a080b7 0x102c299851d10fa) (w 0x8400488a70006 0x19e28e806680db 0xb6c245864b046d 0x1cb459982d705b2))) (q (q (w 0x222c0b886350052 0xc3c25b8339114e 0x1fa445a806d112e 0x2441b800300b6) (w 0xe040c889848053 0x1bec0e980810f96 0x18f4450887d10ae 0x20dc19c851d0a66)) (q (w 0x84205851b009e 0x12b401488a70006 0x2402d87e91116 0x204046406d89c2) (w 0x18f4453840b0a36 0x1644025407d8006 0x21f429388a11672 0x2ccc3e5848b00fa)))) (q (q (q (w 0x1b444b863d10ae 0x13c44584ad02e2 0x146c02d87e9106e 0x229c00180210816) (w 0x1eaa014c0290012 0xc004804b857e 0x2ebc04b87ca809f 0xc00488b50052)) (q (w 0xbfc05689ea80b7 0x6d41ad8979026a 0x12ac43e82dd112e 0x1eac0bf88b50c6a) (w 0xa4001800900b6 0xe84033801c80db 0x13c40f840b00da 0xc453888b00b6))) (q (q (w 0x2282027c0090052 0x84a02dc51d10de 0x6d42ae824513a2 0x247c595406789ba) (w 0x74c1558331014a 0x175400e851d1142 0x12b4599401d8506 0x1f2c3f481790926)) (q (w 0x1eac5d78b0d0c7a 0x2440f82bf1116 0x1b602780290006 0x102c027801d0051) (w 0x24453800300da 0x225c03388a0803b 0xe8428d85330a4e 0x1b4205801d009f))))))) (q (q (q (q (q (q (w 0x2445380030052 0xa602d8896803b 0x7402dc45b1115 0x31c09740098012) (w 0x1ec0018339003b 0x19e004807b0086 0x24063897f0085 0x19c23b85d117de)) (q (w 0x34466804480db 0x36c04287c10e36 0x220c44288d3105a 0x110c02a8815111e) (w 0x1aa44a0806d08b6 0x19c23b8009119e 0x10c19c897e801b 0x174400480c70006))) (q (q (w 0x116c22e88728087 0x360068043008b 0x116c001804b103d 0x12e22d80208087) (w 0xc3c18882590681 0x2334023808f0cb6 0x1c2c4f5898d0d86 0x5e424982d70e2e)) (q (w 0xa7c06c80cd1586 0x31c5d782830f96 0x12ac43388a70012 0x3fc22d80030c6a) (w 0x222c45a80430096 0x85a006c00d103e 0x175426e806b1536 0x31c5514043814a)))) (q (q (q (w 0x116c010c0210012 0x840064047801a 0x20b415988428043 0x116403d805517de) (w 0x222c40a85cd0042 0x20aa006c00d008e 0x1f12010c7bf01b6 0x1eba023c83101b6)) (q (w 0xc01a896d005a 0xd4541402d801a 0x15600680030097 0x20cc0f5851d1061) (w 0x1e92033c0d50092 0x1e9c01e80490a3a 0x154004800d00ce 0xb60048639005a))) (q (q (w 0xb43cf80d51055 0x14cc0f5402d8012 0x26201ec00d1066 0xb401e80d50f4e) (w 0xc00680090c72 0xf6263800c805b 0x140c32a82190d3d 0x17bc49780f7061a)) (q (w 0x122c07d8831131a 0x40403b87690092 0x18a431f883b0956 0x3244138833007a) (w 0x143c06980d502fe 0x342a880030012 0x11541c7808e807b 0x46202ac4ab138a))))) (q (q (q (q (w 0x19e15582030512 0x2e4245842b0995 0x7140e5850b0032 0x16c4182807f00ce) (w 0x183c4978a5d0eda 0x1ca438587690316 0x15437e88c10dfe 0x174402487a50082)) (q (w 0x3743d784ab0c6a 0x1e9c3cb80b3019e 0xc004850f007a 0x18400685510292) (w 0x2c7c006802d0aa2 0x146c4b640198012 0x354419800d03d6 0xedc3d7402d8012))) (q (q (w 0x1e5c00d851b12da 0x1404001800d0f4e 0xf60048b1f0032 0xc3c02487690ad1) (w 0xb441d86350202 0x6428084ad0006 0x354419800d163e 0x146c0308009007a)) (q (w 0xf406a883303d6 0x6603d800d0012 0xfa016c00d04fe 0x2a0c01d851b0152) (w 0xee00180ff003e 0xec31f80ab1101 0xb400680190006 0x30c058889c8077)))) (q (q (q (w 0x2a0c28d85510036 0x140ef80090096 0x3400f800301fe 0x1f72002c03b0032) (w 0xd400d80bb076e 0x34439802110f2 0x2401680030032 0x32010c03b0c16)) (q (w 0xf601d860b004e 0x140c310809102c5 0xf402387e301a2 0x3400c8009018e) (w 0xf41db81c8807b 0xc00685330186 0x8401d860b0012 0x2d8a01ec0210a4e))) (q (q (w 0x221c255842d077e 0xfe00d855f0ac2 0x8401f851b0079 0x18a401d8003001a) (w 0x9c4184005800a 0x146c4b6882b0a4e 0xb4002883303d6 0x1cc0224005801a)) (q (w 0x3fc002845b08ba 0x22002c00d0032 0x25b40018339003a 0xc01a8019800a) (w 0x1bc1b1401d801a 0x266c3de824506f6 0xe241b783428043 0x221c44e8893085a)))))) (q (q (q (q (q (w 0x154400d855f0ac6 0x7400c851b0a96 0x11200cc003001a 0x116c1f287a1004a) (w 0x1400c845908c2 0xfcc3d54005801a 0x228200cc88b01aa 0x2dac28e8191130e)) (q (w 0xce4063807d112e 0x229c00a851b0006 0x20406d87cb1116 0x3400480d50f56) (w 0x640028837000a 0x340018009106e 0xa200ec00510fa 0x31c43e801d0042))) (q (q (w 0x3400a851b0012 0x10a00ec005114e 0x17cc00b82ed0512 0x20dc06d87cb0032) (w 0x13740b180030012 0x14cc44b85271142 0x3400a851b003a 0x740278005114e)) (q (w 0x14453800d002a 0xab2002c00500b6 0xa004c5bb0b8e 0x36002845f0582) (w 0x216200ac5310071 0x422f8003056e 0x54006886f000a 0x5a00ac0050002)))) (q (q (q (w 0x2943ab85c70512 0x50c001401783a6 0x7ba00cc00508be 0x14f400b882b08e6) (w 0x1494418401d856e 0x58c20b801c8043 0x13744fe8b3903a6 0x428d845f0006)) (q (w 0x760068015000a 0x6400e82b70041 0x1422f80030002 0x428d80068033) (w 0x5400c81b5000a 0x2043d24007801a 0x914161852510ee 0x3428d845f0006))) (q (q (w 0x429e8019002a 0x134a001c007000a 0x104c0574005833e 0x452003c09f02c2) (w 0x85a006c1d30bb6 0xd943ae4015848e 0x34541401986d2 0x1074029400d8a96)) (q (w 0x58200ec3970a32 0x274003815b090a 0x860ed8756800f 0x960e985d71551) (w 0x13d2013c52710c5 0x94c00940298a86 0x4e10681d909b6 0x26e2016c4630065))))) (q (q (q (q (w 0x1d400c40338062 0x123c0e9820112aa 0xd628d80008033 0x145c289824f0b31) (w 0xee05e89788073 0x9a01ec0030e05 0x9e22e8447138e 0x28da01fc26d0e29)) (q (w 0xa2020c4a90842 0xc41c402989ba 0x11652d861e8087 0x13cc27a83f70065) (w 0xfc4384033836e 0x5f4494403f8fa6 0xb441118014808f 0x13cc118829c802b))) (q (q (w 0x151414184dd0372 0x12626e81b90626 0x30455382d114b1 0x172c1698aa68097) (w 0xa0c26e85d70096 0x76402482168097 0x175c507804b0022 0x13cc11882a28097)) (q (w 0xdc560404f8372 0xf62029c1bb016a 0x15b428b803903b6 0xa0c26e85d700a6) (w 0x129401040398096 0x14c02580490e06 0x85a010c4dd0506 0x13c151857f05d6)))) (q (q (q (w 0x13d4279803706fa 0x76c1b281bb016a 0x175c28a85130016 0x2e025828309ba) (w 0x29402b891f07e1 0xe442d85f30b26 0x2c14184dd08d6 0x76c028875a8017)) (q (w 0x1c0c14184dd0bae 0x1374029800b0096 0xd601a800b8506 0xa0c50f87f712fd) (w 0x394076803c806f 0x150c01a88b28073 0x2ca2005c0030016 0xe1c02040358ba2))) (q (q (w 0x228c28f88988083 0x1294334852c8093 0x960e98025062e 0x228a025c53f1041) (w 0xd6c4ca404f8a4a 0x6d41844051818e 0x2262029c4dd0aba 0xd43f540558332)) (q (w 0x12202dc0f500af 0x1faa012c51b004a 0xb415388b70cc6 0x186446842d08c6) (w 0x18c45ce8361116d 0x9d41814067911a 0x24bc38a878b060a 0x1c2c3b487cd008e)))))))) (q (q (q (q (w 0x298446086ff0926 0x17440b4805b08aa 0x1ae44684ab08b6 0x1c0c0e8806f03c5) (w 0x171c14582890066 0xec3d6899500d6 0x147443f8899119e 0x22dc03385d10a4e)) (q (w 0x132033c51b06c2 0x19a40f184170146 0xa2446389370eba 0x228c4f381d30b8e) (w 0x1faa026c51b00ce 0x14401240679212 0xb141618087109e 0x22cc07f8001132a))) (q (q (w 0xbc44bc802480a3 0xaf404387cd1072 0x2ccc4278493058a 0x12ac31680510586) (w 0x22cc000888d08b6 0x175401d802480a3 0xaf4043884f1072 0x22dc012c2c50586)) (q (w 0xee459800100a2 0x9645980250001 0x9432380230095 0x5fc0b9884f0f9a) (w 0x4446803b02ca 0x155c02540239166 0x22cc0008865009e 0x2d1c110877a804b)))) (q (q (q (w 0x13a01dc70312aa 0x12200cc51b0032 0x6bc0d8803b091e 0x13a00cc51b0032) (w 0x428d8019002e 0x9401187ad1166 0x645980010096 0x20e200bc5291041)) (q (w 0x228c44c800b01ae 0x10043d64019802e 0x6429d887f057e 0x42e8851b1042) (w 0x8e29a88988033 0x840114025919e 0xae441c40218a36 0x21fc01287ad0042))) (q (q (w 0x228c00c884f0a82 0x5e4108001002e 0x28c200cc42d040d 0x1222010c0c701d2) (w 0x1fac3c5849301be 0x64c0c681970f9a 0x8e446845b02ca 0x88c0228a9304f1)) (w 0x96190835706aa 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2064632),(1,253),(2,2596420807511706999643133020864544),(3,628930970427447006386707374216),(4,1859774),(5,15504023733),(6,16711999657),(7,1157518020081156184),(9,15571148975),(10,12819341489),(11,16912810089),(12,38689352906871869996204105),(13,761166618121928769),(14,74357461319989074437668999),(15,140754200354985),(16,102767992641492284657639512),(17,1135013219775225909),(18,77380661402805481533341840),(19,463921344523345988),(20,1121523316177797284),(22,69825901371465),(25,9298203974172413337733),(26,136902151127199),(27,135252816601236),(28,99516339626118),(30,9798992004),(31,1153027618217631889),(32,38689205292378636060721174),(33,1474612),(35,106390158035982936407482385),(38,1135044008248418409),(41,70126220964844823924514948),(42,9298280539214705098852),(43,1135044008248492062),(45,9298280515571646930967),(48,871585959170823694983675584577),(49,136900876009631),(51,140204645433374),(69,1585336894333091913),(74,17114341554),(80,15503728812),(91,86441664369572614550757395),(95,5050891988823104895609803903582256),(98,720662262310903941),(131,9187550532977523703905),(132,636364051456608909967416762504),(234,139654486990996),(245,92915846938676),(269,547208186717044953375140610121),(339,106390194929467784755159071),(340,1556646),(344,16510337205),(382,140754199847064),(394,1144052860529213632),(402,9445881489758484668569),(522,138548934877277),(567,1153058407294771353),(580,1531277205525930013),(619,7121298999747663880337),(711,13503584176538181550126),(716,139654017433774),(735,4722803376017522270225),(786,138553767559237),(801,138551350435865),(815,1842008532686258180),(816,76171514145718916993065096),(819,1153058410315161769),(837,3547423),(846,14942340130748496445506),(852,136904701452441),(853,135252883685548),(897,138548264091780),(906,106115557081245),(989,972888031169290375),(1011,17114243244),(1016,15053020599040051101762),(1067,38689205319405180285083677),(1116,1540287703919870025),(1119,869294245831483545),(1120,3383639),(1139,141304358969408),(1157,3416405),(1184,17181909208),(1185,138546921242654),(1187,1121531560635736217),(1222,38689205319407381657157654),(1245,106115355779217),(1313,140754200355045),(1324,12617949332),(1327,1531279404549349396),(1336,17114341557),(1351,118757994471557),(1369,124807187701924),(1400,138548129177641),(1401,6494006103054195196039),(1418,16711663797),(1433,38689205319407381657157652),(1453,106115557138460),(1471,21269757543346214365297005674463756296),(1486,138551351058529),(1499,972883632921452692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1652298 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x944dd82890129 0x29c441c802306ae 0x9619080010ba2 0x42e882b10085) (w 0xc8401287ad0572 0x4427882111ce 0x654023878a804b 0x124c46087cd0e16)) (q (w 0xa0c02d898d08aa 0x116c0b282b90086 0x12ac42788210002 0x223401288b70c62) (w 0x2c5403481088077 0x21fc01f8a590072 0x107c21687cd16b6 0x44c684d30926))) (q (q (w 0x116c22a88c10e16 0x5b402b4039911a 0x1c2c023878b0072 0xa0c02d84551182) (w 0x12ac000845b0086 0xec15c888d0c62 0x9445b884f1042 0x1c03887028073)) (q (w 0x22c43f400783ae 0x77448586a90e1a 0x1f3457984930912 0x1c0318715045e) (w 0x116c18f82a909ae 0xa2c45b8001111a 0x41a003c2891376 0x4c0ed801d0b32)))) (q (q (q (w 0x177c43f802d1146 0x1c0c032811b08ee 0x215c3e6803f018a 0x171c14580070fd6) (w 0x12ac00085d108b6 0x1e44688b70c62 0x21fc00c83f500a9 0x4ac245849d07f6)) (q (w 0x2edc0a0814708ee 0x2bcc38181dd01c2 0x1f34062808905ea 0x1fac18e827310ae) (w 0xd415686ab055e 0x42e8845b000e 0x223445b86310956 0x44c23b8082800f))) (q (q (w 0x4600880e1176e 0xbd444c821b028d 0xb445180a10052 0xc4017802b10fe) (w 0x39c547811308ee 0x18c4255800108b6 0x443814013911a 0x18940b78b7e8023)) (q (w 0xc1418f80bf0fd6 0x17c45181db0552 0x208422d887f005a 0x18c42558001002e) (w 0x1eea00ec88d0866 0x76000801d08ee 0x10cc00080130021 0x1f32008c88d0f16))))) (q (q (q (q (w 0x10cc00e80110b7e 0x2084003878b15e2 0x1e44688b70c62 0x1c340ea890b0041) (w 0xd43f5816b099e 0xa0c45f87cd0926 0x42e8845b0086 0x4644688b70956)) (q (w 0x1eb40088023000d 0x9445b86310072 0xda003c84f111a 0x223424987cd01d2) (w 0x400383390ba2 0x4e15f87ac8023 0xacc003401d88ee 0x1c2c03040219042))) (q (q (w 0xce45ce80011182 0x19a011c88d000e 0x223401188b9095a 0x3a420a8b328047) (w 0x3d401b87ad018e 0xce45ce85d108b6 0x5c425680010086 0x4a012c88d000e)) (q (w 0xce42e8803701d2 0x263424987cd0086 0x250c2568171004a 0x223419c8b9d08b6) (w 0x401080071042 0x2dc185858e8027 0x1a7432f8a5f0e62 0x16402e868b1216)))) (q (q (q (w 0x1c3424684910fe2 0x2dfc00280410e2e 0x5c401282a70032 0x116c43588ab095a) (w 0x98c19c8b9d002e 0x2c44c80071042 0x223421680431146 0x11ec0088018800b)) (q (w 0x2c2a4889910fe 0x22342558b9d08b6 0x182c32480431282 0x400383390026) (w 0xb400e887e8023 0x44a080111146 0x182c324888d1042 0x8400383390026))) (q (q (w 0x4e15988388023 0xce4000860b0629 0x4a00bc011000e 0x1c41080230506) (w 0x12009c017116e 0x10c4a1800b0c4a 0xe8400988a30042 0xafc4104005802e)) (q (w 0x17442f384770f5a 0x1443f80010022 0x3c00f4005800e 0x1400088ab08b6) (w 0x124c0134007911a 0xc9433387cd0c4a 0x213c01688b70b9a 0x11bc43f842d0036)))))) (q (q (q (w 0x1eb4455845b001e 0x2e44680050002 0x1e00580071145 0x14cc4518a431131) (w 0x1eb4237887f0a4e 0x1402680008017 0x1400680008023 0x21fc29388a3001b)) (q (w 0x19242e68947000e 0x1c00587ad0022 0x3a003c001000a 0xbf4000400b809a) (w 0x3e00380ff000a 0x223422d88ab0016 0x190c005c001000a 0xcc0294007800e))) (q (q (w 0x14cc451889909ba 0x4628d887f0a4e 0x198455980150011 0x147444c81b5040a) (w 0x4021800d1146 0x1400381eb0a36 0x8c43f340099156 0xeec14384f9053a)) (q (w 0x1e403785e7007a 0x3c32480090b9a 0x228c28e8899036a 0x7ac28d8011001a) (w 0x1c021800b1156 0x18001000a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h42 h43 h56 h58 h59 h62 h75 h81 h91 h112 h120 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4005,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1039 u92 92),Z1958,(R Z3205 u122 122)⟩,⟨⟨Z187,Z4113,Z187,Z187⟩,(R Z1256 u27 27),(R u101 Z2304 101),Z3447⟩,⟨Z566,Z1546,Z2613,Z3724⟩,⟨Z797,(R Z1762 u106 106),Z2806,Z3910⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4032 u62 62),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1103 85),Z2016,Z3260⟩,⟨⟨(R Z349 u69 69),Z4151,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1338 u92 92) u122 122),Z2382,Z3524⟩,⟨(R Z643 u5 5),(R u91 Z1586 91),Z2650,Z3782⟩,⟨(R u21 (R u1 Z849 1) 21),Z1818,(R u56 Z2875 56),(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4067,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1145 21),(R u42 Z2128 42),Z3294⟩,⟨(R u65 Z441 65),(R u28 Z1412 28),(R (R Z2433 u107 107) u112 112),Z3618⟩,⟨Z718,Z1630,(R u56 Z2666 56),Z3835⟩,⟨(R Z933 u81 81),Z1865,(R u121 Z2939 121),(R Z3952 u112 112)⟩⟩,⟨⟨⟨Z161,Z4090,Z161,Z161⟩,(R u56 Z1197 56),(R u43 (R u42 Z2227 42) 43),Z3328⟩,⟨Z486,(R Z1524 u62 62),Z2541,Z3665⟩,⟨(R Z775 u75 75),(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2716 21) 37),Z3881⟩,⟨Z992,(R u101 Z1901 101),(R Z3099 u122 122),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4015,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1053 21),(R u37 Z1969 37),(R Z3210 u122 122)⟩,⟨⟨Z287,(R Z4136 u112 112),Z287,Z287⟩,(R u121 (R u91 Z1274 91) 121),Z2325,Z3462⟩,⟨(R u28 Z579 28),Z1557,(R Z2619 u59 59),Z3756⟩,⟨Z806,(R u43 Z1773 43),(R u56 Z2814 56),Z3915⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4037,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1107 85),(R u56 Z2023 56),Z3264⟩,⟨⟨Z401,Z4157,Z401,Z401⟩,(R (R u91 (R Z1388 u75 75) 91) u92 92),(R u43 Z2387 43),Z3563⟩,⟨Z650,(R u91 Z1591 91),(R u56 Z2654 56),Z3789⟩,⟨Z899,Z1839,(R u56 Z2882 56),Z3935⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4073,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1159 85),(R u42 (R Z2139 u41 41) 42),(R (R Z3314 u112 112) u120 120)⟩,⟨(R u42 Z463 42),(R u28 (R Z1419 u27 27) 28),Z2450,Z3635⟩,⟨Z724,Z1641,Z2681,Z3858⟩,⟨(R Z957 u27 27),Z1869,(R u121 Z2944 121),Z3956⟩⟩,⟨⟨⟨Z174,Z4098,Z174,Z174⟩,Z1213,(R u43 Z2231 43),Z3357⟩,⟨Z497,Z1532,(R Z2567 u58 58),Z3683⟩,⟨Z780,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2742 85) 101),Z3885⟩,⟨Z1012,(R u37 Z1908 37),(R (R Z3104 u92 92) u122 122),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4021,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1064 85),Z1983,(R Z3233 u59 59)⟩,⟨⟨(R Z298 u69 69),Z4141,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u28 Z1291 28),(R u42 Z2340 42),Z3500⟩,⟨Z606,Z1569,Z2636,Z3761⟩,⟨Z814,Z1788,Z2849,Z3919⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4043,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1111 85),(R u56 Z2030 56),(R u56 Z3272 56)⟩,⟨⟨Z405,Z4161,Z405,Z405⟩,(R (R u91 (R Z1392 u75 75) 91) u92 92),(R u43 Z2394 43),Z3582⟩,⟨(R Z670 u69 69),(R u91 Z1597 91),(R u56 Z2658 56),Z3824⟩,⟨Z922,Z1844,(R u57 Z2923 57),Z3940⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4078,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1169 85),(R (R u43 (R Z2191 u41 41) 43) u59 59),Z3318⟩,⟨(R u42 Z472 42),(R u85 Z1475 85),Z2459,Z3651⟩,⟨Z741,(R Z1653 u92 92),Z2688,Z3862⟩,⟨(R u91 Z970 91),(R u101 Z1889 101),(R u121 (R u91 Z3029 91) 121),Z3961⟩⟩,⟨⟨⟨Z178,Z4102,Z178,Z178⟩,Z1220,(R u42 Z2236 42),Z3412⟩,⟨(R Z510 u106 106),Z1538,(R Z2588 u122 122),Z3712⟩,⟨Z787,(R u42 Z1727 42),(R u56 Z2765 56),Z3897⟩,⟨Z1021,(R u101 Z1932 101),(R Z3129 u62 62),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4027,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1076,(R u101 Z1997 101),Z3241⟩,⟨⟨Z332,(R Z4146 u62 62),Z332,Z332⟩,(R Z1313 u58 58),Z2365,Z3508⟩,⟨(R (R Z615 u75 75) u92 92),Z1582,Z2646,Z3774⟩,⟨(R Z827 u112 112),(R Z1812 u107 107),(R Z2856 u120 120),Z3925⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4048 u62 62),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1131 21),Z2050,(R u56 Z3282 56)⟩,⟨(R u1 Z420 1),(R u28 Z1408 28),Z2424,Z3613⟩,⟨Z694,Z1606,Z2662,Z3829⟩,⟨Z927,Z1858,(R u121 Z2935 121),Z3946⟩⟩,⟨⟨⟨Z151,(R Z4086 u112 112),Z151,Z151⟩,Z1187,Z2223,Z3323⟩,⟨(R u42 Z477 42),Z1501,(R u57 Z2490 57),Z3656⟩,⟨Z770,(R Z1658 u92 92),(R Z2695 u120 120),Z3868⟩,⟨(R u91 Z980 91),(R u101 Z1894 101),Z3052,Z3967⟩⟩,⟨⟨⟨Z183,Z4108,Z183,Z183⟩,(R Z1231 u120 120),(R (R (R Z2270 u106 106) u107 107) u112 112),Z3428⟩,⟨(R u43 Z525 43),Z1542,(R Z2593 u122 122),Z3718⟩,⟨Z793,Z1750,Z2797,Z3903⟩,⟨Z1031,(R u101 Z1938 101),(R u121 Z3144 121),Z3993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4006,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1040 u92 92),(R u37 Z1959 37),(R Z3206 u122 122)⟩,⟨⟨Z190,(R Z4133 u112 112),Z190,Z190⟩,(R u121 (R u91 Z1265 91) 121),(R u101 Z2313 101),Z3449⟩,⟨(R u28 Z571 28),Z1550,(R Z2615 u59 59),Z3733⟩,⟨Z798,(R Z1763 u106 106),(R u56 Z2811 56),Z3911⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4033,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1104 85),(R u56 Z2017 56),Z3261⟩,⟨⟨Z374,(R Z4152 u62 62),Z374,Z374⟩,(R Z1339 u122 122),(R u43 Z2383 43),Z3525⟩,⟨Z645,Z1587,Z2651,Z3784⟩,⟨Z883,Z1819,(R u56 Z2878 56),Z3932⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4070 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1154,(R u42 Z2132 42),Z3297⟩,⟨(R u65 Z450 65),(R u28 Z1413 28),Z2437,Z3619⟩,⟨Z720,Z1634,Z2675,Z3837⟩,⟨(R Z934 u81 81),Z1866,(R u121 Z2941 121),Z3953⟩⟩,⟨⟨⟨Z162,Z4092,Z162,Z162⟩,(R u56 Z1200 56),(R u43 Z2228 43),Z3331⟩,⟨Z488,Z1527,(R Z2562 u58 58),Z3668⟩,⟨(R Z776 u75 75),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2719 21) 37),Z3882⟩,⟨(R u28 Z994 28),(R u101 (R Z1904 u69 69) 101),(R (R Z3100 u92 92) u122 122),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4017,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1970 37),Z3211⟩,⟨⟨Z288,(R Z4138 u112 112),Z288,Z288⟩,(R u121 (R u91 Z1277 91) 121),Z2329,Z3467⟩,⟨Z587,Z1561,(R Z2620 u59 59),Z3758⟩,⟨Z808,(R u43 Z1774 43),(R u56 Z2815 56),(R Z3916 u62 62)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4038,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1108 85),(R u56 Z2025 56),(R u56 Z3269 56)⟩,⟨⟨Z402,(R Z4158 u62 62),Z402,Z402⟩,(R (R u91 Z1389 91) u92 92),(R u43 Z2388 43),Z3564⟩,⟨Z651,(R u91 Z1592 91),Z2655,Z3791⟩,⟨Z901,Z1840,(R u56 Z2883 56),Z3937⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4074,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1166 85),(R (R u42 (R Z2140 u41 41) 42) u58 58),(R (R Z3315 u112 112) u120 120)⟩,⟨Z465,Z1447,Z2456,Z3637⟩,⟨Z725,Z1642,Z2682,Z3859⟩,⟨(R u91 Z967 91),(R u37 Z1873 37),(R (R u121 Z2945 121) u122 122),Z3958⟩⟩,⟨⟨⟨Z175,(R Z4099 u62 62),Z175,Z175⟩,Z1214,(R u43 Z2233 43),Z3390⟩,⟨Z499,Z1533,Z2574,Z3689⟩,⟨Z781,Z1712,(R u101 (R u85 Z2745 85) 101),Z3886⟩,⟨Z1016,(R u37 Z1910 37),Z3105,(R Z3979 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4022,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1068 85),(R u101 Z1986 101),(R Z3234 u59 59)⟩,⟨⟨Z300,Z4142,Z300,Z300⟩,Z1296,(R u42 Z2342 42),Z3501⟩,⟨(R (R Z612 u75 75) u92 92),Z1573,Z2641,Z3762⟩,⟨Z815,Z1797,Z2850,Z3920⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4044,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1112 85),(R u56 Z2031 56),(R u56 Z3273 56)⟩,⟨⟨Z406,(R Z4165 u62 62),Z406,Z406⟩,(R u28 Z1405 28),(R u43 Z2399 43),Z3602⟩,⟨Z671,(R u91 Z1598 91),(R u56 Z2659 56),Z3826⟩,⟨Z923,Z1852,(R u57 Z2925 57),Z3941⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4079,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1170 85),(R u43 (R Z2192 u41 41) 43),Z3319⟩,⟨(R u42 Z474 42),(R u85 Z1488 85),Z2460,Z3652⟩,⟨Z747,(R Z1654 u92 92),Z2689,Z3863⟩,⟨(R u91 Z971 91),(R u101 Z1890 101),(R u121 Z3036 121),Z3963⟩⟩,⟨⟨⟨Z180,(R Z4105 u112 112),Z180,Z180⟩,Z1222,(R u42 Z2237 42),Z3424⟩,⟨(R u43 Z516 43),Z1539,(R Z2589 u122 122),Z3713⟩,⟨Z790,(R u42 Z1729 42),(R u56 Z2766 56),Z3898⟩,⟨Z1022,(R u101 Z1934 101),(R u121 Z3132 121),Z3987⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4028,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1077 21),(R u101 Z1998 101),Z3246⟩,⟨⟨Z333,Z4147,Z333,Z333⟩,Z1331,Z2375,Z3515⟩,⟨(R (R Z616 u75 75) u92 92),Z1583,Z2647,Z3775⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1813 u107 107),(R u56 Z2862 56),Z3926⟩⟩,⟨⟨⟨Z87,Z4049,Z87,Z87⟩,(R u21 Z1133 21),(R (R Z2058 u112 112) u120 120),Z3283⟩,⟨(R Z429 u41 41),(R u28 Z1409 28),Z2428,Z3614⟩,⟨Z708,(R u28 Z1612 28),Z2663,Z3830⟩,⟨Z929,Z1859,(R u121 Z2936 121),Z3947⟩⟩,⟨⟨⟨Z155,Z4087,Z155,Z155⟩,(R u56 Z1191 56),(R u43 (R u42 Z2224 42) 43),Z3325⟩,⟨(R u42 Z478 42),Z1511,Z2511,Z3658⟩,⟨(R Z771 u75 75),Z1659,(R Z2696 u120 120),Z3871⟩,⟨(R u91 Z982 91),(R u101 Z1895 101),(R (R Z3073 u58 58) u59 59),Z3968⟩⟩,⟨⟨⟨Z184,Z4109,Z184,Z184⟩,(R Z1232 u120 120),(R (R (R Z2271 u106 106) u107 107) u112 112),Z3430⟩,⟨(R u43 Z530 43),Z1543,Z2594,Z3719⟩,⟨Z794,Z1754,Z2799,Z3905⟩,⟨Z1034,(R u101 Z1939 101),Z3186,(R Z3999 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4011,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1041 u92 92),(R u37 Z1961 37),(R Z3207 u122 122)⟩,⟨⟨Z284,(R Z4134 u112 112),Z284,Z284⟩,(R u121 Z1268 121),(R u101 Z2317 101),Z3458⟩,⟨(R u28 Z573 28),Z1553,(R Z2616 u59 59),Z3735⟩,⟨Z804,Z1765,(R u56 Z2812 56),Z3912⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4035,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1105 85),(R u56 Z2019 56),Z3262⟩,⟨⟨Z376,Z4153,Z376,Z376⟩,(R (R Z1340 u92 92) u122 122),Z2385,Z3540⟩,⟨Z647,Z1588,(R u56 Z2652 56),Z3786⟩,⟨Z897,Z1821,(R u56 Z2880 56),Z3933⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4071,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1156 85),(R u42 Z2135 42),Z3303⟩,⟨(R Z455 u75 75),(R u28 Z1414 28),Z2438,Z3620⟩,⟨Z721,Z1636,Z2676,Z3840⟩,⟨Z936,Z1867,(R u121 Z2942 121),Z3954⟩⟩,⟨⟨⟨Z172,Z4094,Z172,Z172⟩,(R u56 Z1201 56),(R u43 Z2229 43),Z3339⟩,⟨Z491,Z1529,(R Z2563 u58 58),Z3670⟩,⟨Z777,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2720 21) 37),Z3883⟩,⟨Z995,(R u37 Z1906 37),(R (R Z3101 u92 92) u122 122),Z3975⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4019,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1060 85),(R u37 Z1971 37),Z3226⟩,⟨⟨Z290,(R (R Z4139 u62 62) u112 112),Z290,Z290⟩,(R u121 Z1280 121),(R u42 Z2330 42),Z3471⟩,⟨Z602,Z1562,Z2627,Z3759⟩,⟨Z809,(R u43 Z1782 43),Z2823,Z3917⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4041 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1109 85),(R u56 Z2028 56),Z3270⟩,⟨⟨Z403,(R Z4159 u62 62),Z403,Z403⟩,(R (R u91 (R Z1390 u75 75) 91) u92 92),(R u43 Z2389 43),Z3569⟩,⟨Z654,Z1595,Z2656,Z3816⟩,⟨Z920,Z1842,(R u56 Z2884 56),(R Z3938 u62 62)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4076,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1167 85),(R (R u42 (R Z2141 u41 41) 42) u58 58),(R (R Z3316 u112 112) u120 120)⟩,⟨(R u42 Z466 42),(R u21 Z1449 21),Z2457,Z3644⟩,⟨Z730,Z1647,Z2683,Z3860⟩,⟨Z968,(R u37 Z1879 37),(R u121 Z3026 121),(R Z3959 u62 62)⟩⟩,⟨⟨⟨Z176,(R Z4100 u62 62),Z176,Z176⟩,Z1216,(R u42 Z2234 42),Z3399⟩,⟨Z502,Z1536,Z2580,Z3707⟩,⟨Z784,(R u42 Z1723 42),(R u101 (R u85 Z2746 85) 101),Z3895⟩,⟨Z1018,(R u37 Z1911 37),(R u57 Z3117 57),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4025 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1073 85),(R u101 Z1995 101),(R Z3236 u59 59)⟩,⟨⟨(R Z323 u5 5),Z4143,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u28 Z1300 28),(R u42 Z2347 42),Z3505⟩,⟨(R Z613 u75 75),(R Z1574 u27 27),Z2642,Z3763⟩,⟨Z817,Z1801,Z2851,Z3922⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4045,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1128,Z2033,Z3274⟩,⟨⟨(R u1 Z408 1),Z4166,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u28 Z1406 28),(R u43 Z2400 43),Z3604⟩,⟨Z678,Z1599,(R u56 Z2660 56),Z3827⟩,⟨Z924,Z1853,(R u57 Z2927 57),Z3943⟩⟩,⟨⟨⟨Z141,Z4080,Z141,Z141⟩,(R u85 Z1171 85),(R (R u43 (R Z2193 u41 41) 43) u59 59),Z3321⟩,⟨(R u42 Z475 42),Z1496,Z2461,Z3653⟩,⟨Z748,(R Z1655 u92 92),Z2693,Z3864⟩,⟨Z972,(R u101 Z1891 101),(R u121 (R u91 Z3038 91) 121),Z3964⟩⟩,⟨⟨⟨Z181,Z4106,Z181,Z181⟩,Z1225,Z2242,Z3425⟩,⟨(R u43 Z519 43),Z1540,(R Z2591 u122 122),Z3715⟩,⟨Z791,(R u42 Z1732 42),(R Z2778 u62 62),Z3900⟩,⟨Z1027,(R u101 Z1936 101),(R u121 Z3137 121),Z3989⟩⟩⟩,⟨⟨⟨⟨Z35,Z4029,Z35,Z35⟩,(R u21 Z1080 21),(R u101 Z2000 101),Z3258⟩,⟨⟨Z334,Z4148,Z334,Z334⟩,(R (R Z1336 u92 92) u122 122),(R (R Z2376 u106 106) u112 112),Z3519⟩,⟨(R Z617 u92 92),(R u91 Z1584 91),(R u56 Z2648 56),Z3776⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1815 u107 107),(R u56 Z2865 56),Z3927⟩⟩,⟨⟨⟨Z88,Z4065,Z88,Z88⟩,(R u21 Z1140 21),(R u121 Z2109 121),(R u56 Z3284 56)⟩,⟨(R u65 Z437 65),(R u28 Z1410 28),(R (R Z2429 u107 107) u112 112),Z3615⟩,⟨Z710,(R u28 Z1618 28),(R u56 Z2664 56),Z3831⟩,⟨(R Z930 u81 81),Z1861,(R u121 Z2937 121),Z3948⟩⟩,⟨⟨⟨Z157,Z4088,Z157,Z157⟩,Z1193,(R u43 (R u42 Z2225 42) 43),Z3326⟩,⟨(R u42 Z479 42),Z1512,(R u121 Z2516 121),Z3661⟩,⟨(R Z772 u75 75),(R u37 (R u1 Z1666 1) 37),Z2700,Z3875⟩,⟨(R Z985 u81 81),(R u101 Z1896 101),Z3084,Z3969⟩⟩,⟨⟨⟨Z185,Z4111,Z185,Z185⟩,Z1235,(R (R (R Z2272 u106 106) u107 107) u112 112),Z3432⟩,⟨(R Z533 u27 27),Z1544,Z2600,Z3721⟩,⟨Z795,Z1757,(R Z2802 u120 120),Z3906⟩,⟨(R Z1036 u92 92),(R u101 Z1941 101),Z3198,Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4013 u62 62),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1045 21),(R u37 Z1962 37),(R Z3209 u122 122)⟩,⟨⟨Z285,(R Z4135 u112 112),Z285,Z285⟩,(R u121 Z1271 121),(R u101 Z2320 101),Z3460⟩,⟨(R u28 Z577 28),Z1556,(R Z2618 u59 59),Z3742⟩,⟨Z805,(R u43 Z1770 43),(R u56 Z2813 56),Z3913⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4036,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1106 85),Z2022,Z3263⟩,⟨⟨Z400,Z4156,Z400,Z400⟩,(R u91 Z1378 91),Z2386,Z3560⟩,⟨Z648,Z1589,(R u56 Z2653 56),Z3787⟩,⟨Z898,Z1822,(R u56 Z2881 56),Z3934⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4072,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1157 85),(R (R u42 (R Z2138 u41 41) 42) u58 58),(R (R Z3311 u112 112) u120 120)⟩,⟨Z459,(R u28 (R Z1415 u27 27) 28),Z2444,Z3632⟩,⟨Z723,Z1640,Z2677,Z3854⟩,⟨Z943,Z1868,(R u121 Z2943 121),Z3955⟩⟩,⟨⟨⟨Z173,Z4097,Z173,Z173⟩,(R u56 Z1202 56),(R u43 Z2230 43),Z3341⟩,⟨Z496,Z1530,(R Z2565 u58 58),Z3680⟩,⟨Z778,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2736 85) 101),Z3884⟩,⟨(R u28 Z1003 28),(R u37 Z1907 37),(R (R Z3102 u92 92) u122 122),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4020,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1062 85),(R u37 Z1972 37),(R Z3232 u59 59)⟩,⟨⟨Z293,(R Z4140 u112 112),Z293,Z293⟩,Z1288,(R u42 Z2336 42),Z3475⟩,⟨Z604,Z1563,Z2630,Z3760⟩,⟨Z811,(R u43 Z1785 43),Z2832,Z3918⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4042,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1110 85),Z2029,Z3271⟩,⟨⟨Z404,Z4160,Z404,Z404⟩,(R (R u91 (R Z1391 u75 75) 91) u92 92),Z2392,Z3570⟩,⟨(R Z669 u69 69),(R u91 Z1596 91),Z2657,Z3823⟩,⟨Z921,Z1843,(R u56 Z2885 56),Z3939⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4077 u62 62),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1168 85),(R u43 Z2188 43),Z3317⟩,⟨(R u42 Z469 42),(R u21 Z1467 21),Z2458,Z3645⟩,⟨Z736,Z1648,Z2687,Z3861⟩,⟨Z969,(R u37 (R Z1888 u5 5) 37),(R u121 Z3027 121),Z3960⟩⟩,⟨⟨⟨Z177,Z4101,Z177,Z177⟩,Z1219,(R u42 Z2235 42),Z3403⟩,⟨(R Z507 u106 106),Z1537,Z2586,Z3708⟩,⟨Z786,(R u42 Z1726 42),Z2753,Z3896⟩,⟨Z1019,(R u37 Z1913 37),(R u57 Z3118 57),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4026,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1996 101),(R Z3237 u59 59)⟩,⟨⟨Z331,Z4145,Z331,Z331⟩,(R u28 Z1302 28),(R Z2353 u62 62),Z3506⟩,⟨(R (R Z614 u75 75) u92 92),(R u91 Z1580 91),Z2644,Z3764⟩,⟨Z820,Z1810,(R Z2855 u120 120),Z3923⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4047,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1129,Z2044,(R u56 Z3281 56)⟩,⟨⟨(R u1 Z411 1),(R Z4167 u62 62),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u28 Z1407 28),(R u43 Z2401 43),Z3611⟩,⟨Z684,Z1603,Z2661,Z3828⟩,⟨Z925,Z1855,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3944⟩⟩,⟨⟨⟨Z149,(R Z4085 u112 112),Z149,Z149⟩,Z1182,(R (R u43 (R Z2194 u41 41) 43) u59 59),Z3322⟩,⟨Z476,Z1500,Z2488,Z3654⟩,⟨Z749,(R Z1657 u92 92),(R Z2694 u120 120),Z3866⟩,⟨(R u91 Z979 91),(R u101 Z1892 101),(R u121 (R u91 Z3040 91) 121),Z3966⟩⟩,⟨⟨⟨Z182,Z4107,Z182,Z182⟩,(R Z1230 u120 120),Z2269,Z3427⟩,⟨(R u43 Z521 43),Z1541,(R Z2592 u122 122),Z3716⟩,⟨Z792,Z1735,Z2796,Z3901⟩,⟨Z1028,(R u101 Z1937 101),(R u121 Z3138 121),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4031,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1085 21),Z2011,Z3259⟩,⟨⟨Z335,Z4149,Z335,Z335⟩,(R (R Z1337 u92 92) u122 122),(R (R Z2377 u106 106) u112 112),Z3521⟩,⟨Z618,(R u91 Z1585 91),Z2649,Z3780⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1817 u107 107),(R u56 Z2869 56),Z3928⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4066,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1142 21),(R (R Z2112 u106 106) u107 107),Z3291⟩,⟨(R u65 Z440 65),(R u28 Z1411 28),(R (R Z2430 u107 107) u112 112),Z3617⟩,⟨Z717,(R u28 Z1623 28),(R u56 Z2665 56),Z3833⟩,⟨(R Z932 u81 81),Z1864,(R u121 Z2938 121),Z3949⟩⟩,⟨⟨⟨Z160,Z4089,Z160,Z160⟩,Z1194,(R u43 (R u42 Z2226 42) 43),Z3327⟩,⟨Z480,Z1514,(R Z2537 u81 81),Z3663⟩,⟨(R Z773 u75 75),(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2710 21) 37),Z3880⟩,⟨Z989,(R u101 Z1898 101),Z3095,(R Z3972 u112 112)⟩⟩,⟨⟨⟨Z186,(R Z4112 u62 62),Z186,Z186⟩,(R u57 Z1242 57),(R Z2299 u41 41),Z3439⟩,⟨Z565,Z1545,Z2604,Z3722⟩,⟨Z796,(R Z1760 u106 106),(R Z2803 u120 120),(R Z3909 u112 112)⟩,⟨(R Z1037 u92 92),Z1957,Z3199,Z4003⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
