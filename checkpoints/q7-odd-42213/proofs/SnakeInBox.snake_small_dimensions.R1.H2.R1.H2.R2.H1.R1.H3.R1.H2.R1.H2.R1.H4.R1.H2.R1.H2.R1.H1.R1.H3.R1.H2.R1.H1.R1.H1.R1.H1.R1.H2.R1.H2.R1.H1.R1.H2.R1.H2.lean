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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15301697636) (lf 57349) (lf 57349)) (lf 1532077) (lf 1531274456746983444) (lf 3482023)) (node (lf 7379454317793297612932) (lf 103366241173668) (lf 17248690337) (lf 3162443)) (node (lf 84628054144109948558278664) (lf 17114325179) (lf 128108608430249) (lf 3359103)) (node (lf 106113677893785) (lf 8560262142083443753096) (lf 2023655) (lf 12080021539))) (node (node (node (lf 4630683653) (lf 16913465464) (lf 4630683653) (lf 4630683653)) (lf 15906218125) (lf 5973286937) (lf 3375385)) (node (lf 44533509398537) (lf 8120606745) (lf 13134568226422339960868) (lf 3408215)) (node (lf 981886983952629915) (lf 1153027620231053472) (lf 1925347) (lf 15771762704)) (node (lf 125905692598437) (lf 1053962173398220994) (lf 17114816699) (lf 126455112319016))) (node (node (lf 4765048839) (lf 1450033) (lf 6241869853) (lf 3457321)) (node (lf 945853788618653843) (lf 139101174472891) (lf 131407277777095) (lf 3375461)) (node (lf 1302559) (lf 97926681079912863791333380) (lf 140203773452495) (lf 15771828248)) (node (lf 15503532199) (lf 8707854109071898083468) (lf 9445881521099734106334) (lf 139650057355316))) (node (node (lf 40134926082057) (lf 864788446912544912) (lf 17114587343) (lf 3350935)) (node (lf 99516339626131) (lf 9298010295745849426076) (lf 66527500754985) (lf 3457393)) (node (lf 18144022470673) (lf 127007083520135) (lf 811059) (lf 139648446742556)) (node (lf 128104447402149) (lf 8781650092566125265038) (lf 17249067201) (lf 1925187)))) (node (node (node (node (lf 548883) (lf 139653278580836) (lf 548883) (lf 548883)) (lf 1925307) (lf 5973270551) (lf 3211529)) (node (lf 86321394720901) (lf 103366241058964) (lf 1153043565163184288) (lf 3342667)) (node (lf 87971199090824) (lf 9371810785588751483038) (lf 136904835670185) (lf 3473791)) (node (lf 12953329817) (lf 745551) (lf 1153058410315186392) (lf 15301640227))) (node (node (lf 10000375941) (lf 4228243495) (lf 8120901657) (lf 3440925)) (node (lf 7674638247921714299016) (lf 8120508441) (lf 130307497435301) (lf 3539287)) (node (lf 51129237069845) (lf 581699) (lf 7315693613) (lf 85772107743256)) (node (lf 125906229502117) (lf 6241755205) (lf 1153060609606779068) (lf 16912810024))) (node (node (lf 13356032135) (lf 35737416572945) (lf 139103053766813) (lf 3309867)) (node (lf 1946329107) (lf 106115557138605) (lf 9076870068535266394278) (lf 3359079)) (node (lf 52228882915351) (lf 125907840311429) (lf 1076488969238724782) (lf 86871887822876)) (node (lf 15503515783) (lf 6375989319) (lf 9445881518900173848766) (lf 125357211287616))) (node (node (lf 110511187370119) (lf 1482931) (lf 14967087321) (lf 3522881)) (node (lf 99516339626117) (lf 69823216705567) (lf 7047258153) (lf 3252619)) (node (lf 35736342749201) (lf 1646665) (lf 2023635) (lf 105563719991326)) (node (lf 97318121808009) (lf 5436448785) (lf 17249018049) (lf 2064451)))) (node (node (node (node (lf 1597573) (lf 16913317990) (lf 1597573) (lf 1597573)) (lf 11879686309) (lf 188022797303830) (lf 3358995)) (node (lf 918828892453707908) (lf 16510337202) (lf 106993846205060452603936802) (lf 3178833)) (node (lf 972865490711117960) (lf 141300197744829) (lf 1117020816129196200) (lf 92368640737296)) (node (lf 417827) (lf 1679555) (lf 140754200363224) (lf 2064419))) (node (node (lf 13221798021) (lf 12819243183) (lf 136903761928345) (lf 3522847)) (node (lf 1204243) (lf 16845889723) (lf 1062975421309026468) (lf 3277149)) (node (lf 85837127663781805736280084) (lf 1728707) (lf 139104127393965) (lf 98966247473176)) (node (lf 1026919682631049348) (lf 14027432133) (lf 69827243663455) (lf 13087703092))) (node (node (lf 40133315338247) (lf 106114751783081) (lf 8523604059) (lf 3522863)) (node (lf 1677893637) (lf 139101174472877) (lf 1908841) (lf 3506535)) (node (lf 86441664369572614550798358) (lf 1630279) (lf 8657936465) (lf 105563585773596)) (node (lf 3288670247) (lf 7449731087) (lf 70927023808577) (lf 136352327729216))) (node (node (lf 92919001325701) (lf 1466515) (lf 14966988961) (lf 3260741)) (node (lf 2080579607) (lf 106115691405471) (lf 8121032745) (lf 3449251)) (node (lf 35736342700049) (lf 99135754527527676485877768) (lf 1859763) (lf 125354929586206)) (node (lf 792726454291169416) (lf 14027448465) (lf 3227907) (lf 125357748158536)))) (node (node (node (node (lf 106662426886276) (lf 2064491) (lf 106662426886276) (lf 106662426886276)) (lf 11611185293) (lf 729161) (lf 3211543)) (node (lf 43432789811215) (lf 4362510361) (lf 59930162520133) (lf 3473749)) (node (lf 87421711769747) (lf 141300197728433) (lf 876643) (lf 13087408144)) (node (lf 55528894341157) (lf 1794255) (lf 13946306040904549089338) (lf 11274838056))) (node (node (lf 2617319431) (lf 16040452263) (lf 12765696389844770185242) (lf 3309863)) (node (lf 10403094675) (lf 35738221977629) (lf 13208364209916567371814) (lf 3318163)) (node (lf 6936696433977169445004) (lf 6778593349) (lf 8523735143) (lf 109961363914776)) (node (lf 11745435815) (lf 13758931085) (lf 14093889002892771967038) (lf 12080472116))) (node (node (lf 40134925950981) (lf 106114751766673) (lf 8523603999) (lf 3391797)) (node (lf 3556941829) (lf 139100905971869) (lf 8121032807) (lf 3285391)) (node (lf 999903581619609754) (lf 6912860231) (lf 13577380159482652917808) (lf 10469859356)) (node (lf 7046832169) (lf 14966972615) (lf 17249067261) (lf 13423370312))) (node (node (lf 110511187435657) (lf 4094074917) (lf 14832771233) (lf 3408201)) (node (lf 10256524826167014998022) (lf 17114341567) (lf 128108608659657) (lf 3187075)) (node (lf 106113677910169) (lf 8560262142083443769540) (lf 16712130791) (lf 136350046027806)) (node (lf 1044931881915957384) (lf 14698569875) (lf 3318163) (lf 136352864600136))))) (node (node (node (node (node (lf 155653) (lf 15772450916) (lf 155653) (lf 155653)) (lf 1925293) (lf 186923151458324) (lf 3514795)) (node (lf 15944059559941) (lf 103366241173652) (lf 1153043565163249872) (lf 3195211)) (node (lf 88520954912905) (lf 12819226783) (lf 136904835899593) (lf 3383707)) (node (lf 10805813401) (lf 647245) (lf 2039929) (lf 12885426211))) (node (node (node (lf 10000343173) (lf 139654620758136) (lf 10000343173) (lf 10000343173)) (lf 1433647) (lf 8120901657) (lf 3408153)) (node (lf 82209907429036952849055752) (lf 4362412057) (lf 128108474425509) (lf 3424599)) (node (lf 981886983818403986) (lf 1153027620096835744) (lf 2056427) (lf 136349106503696)) (node (lf 99517145063557) (lf 5436448837) (lf 9372081034554964132026) (lf 11275165736))) (node (node (lf 11208302727) (lf 4362477615) (lf 6241755165) (lf 3522857)) (node (lf 1220629) (lf 103916399665309) (lf 128108608413863) (lf 3391845)) (node (lf 52229017165847) (lf 125907840344261) (lf 140203773452463) (lf 136349643374616)) (node (lf 127004935774343) (lf 1695823) (lf 9445881521099734106302) (lf 12885450816))) (node (node (lf 79790579942186610048679940) (lf 1466419) (lf 14966972575) (lf 3375425)) (node (lf 86321931657349) (lf 1564735) (lf 57731273269289) (lf 3482023)) (node (lf 35736342749213) (lf 927851487757353094) (lf 203417839222834) (lf 10603487262)) (node (lf 97318121824393) (lf 1712209) (lf 17249050873) (lf 1925315)))) (node (node (node (node (lf 9518817198302440767492) (lf 15435915366) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128655344124076) (lf 6375923735) (lf 3260681)) (node (lf 95118293082253) (lf 16577454247) (lf 1153043564894748832) (lf 3457357)) (node (lf 118757994471572) (lf 1581121) (lf 1117020816129425608) (lf 3506559)) (node (lf 12953329809) (lf 745539) (lf 140754200477928) (lf 15435874339))) (node (node (lf 11074117765) (lf 7449468967) (lf 16711885001) (lf 3522845)) (node (lf 7674638256168252850316) (lf 12819341499) (lf 1062977070778040516) (lf 3359067)) (node (lf 33537051025421) (lf 811075) (lf 13429720636300764741676) (lf 86871619387416)) (node (lf 125906229436549) (lf 7315497029) (lf 1139548160517701820) (lf 139649252048936))) (node (node (lf 891803995215036551) (lf 4362477609) (lf 16980353229) (lf 3326251)) (node (lf 3556941843) (lf 106115557138589) (lf 9076843046387410583718) (lf 3408231)) (node (lf 52231030431767) (lf 918844288368394372) (lf 1144045712696787118) (lf 10469269532)) (node (lf 1035923583082487942) (lf 7449731143) (lf 9408965512754617893054) (lf 126456722931776))) (node (node (lf 110512261111943) (lf 12550840499) (lf 14967087265) (lf 3547567)) (node (lf 702645114753925252) (lf 69823216607263) (lf 66527500738633) (lf 3375481)) (node (lf 18143888220177) (lf 99135754527527676485877828) (lf 2023603) (lf 10603749406)) (node (lf 128104984289445) (lf 5436416017) (lf 3162371) (lf 2064579)))) (node (node (node (node (lf 1204359) (lf 139653412798566) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 188022394503190) (lf 3522835)) (node (lf 1171471) (lf 16510238886) (lf 15504023779) (lf 3375445)) (node (lf 17044376608787) (lf 106115691323553) (lf 1925227) (lf 98965710602256)) (node (lf 811043) (lf 1794253) (lf 2056315) (lf 17046683683))) (node (node (lf 1105927) (lf 16040468655) (lf 136354006106264) (lf 3178789)) (node (lf 1543675923) (lf 9224227824150620029082) (lf 1062977070777794724) (lf 3342685)) (node (lf 85837127663781805736230924) (lf 1859779) (lf 1067481769849749676) (lf 105563317338136)) (node (lf 1368103) (lf 15906513101) (lf 14093889002893577404510) (lf 109963242962996))) (node (node (lf 40133852209159) (lf 106114751783057) (lf 6376087583) (lf 3195187)) (node (lf 3556974613) (lf 139101174472861) (lf 7047274597) (lf 3539303)) (node (lf 86441664369572614550798350) (lf 5302198343) (lf 13577380159482921549904) (lf 109961632350236)) (node (lf 26940786663433) (lf 100949364644900102929432590) (lf 8658083905) (lf 16913006656))) (node (node (lf 110511187370117) (lf 12550824083) (lf 14832836817) (lf 3211591)) (node (lf 1677910023) (lf 140200686117051) (lf 7047028777) (lf 3473785)) (node (lf 88521357631641) (lf 99135754527527676485861384) (lf 1728691) (lf 126454441230366)) (node (lf 1044931881915957412) (lf 14027432137) (lf 3252619) (lf 126457259802696)))) (node (node (node (node (lf 1409359877) (lf 2064619) (lf 1409359877) (lf 1409359877)) (lf 15906218149) (lf 991321) (lf 3227927)) (node (lf 96216999387271) (lf 8120705077) (lf 13134568226422340206660) (lf 3490133)) (node (lf 102815008792731) (lf 869299194305052832) (lf 1007723) (lf 109960827043856)) (node (lf 55528894275589) (lf 1925327) (lf 17114833147) (lf 13087604776))) (node (node (lf 4764803079) (lf 12819226767) (lf 14967087323) (lf 3375401)) (node (lf 12013707411) (lf 35738221912093) (lf 13208337187768711561254) (lf 3514795)) (node (lf 8117288054694580748428) (lf 4899512325) (lf 7449927727) (lf 125354526933016)) (node (lf 96218610196615) (lf 15906611405) (lf 14093884496544365527102) (lf 15772057652))) (node (node (lf 22541666230281) (lf 106114751733905) (lf 12913288357382577569822) (lf 3506485)) (node (lf 83417800140907063963435012) (lf 139100905906333) (lf 7047274569) (lf 3375473)) (node (lf 999903581619609742) (lf 6912794631) (lf 13577380158383141290032) (lf 15771861020)) (node (lf 89464347790445215167578120) (lf 16040714439) (lf 141304359002305) (lf 15301640259))) (node (node (lf 110512261177481) (lf 3557072917) (lf 17248788641) (lf 3424585)) (node (lf 1253401) (lf 106115691307167) (lf 128108608659625) (lf 3219847)) (node (lf 10805829785) (lf 7969930299079227113608) (lf 2040055) (lf 16912728094)) (node (lf 1044931881915941000) (lf 119860928987282) (lf 3326211) (lf 16913072200))))) (node (node (node (node (node (lf 548869) (lf 136354743648356) (lf 548869) (lf 548869)) (lf 1532079) (lf 186922882859028) (lf 3547567)) (node (lf 24740957921293) (lf 99517749035156) (lf 999920078052524192) (lf 3244363)) (node (lf 119307817394325) (lf 17114325167) (lf 136904835899561) (lf 3408255)) (node (lf 12953329821) (lf 630851) (lf 1693423836756508760) (lf 1597475))) (node (node (node (lf 11074084997) (lf 17047715966) (lf 11074084997) (lf 11074084997)) (lf 4228259887) (lf 8120901705) (lf 3473689)) (node (lf 6493974569610265067656) (lf 8120705065) (lf 130307497681061) (lf 3473751)) (node (lf 981886983952621714) (lf 1597507) (lf 1941613) (lf 16912613392)) (node (lf 125906229469349) (lf 6241787981) (lf 1153060609606910172) (lf 15771959336))) (node (node (lf 13355786375) (lf 3288719377) (lf 1567303803656044572) (lf 3195179)) (node (lf 1677893651) (lf 139100906021045) (lf 127008828350631) (lf 3457381)) (node (lf 17044242358287) (lf 112713432342661) (lf 131407143362735) (lf 16912678936)) (node (lf 11745419399) (lf 5436465223) (lf 9445881521099733975230) (lf 13087801408))) (node (node (lf 84122371432583) (lf 3557187603) (lf 17114587295) (lf 3408193)) (node (lf 99516339658901) (lf 69823350956091) (lf 8121032805) (lf 3359091)) (node (lf 18144022437905) (lf 1035937878814244998) (lf 2056439) (lf 92369580261406)) (node (lf 128104984289447) (lf 5436465225) (lf 141304224751809) (lf 16643981379)))) (node (node (node (node (lf 1106053) (lf 15772467302) (lf 1106053) (lf 1106053)) (lf 1417261) (lf 188022797303878) (lf 3293449)) (node (lf 112710479126669) (lf 12752142502) (lf 1153042465383121056) (lf 3359055)) (node (lf 118757524668552) (lf 96718788228421268288176160) (lf 1117020816129425576) (lf 83572547584016)) (node (lf 303139) (lf 12175328519692063703106) (lf 140754200477912) (lf 1925155))) (node (node (lf 11074183301) (lf 91277957943850287122137102) (lf 14564270233) (lf 3359007)) (node (lf 7674638256168252850312) (lf 12685107379) (lf 1062977070778040484) (lf 3440987)) (node (lf 51131384569883) (lf 1614019) (lf 139104127590605) (lf 10200834072)) (node (lf 810742502202318980) (lf 7315628109) (lf 1153060608667254972) (lf 105565196386356))) (node (node (lf 1122313) (lf 3288670225) (lf 16980353181) (lf 3359023)) (node (lf 29139004497941) (lf 139101174472885) (lf 9076870068535266164902) (lf 3424615)) (node (lf 86440483642843358226989070) (lf 1026930679425286276) (lf 8657952877) (lf 92369446043676)) (node (lf 1384489) (lf 5302181903) (lf 2105473) (lf 12885778496))) (node (node (lf 84122371432581) (lf 12148170899) (lf 17248805081) (lf 3178821)) (node (lf 810733704834072708) (lf 11732417495893935505438) (lf 66527500738601) (lf 3408249)) (node (lf 35736342732825) (lf 99135754491495030974873608) (lf 2056419) (lf 13087522846)) (node (lf 128104447385737) (lf 12396576851988690042896) (lf 3187075) (lf 17046683715)))) (node (node (node (node (lf 1597575) (lf 16643981419) (lf 1597575) (lf 1597575)) (lf 15906250925) (lf 188022797156374) (lf 3178773)) (node (lf 17043571204103) (lf 16510337190) (lf 1053968771944571074) (lf 3391829)) (node (lf 32437673631771) (lf 141300197744817) (lf 893035) (lf 105562780467216)) (node (lf 1351717) (lf 1925325) (lf 8523833435) (lf 98967321215016))) (node (node (lf 1006706695) (lf 12819226791) (lf 6376104027) (lf 3211559)) (node (lf 3422740499) (lf 1548349) (lf 1892455) (lf 3211615)) (node (lf 86322065875085) (lf 1613893) (lf 1135037413930401964) (lf 10201096216)) (node (lf 56628003266567) (lf 14832738501) (lf 14093889002893577404478) (lf 125356405981236))) (node (node (lf 13745036271621) (lf 106114751766697) (lf 8523604047) (lf 3309875)) (node (lf 1946329093) (lf 103915996946589) (lf 66527500755045) (lf 3178861)) (node (lf 86441664369572614550765582) (lf 6912811079) (lf 13577380159482921549872) (lf 125354795368476)) (node (lf 2751766537) (lf 14966989007) (lf 8658034753) (lf 139650862661696))) (node (node (lf 110512261111941) (lf 1482805) (lf 17248788697) (lf 3227975)) (node (lf 2080563219) (lf 12953575599) (lf 66527500509225) (lf 3506553)) (node (lf 10805829789) (lf 128107132035269) (lf 1126035161941164210) (lf 10604077086)) (node (lf 8560081976655523119240) (lf 14027432081) (lf 3260675) (lf 13422649416)))) (node (node (node (node (lf 4630585349) (lf 17046683755) (lf 4630585349) (lf 4630585349)) (lf 12684992653) (lf 729113) (lf 3277079)) (node (lf 927837190414786694) (lf 3557105689) (lf 13134568226422340206628) (lf 3539285)) (node (lf 102814874558611) (lf 1153027620231151792) (lf 1941739) (lf 125353990062096)) (node (lf 88253503491431971867082756) (lf 1794243) (lf 16980599003) (lf 109962437656616))) (node (node (lf 2617434119) (lf 16040583343) (lf 14698569883) (lf 3408169)) (node (lf 14161191059) (lf 106115557187765) (lf 13208364209916567142438) (lf 3309923)) (node (lf 8117414157133615939732) (lf 6778626117) (lf 8523735119) (lf 126454038577176)) (node (lf 127005338443943) (lf 14832738445) (lf 141304358985919) (lf 136351522422836))) (node (node (lf 40133852274697) (lf 864788446912544936) (lf 17114587355) (lf 3522869)) (node (lf 86321931657363) (lf 7084401006900703232156) (lf 7047274537) (lf 3408241)) (node (lf 1318945) (lf 98531217785703672605851654) (lf 1007715) (lf 136349911810076)) (node (lf 97318121824421) (lf 16040845519) (lf 17249067257) (lf 15302418532))) (node (node (lf 110512261243017) (lf 11363464594523139899412) (lf 17248755921) (lf 3457353)) (node (lf 1677910037) (lf 140200686117039) (lf 136904835915977) (lf 3309947)) (node (lf 10805829777) (lf 8560262138234951729288) (lf 17114783975) (lf 139648580960286)) (node (lf 10994736881380318609442) (lf 6241689621) (lf 3350935) (lf 139651399532616))))) (node (node (node (node (node (lf 548871) (lf 16913301604) (lf 548871) (lf 548871)) (lf 1925295) (lf 186923151294484) (lf 3383707)) (node (lf 42333143965709) (lf 846776247694688404) (lf 1153043565163249824) (lf 3293515)) (node (lf 119307280490633) (lf 17114325151) (lf 128108474212521) (lf 3441023)) (node (lf 10805780625) (lf 647235) (lf 141303956185305) (lf 13422362659))) (node (node (lf 13221568645) (lf 7449485359) (lf 5973286937) (lf 3522841)) (node (lf 7674566190327676371080) (lf 8120705049) (lf 130307766132901) (lf 3490135)) (node (lf 1286173) (lf 565315) (lf 7315693645) (lf 139647641436176)) (node (lf 125905424130181) (lf 7315529805) (lf 1153060609606910140) (lf 136350717116456))) (node (node (lf 11208351879) (lf 4362477613) (lf 16980353243) (lf 3244331)) (node (lf 29139004465171) (lf 139100906021021) (lf 9076870068535266394310) (lf 3506533)) (node (lf 34636696870935) (lf 125907571875973) (lf 1144045712696983726) (lf 139648178307096)) (node (lf 15503581351) (lf 6376005711) (lf 9445881521099197104318) (lf 109964048269376))) (node (node (lf 92919001325703) (lf 11289668610479358230546) (lf 1144036915530023070) (lf 3473729)) (node (lf 99516071190661) (lf 69823350956063) (lf 7047258185) (lf 3391859)) (node (lf 35736342749209) (lf 1035941177349128326) (lf 2023651) (lf 98966650126366)) (node (lf 128104447402121) (lf 5436448841) (lf 17249050817) (lf 16644595832)))) (node (node (node (node (lf 1204357) (lf 136354877866086) (lf 1204357) (lf 1204357)) (lf 7315267629) (lf 1540282755513368598) (lf 3440913)) (node (lf 918828891648401540) (lf 135252682358950) (lf 6913040483) (lf 3490127)) (node (lf 118757994471560) (lf 106115691421873) (lf 1049465172316979368) (lf 86871082516496)) (node (lf 319523) (lf 1695949) (lf 136905708339416) (lf 16643981347))) (node (node (lf 13221666949) (lf 11879702695) (lf 16711884953) (lf 3440927)) (node (lf 7674638256168252833928) (lf 12685107355) (lf 1044961022799544484) (lf 3178845)) (node (lf 51129505521685) (lf 1630403) (lf 139104127590573) (lf 92369177608216)) (node (lf 1026915284316102788) (lf 100344827939109294114897932) (lf 2089087) (lf 12080144436))) (node (node (lf 13745036271623) (lf 4362477585) (lf 1826911) (lf 3440943)) (node (lf 1946361877) (lf 106115557073053) (lf 9076870067985174806694) (lf 3457383)) (node (lf 86441664234464075638292494) (lf 1026932878448541828) (lf 7449976913) (lf 98966515908636)) (node (lf 2751782949) (lf 7449862223) (lf 8658083961) (lf 15772155968))) (node (node (lf 110510650499205) (lf 1532083) (lf 14967054497) (lf 3227973)) (node (lf 1677910035) (lf 12953575611) (lf 8121032777) (lf 3424633)) (node (lf 35736342732817) (lf 99135754527523827993837576) (lf 2056371) (lf 109961766567966)) (node (lf 128104984289417) (lf 14027448521) (lf 3195139) (lf 17047249022)))) (node (node (node (node (lf 1597587) (lf 16644923512) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 1777753) (lf 3326229)) (node (lf 25840603766799) (lf 4362510377) (lf 1876069) (lf 3424597)) (node (lf 50029859676187) (lf 106115557105825) (lf 909419) (lf 9664225296)) (node (lf 55528894308389) (lf 1695939) (lf 8523833403) (lf 105564391079976))) (node (node (lf 1543577607) (lf 11745419407) (lf 8255152219) (lf 3227943)) (node (lf 10109040946669330530323) (lf 35738222026781) (lf 13208364209916567371846) (lf 3244383)) (node (lf 121506840682645) (lf 5167980613) (lf 1957999) (lf 13087473688)) (node (lf 10846892702916925472774) (lf 15906480325) (lf 14093889002893577273406) (lf 126455917625396))) (node (node (lf 40133315338245) (lf 97318390276241) (lf 6375989279) (lf 3375413)) (node (lf 3557007381) (lf 139100905971885) (lf 57731273498697) (lf 3309933)) (node (lf 999887088878043278) (lf 4899528711) (lf 13577299093589848621104) (lf 126454307012636)) (node (lf 3288670217) (lf 16040730831) (lf 141304359002361) (lf 13422362691))) (node (node (lf 92919001391241) (lf 29140480991253) (lf 14832836769) (lf 3375433)) (node (lf 2080563207) (lf 12953575583) (lf 136904835916005) (lf 3539321)) (node (lf 88521357598865) (lf 119310502109321) (lf 17114800375) (lf 15771877406)) (node (lf 1044928033423917192) (lf 14027399313) (lf 3293443) (lf 15772221512)))) (node (node (node (node (lf 2483200005) (lf 17047576702) (lf 2483200005) (lf 2483200005)) (lf 15906349229) (lf 8120901705) (lf 3293463)) (node (lf 927837191354318991) (lf 8120606761) (lf 13134550210374361710628) (lf 3359063)) (node (lf 120409073885339) (lf 1153027620231151776) (lf 1958123) (lf 126453501706256)) (node (lf 99517413531813) (lf 1925339) (lf 16980598971) (lf 125355600674856))) (node (node (lf 4764917767) (lf 16040452239) (lf 1810525) (lf 3424553)) (node (lf 14161240211) (lf 106115557187741) (lf 128108608643239) (lf 3342691)) (node (lf 8117414157133615890572) (lf 6778560517) (lf 8523735087) (lf 10201423896)) (node (lf 11342766215) (lf 15906480269) (lf 141304358887615) (lf 16912908340))) (node (node (lf 40134926016521) (lf 797232803100295312) (lf 14967070879) (lf 3211583)) (node (lf 99516071190675) (lf 9298023808194401632412) (lf 66527500755017) (lf 3441009)) (node (lf 18144022470681) (lf 127007486189767) (lf 1007667) (lf 16912711708)) (node (lf 92919941079177) (lf 16040714383) (lf 141304358969537) (lf 15435874371))) (node (node (lf 7379454313395251101828) (lf 103915996881045) (lf 17248755873) (lf 3490121)) (node (lf 1677910025) (lf 12819325087) (lf 136904835915945) (lf 3416479)) (node (lf 12953329823) (lf 8560262142083443769480) (lf 2089207) (lf 11274616867)) (node (lf 1433773) (lf 186923151458372) (lf 3416479) (lf 126459138850916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x622ccc51b0b31 0xa52032c06500da 0xa42036c28d0ad6 0x68c144428d84d2) (w 0xbf4105429581d2 0x1cc00c42f385e6 0x1bfc361407380d2 0x20a61658282904f)) (q (w 0x19dc415c7030d3d 0x138c1b7840f105b 0x8fc04e482f86aa 0x15ac2b884c8813b) (w 0x174c29c85b4847f 0x20ce2bf85c09063 0x169241ac82b0c41 0x106420148378b36))) (q (q (w 0x37c07380189073 0x20f638187009077 0x48e138826f0245 0x20fe2f185e90fa5) (w 0x20843e885e70b49 0x1f4c0bf877a9083 0x21160bd810e9087 0xbc617882fb0415)) (q (w 0x1fe217dc48f096d 0x1ce2423c42f085a 0x212642387430856 0x212e2cd85db0b51) (w 0x178c426c5090b21 0x1ef43d987950f7e 0x1a7c3818692909f 0x1de40bf87d090a3)))) (q (q (q (w 0x21562cd85a890a7 0x101242bc2cd1095 0x106c42cc40d10a2 0x181c372856290b7) (w 0x21760bd87788dcb 0x16a242fc5d10b6d 0x21862ec859b05ae 0x1a92431c4d90ab1)) (q (w 0x219e36788658dc6 0xa42434c30700d9 0x1a52435c57f060e 0x14143e4486d8dfe) (w 0x1f22437c7970fa2 0x21c63cb87c70a0e 0x1f52439c86b0e8d 0x1bc434b487590d6))) (q (q (w 0x4cc20388778c52 0x21ee268837e90f3 0x1f1a301c6030e15 0x10b43fe487d885a) (w 0x2206216876e90ff 0x82a441c59b0b4d 0x22160cf81a51006 0x2152443c7030cc5)) (q (w 0x186407c48898bb2 0x22362b582829117 0x55a447c2550415 0xefc2d5417382e6) (w 0x224e21687529123 0x1b6a44ac5390b71 0x15ec2c748978e06 0x187a44dc5091133))))) (q (q (q (q (w 0x86c10545f98bf2 0x227637f86dc8c3f 0xe3432486b90d0d 0x15ec2c6489f83fa) (w 0x228e1e6840c9143 0x16a2452c19f0511 0x17f432548a7859a 0x15fc148464b83fa)) (q (w 0x22ae0df806c9153 0xbcc18e48ad85ee 0x16a2457c2cd033e 0x167c10548b185b2) (w 0xdf41d8837e9167 0x186c37486b6916b 0x1ade108820a8c37 0x6232cc6ff0cb1))) (q (q (w 0x1aec32d48b78fce 0x1b8c34c48b98d36 0x127c20288bb8d8a 0x22fe272873a917b) (w 0xa0a266c5810999 0x6e403648c185b2 0x2316180820a9187 0x162a443c8870e01)) (q (w 0x6243d648c78bae 0x232e43686ec9193 0x1b04466c7030d91 0x15a42b98292919f) (w 0x234e2bf829291a3 0x7f246ac5d31045 0x15dc2c646498c92 0x225e44b870091af)))) (q (q (q (w 0x236629c85b910c6 0x236e28081c303f1 0x22c2300c6010de5 0x84c10548dd889a) (w 0xc14108826091bf 0x98603681f903ee 0x1042470c5010382 0x62471c6070d3e)) (q (w 0x9a4460476d8eda 0x60416983229183 0x8d4117831a91cb 0x23a6071811091cf) (w 0x1c1c475c6f10d45 0x23be2cd85c091db 0x191c478c6e90be1 0x168c2ba48f38016))) (q (q (w 0x23de16b820a91eb 0x181e303869f0819 0xa0c47bc2c511ed 0x2c478868491f3) (w 0xac42d148f1871a 0x168e13885750522 0xa1247dc6e90d09 0x1bfc33c48fd84d2)) (q (w 0x24061b588ff8d2a 0x12b2481c52d0955 0xb6c10549058a5a 0x17f42fd42c7858e) (w 0x17f613680c08bf7 0x241e2ff869507fd 0xa0c17f82170415 0x2426134828d050a)))))) (q (q (q (q (q (w 0x1a9a485c0e10031 0x384460490d8d76 0x2446137820a921f 0x162a489c0e91181) (w 0x245e26189158af2 0x1f1a48cc2ef063d 0x82a48dc7c90672 0x1aec33f491d8b42)) (q (w 0x189e3028626923f 0x1d3a490c33907fd 0x17c40054923819e 0x8bc18e45f38be6) (w 0x1a542014925846a 0x24a608d8158924f 0x24ae3d983390f69 0x24b60e389110521))) (q (q (w 0xa02497c0310699 0xac42ba493184d2 0x82c496826f1267 0x9a43dd4935838e) (w 0x24e60de820a926f 0x197249dc2e30b69 0xcec3f846058c0a 0x23cc0fe465d867e)) (q (w 0x24f60d4893091e7 0xe32323c64703f9 0xaf4105493f8d0a 0xb54161820a9283) (w 0x250e37186e08587 0x251619c84e706d5 0x251e40385d71011 0x2024a4c02d0505)))) (q (q (q (w 0x85c141494b804a 0x253e371867c929b 0x1012491c0d31245 0x14bc256495191fe) (w 0x25562af85b692a7 0x2a4abc86d0c45 0xc6a2f5c5ed0bd6 0x17fc49345ed85ee)) (q (w 0xb448545ff8c46 0x9a416189310506 0x189437186408c47 0x249e17c85c29217) (w 0x6248ec5231239 0x170a487c90f1226 0x9a447c49598b36 0x256e0e0879691f3))) (q (q (w 0x100a4aec3fb0ae9 0xffa4afc49d1176 0x13408449619236 0x259603e811092c7) (w 0xb7a4a0c2c91281 0x10743984967842e 0x25ae2f1882492d3 0x14942aa496d922e)) (q (w 0x25c638186c092df 0x245e48b85dd12d9 0x25b622c82e70b6d 0xc8c0748211035d) (w 0x61416582830502 0x10ac41f858c92e7 0xbdc3b349758af6 0x82a4bbc0f100da))))) (q (q (q (q (w 0xa3c1298259055a 0x16ea156c321063e 0x14e44bcc4b70aba 0x1d9c3e0845912f7) (w 0xab417182f705f2 0xdc41f587130316 0x1aec33b87070da2 0x1a8c35387030de2)) (q (w 0xd544bb84130d3e 0x138c030858d082e 0x1eb43db87b30bd2 0x25f62bd829d0f76) (w 0x10841aa8459081d 0x26062f187d292ff 0x25f44c1c2690525 0x25024bac9750af6))) (q (q (w 0x2616190831f04a6 0x15ac2d384a70501 0x261e2c8858d0aca 0x169c18f852f05e5) (w 0xa024c4c59b059a 0x8542d3856f0422 0x20d641a81009317 0x24c24c6c2cd1041)) (q (w 0x263e13489499292 0x16ca4c8c2f700d9 0x179c41049938a72 0x100c21f8840932b) (w 0x24c4141821b0186 0x1a4c14982690aca 0x1164208869f0e06 0xbd417c820b1046)))) (q (q (q (w 0x10744c6806d05de 0x1de40788269102e 0x2a2420c7d11322 0x24c3fc872307ee) (w 0x554026806100b6 0x1bc4310862f0202 0x24e34f86a30e06 0x2a608a8117113d)) (q (w 0x15524cbc9710e01 0x1ef24ccc7030db6 0xaa44ba829d1082 0x255e4ab810092eb) (w 0x10424cdc6f10e0d 0xa4a049c41d0126 0x1ef4134899d8b02 0x7fc1008308933f))) (q (q (w 0x13dc24984ca9343 0xbd410549a38af2 0x9a414149a585de 0x8cc109825e934f) (w 0x5fc1568321063e 0x133c3dd87ad0bd2 0x15e4147857104d2 0x26a633c8372855b)) (q (w 0xab614e81cd0559 0x26ae20288ff06e5 0x1eb24d6c2d70fa5 0xbdc4d7c29304d2) (w 0xab614e8579055a 0x10fc0c282cf0279 0x10141ff80c31246 0x24ac34f87030d26))))))) (q (q (q (q (q (q (w 0x11641cc8411024a 0x82c3e0854b0842 0x13f411e82f90f66 0x1eec3d689770ece) (w 0x9a413784cb099e 0x1b4149857104e2 0x1012092c9a30af2 0x255e0af80cf12ae)) (q (w 0x267c14e82ad0249 0x496154829d12ea 0xa22156c3390809 0xc8a4bac3230422) (w 0x24c0ae899f932a 0xa0c10c82110186 0x82c07884591262 0xbbc4a087791046))) (q (q (w 0xb8c11a82f705f2 0xa743de8269102e 0x116441149a38552 0xfc41fa83a09363) (w 0xacc09a811f014e 0xc6c108825f0416 0x24c414180eb030a 0x10c02381c51282)) (q (w 0x47e1348013001a 0x4d620888510805 0x26343e889951249 0x160408f83f18396) (w 0x1ef44d1828d0aca 0x73440b87e70fa2 0x494154829d01f6 0x18402d871a87eb)))) (q (q (q (w 0x9a411a82908e37 0xfea4d9c57b1347 0xe7c3f18575017a 0x24c447e89410a46) (w 0x25024dac2690af6 0x1dea4dbc2cd1036 0x11dc08085ad01e2 0xa3419182f702ba)) (q (w 0x263c0d782110436 0x163420b80cf136e 0xa0a4dcc5e90af6 0xce44a084050186) (w 0x18944dc87550eb6 0x76c32086e30d32 0x105c26881b300c2 0x65413484f712e6))) (q (q (w 0x7340e584bf136a 0x17a42c689b30b16 0x242c08046258af6 0x1dbc38d80f103b6) (w 0xc8c17b815d0316 0x263c0d78211051a 0x1fdc3a98941019e 0x105c26881b30c4a)) (q (w 0x9a427b89730856 0x72c25f89b5032a 0x16344d9858b039a 0x2572312c57b0bd2) (w 0x128c1058523073e 0xa0c07589730352 0x17a42c582691262 0x14844ae44a38af6))))) (q (q (q (q (w 0x128c4a08523073e 0x540e2828d05de 0x9a43128013001a 0x128e2bd80fb039a) (w 0x12f4312c6bb0da1 0x25fc29c871b8d4e 0xbe43b387c101e2 0x1efa485c35505ee)) (q (w 0x25fe105897385a2 0x1ecc485829104de 0x162c2c684d10856 0x1eec2f4857b0366) (w 0x26ce14e81c90f6e 0x25fe3dd82ef12fd 0x26d615f82cf0415 0x113c22c85c50f81))) (q (q (w 0x26ee23285c49373 0x128c4bf857b0521 0x15cc4b9893492ff 0x26cc0e5897f0ae2) (w 0x128c3dd857b039a 0x189c0804573853a 0x10444918834926b 0x16343e0841708b2)) (q (w 0x1c4c4ac80f100b6 0x5fc0c582e10ece 0x8d4190815d030a 0x7fc1028239045e) (w 0x17a42bd829d0ae6 0xcd425845738946 0x8543d9850f105e 0x16c20b842b0422)))) (q (q (q (w 0x162c2c6820b01e2 0x9bc3b387131372 0x5fc0c5856f0ae2 0x73418e831f0522) (w 0x1edc3dd85e90af6 0x10ac48587b2905f 0xa742c5858d09a2 0x1edc41785e90af6)) (q (w 0x17a4492829d0366 0x9641f58712905f 0x61433b832306e6 0x255c34f874f0e06) (w 0x1ed403083390822 0x13f427b84170f66 0x11642c5858d09a2 0x1d9c3e0820b01e2))) (q (q (w 0x15ec17b82f905de 0x255a41ac7bb0bd2 0x105c3d987b50672 0x162c2c684fd09ee) (w 0x17fc080490b81e2 0x1c4c02d890a8bff 0x5fc0c5874f0ece 0x20bc41a831f030a)) (q (w 0x17a42518573124a 0x101202dc57b053a 0x21d43b445739236 0x12f40788539105f) (w 0x13dc3e583550826 0x1a6435286c90ae6 0x190431d86e30e06 0x10ac3e3806103b6)))))) (q (q (q (q (q (w 0x162c2c684d1082e 0x30c49881950af6 0x6cc4c082690506 0x4941fa805b0f5a) (w 0x268c1054835853a 0x1f3c2bd82c505ae 0xa7402d87ad0fa6 0x25ce47b87d29217)) (q (w 0x25fe25e88670825 0x20ba312c6250cfd 0x242c41a467f81e2 0xa02092c12507ea) (w 0x806100826b035e 0xfd62bf82f90519 0x16c036482f9046 0xa743de87c105f2))) (q (q (w 0x15ec4c148358552 0x20bc251c4a31347 0x104a417c2a9106a 0x1b2a33ec67d10ca) (w 0x12414948358dfe 0x26ce1ed854a90cb 0x57c10c82110125 0x1de410580f108b2)) (q (w 0xa3417182f705de 0x24c4492875d0186 0x179c166890f0506 0xcbc43289831042) (w 0x20bc251881704d2 0xfc20afc2a9024a 0xfc60e688410092 0xfc2417c5a71041)))) (q (q (q (w 0xaa40af85810946 0x10ac2c6415f824a 0xfc402d897c87e3 0x57c3de85e90af6) (w 0xdba1f8c2a9053a 0x25dc3da83390cfa 0x16c21084d109ee 0x4942bd83510b16)) (q (w 0xa740af87bd0bd2 0x1ecc03083f10552 0x17a41f8858b09fa 0xa740af87bd0af6) (w 0x20b41b7405b8552 0x57e2bd89ae80c3 0x57a1f8c4930991 0x57e15487d1053a))) (q (q (w 0x128e21584fd0b1d 0x263c00c80bd0b45 0xd8c48583990506 0x13142d7858b0bc6) (w 0x128c0af89170986 0x9a443287cf065e 0x1f442bd829d0f5a 0x57e092805b0552)) (q (w 0xd96197842b06c9 0x16321ccc6f10dbd 0x57c1b284a39302 0x1eb42bd826910ca) (w 0xaa4092805b0fa2 0x60c076405b853a 0x34021810f021a 0xa4411a81cb0026))))) (q (q (q (q (w 0x214420941258526 0x57e1aa84191072 0x16c399842f0945 0x444012828486cb) (w 0x15ec1b2411181ce 0x130e166874486cb 0x17a4262c57b0b15 0xc8c17a89b48b47)) (q (w 0x130c498467d8642 0x14e438d840c905b 0xbe4395874708b2 0x62c244471b85ee) (w 0xfac21f844f0e1a 0xdc4201840d07c6 0x1b8c33b86930d4a 0x210636486cf0e06))) (q (q (w 0x14dc29c89590e8d 0x1d1438d8841097a 0x754416873104f6 0xd5420b8195039e) (w 0x17a42c685831092 0xa3c11788de839f 0x15bc2d08321063e 0x1d1c2e485c308de)) (q (w 0x7563a085370a72 0xc8411782590415 0x76c02f870d0316 0xa44036863b04de) (w 0x75425e86c90e06 0xd5420b87410e36 0x1c1c368897a83ab 0x1a8c35386f10d76)))) (q (q (q (w 0x1cac3a38459081a 0x1a9e17182f705f2 0x75238dc1b300d9 0x1344353871b039e) (w 0x21241aa84170b46 0x15ec2f4858d0b06 0x112c1f9848c839f 0x168e08b843883ab)) (q (w 0x169a353c8bb0935 0x266c366482d8a4a 0x22ee37186ce9083 0x101241ac8350d29) (w 0x237e1b4892b0832 0x23ca485c0970151 0x4540898095012e 0x23ce0b0815102aa))) (q (q (w 0x73c487c42f1141 0x73e1b285e900b6 0x17a40e7890f0e79 0x133a0e7c05b06ca) (w 0xdb40d9853706a2 0x17c1f581db0aae 0x209422c877a86cb 0x82c12c867c86db)) (q (w 0x245e0d982928aaf 0x1c04381863b03b6 0x10c011807e92ef 0x25ee087810b0526) (w 0x16ee2db854d0b75 0x10bc2bc85e90b19 0x10bc2bc858c92fb 0x26be37186c49337)))))))) (q (q (q (q (q (q (q (w 0x26e608780230215 0x73c4be89811335 0xa0c155896692fb 0x37c0324967850a) (w 0x1960c3810f0216 0xc8233dc3990cf5 0x15bc1414981845e 0x101421f80c30b52)) (q (w 0x20b4250499b87fe 0xa2414181950ade 0x14cc10a8322905b 0x169c2d483bb08ee) (w 0x16b423b8322937b 0x12840d785250422 0x15bc1408195005a 0x1aec363882d137a))) (q (q (w 0x1d14166899b0d36 0x134427b873b0672 0x16342c584171092 0x1d042bc8583039a) (w 0x16ec250482d8bd2 0x1cac38286c708b2 0xb8c17b86ff0d76 0xffc18f86950d36)) (q (w 0x16ee20b843f08ee 0x1ca418f82f50aad 0x101438680d70316 0x19e436e869906ca) (w 0x1b1437f86e30c7a 0x16b429284a10d86 0x167c2cd87470b76 0x1d044de856d0b26)))) (q (q (q (w 0x1cec0cb8339082e 0x212426884f70e8a 0x15e42c1858d0b16 0xd9641687310bd2) (w 0xa3a2abc65b04f9 0x1aec2ab45bb838e 0x1014147869b04c6 0x82c06b82f5038e)) (q (w 0xb4416982c10e52 0x1cec0cb83390e8a 0x162c20b884909ee 0x1cc41b282b50b1a) (w 0x1d0439985e9105a 0x160c0e7857912fa 0x20ac37541cf80b6 0xa7c261873086cb))) (q (q (w 0x179c3a244c38e86 0xd942084557924a 0x1b21b2c41b0b0a 0x82a2abc2f50aae) (w 0x23b4208465b85de 0x15fc17c828e8d87 0x1d142f385a68d8b 0xa4c2b289310436)) (q (w 0x1d0403682ef0416 0x155c14f873104d2 0xbdc22c872a8dbb 0x16da416c2f90e8e) (w 0x100c2e7869b0c06 0x169c21f85930836 0x30c3a285e70b5a 0x9a449882830436))))) (q (q (q (q (w 0x1d0c3a387410416 0xb8c17c82ef105a 0x130c2ab829f0e62 0x9414446038e86) (w 0x1604146482d8046 0x47a4dec1cb124b 0x180c4de828d0aca 0x1cc426185570dba)) (q (w 0x1d043998743053e 0x73c02d81cd0e6e 0xee41df84aa823f 0x29c28883b98122) (w 0x159c032847d085a 0xa4400a80470086 0x29e12f82690396 0x130e2c288cb0805))) (q (q (w 0x29c0e487eb1075 0x84407280e7035e 0x73413489310506 0x239c18d831f0bce) (w 0x71441d40a78312 0x29c16687eb136e 0xccc1ce88f48aaf 0x13843f946038662)) (q (w 0x17342c246dd89ea 0x81c37189850de6 0x76c03f81cb0c82 0x13401285810dba) (w 0x4241468417085a 0x6cc0c481cd0216 0xa140848043032a 0x155c410818904d2)))) (q (q (q (w 0x20ba053c0a7059a 0x8444cf4557842a 0x24c4177820b0c83 0x8d440b89410312) (w 0x14742d3881a8dbb 0x844105882f8a46 0x232e4db89310646 0xe7c29087e312b9)) (q (w 0x62446548e78a46 0x239e06f88e691eb 0x1fec46cc3eb11b1 0x2094408872506da) (w 0x43c052842d12bb 0x86402380430392 0x239c301820b1076 0xc4418a89a71262))) (q (q (w 0xa2c47a85cd0bce 0x9a417b82f905de 0x29c17182350dba 0x86405740a78312) (w 0x41c40d895d0416 0x17342f3831508fa 0x26dc46589310506 0xb8c134842d0312)) (q (w 0xa2e17a82ef05ee 0x82c4a086411261 0xa2c17a82ef102e 0x25c434f428b8312) (w 0xd5419c8413093e 0xa2c0364641891e 0x267405382690d8a 0x1ada145c0a704d2)))))) (q (q (q (q (q (w 0x11426546b78462 0xa2413586b6808b 0x232a36ec3230506 0x239e17a82ef0bce) (w 0xb8c46585cd12b9 0x239c17a82ef05ee 0x37c087806500e6 0x239c3f581890216)) (q (w 0x1b1414985810312 0xd92465c06d04d2 0x15c414048f588b2 0x25c62be84ca92bb) (w 0x170a4c2c3eb06e5 0x267617983210466 0x2a22fdc5fb0015 0x5840988133010a))) (q (q (w 0x267e10a84b0810b 0x260617a8981051d 0xc2c0e780a71195 0xb34473831e814f) (w 0x29c465c8210bce 0xa2c0c4830b039e 0x205a053c30b039e 0xb2417a820b1142)) (q (w 0xa2e1918321057a 0x934473c0650e45 0x62414585e90fce 0xbd44a0428b8482) (w 0x232a4dec3230642 0x29c0c4828b085e 0x26f4166881a8517 0x27060c489bf8646)))) (q (q (q (w 0x1fac12680650e49 0x29c12089c10bce 0x8dc1dc80aa9383 0x160403f85110396) (w 0x1b414680430ace 0xb241888025035e 0x4244148283050a 0x864105431184d2)) (q (w 0x1b44db82ef0502 0x2bc05680470136 0x1c9418881071076 0x11f440d87eb049a) (w 0x270421689bf0bce 0x734134828b0b06 0x26e05382410312 0x2312053c2ab0611))) (q (q (w 0x6ac14240ad860a 0xffc09481508517 0x1bc4349862f080a 0x104434f86a30e06) (w 0xa3a188c4190672 0xc142e183b98472 0xa4a351c57f0b36 0x8d6134828d046a)) (q (w 0x14e418688870b71 0x203c22c88298ba6 0x208c17382350b02 0xb5c162820b0d46) (w 0x1f441348817056a 0x1de40ae88210136 0x15942d3488782f6 0x8d410548c5851a))))) (q (q (q (q (w 0x27062b2859f137f 0xa044d0821b1189 0xf841d048c584d2 0x112c223847908d6) (w 0xc242a382b10b52 0x8d443281c9008e 0xf86134828d0526 0x151e2aa88970b71)) (q (w 0x149426e853908b2 0x15942c085a7101e 0x16bc17385d307c2 0x1de43f388170fa2) (w 0x169c180861e912f 0x15fc2cd86a3051a 0xa0441d88971046 0x205c0bd88870506))) (q (q (w 0x208404d82690fce 0x156433d83708603 0x174c30fc3eb0a72 0x203c1aa84e30832) (w 0x25ec2bf85811046 0x13439180730ff2 0x42c087806501be 0x9a43f381cd0602)) (q (w 0x239a180c09b0fa2 0x1f443f383010492 0x123c25c43018136 0xa3411a80a68cf7) (w 0x1941268714814f 0xc0415287c5110f 0x18042c248978136 0x14942aa841b0dc2)))) (q (q (q (w 0x14e42e784470b4a 0x3043e5812109c2 0x8d42b285690b02 0x5ec3e782c50416) (w 0xa0c14282170306 0x15a4060460184d2 0xb7c15582af051a 0xa1410b81830c02)) (q (w 0x2362157c2690506 0x16043e584590b9e 0x1f1c036829305c6 0xabc00c80730086) (w 0x9a40868285004a 0x1da43e280650e2a 0x173c2c242af82f6 0x103434f87030dd6))) (q (q (w 0x106c02583510c03 0x1f2c11d84e108b2 0x8d40e2858100da 0x227434a48d9854a) (w 0x14e420d84030aaa 0x169c3e5843f0a4a 0x173c2b285810b52 0x236447b83e109e2)) (q (w 0xa943b487cf0f8a 0x40c41d87d30b5e 0x5ec3e282af0186 0x225c180809b054a) (w 0xf864a68284855f 0xa0410d88830fa5 0xa340568269135a 0x1bba44bc7cf0afe))))))) (q (q (q (q (q (q (w 0x225c3ea43998732 0x26c18082a5055e 0x246c28884ae855f 0x1da422c885b066a) (w 0x1f3c13f88f70606 0x1f1c3e583550186 0x225e37685848a23 0x227634a86ff0b9e)) (q (w 0x14442d4843f1072 0x1f4c3e384250186 0x159c2bf85810faa 0x25ec03684f50aca) (w 0x20ec03980430f8e 0xabc085810f01be 0xa943e2826900ca 0xabe04d81cd0602))) (q (q (w 0xc06385890d0829 0x20a220ac95106dd 0xaba288c45905ce 0xb8c03642af9142) (w 0x16e4473c1b311b3 0x93429c81db129b 0x1bc433587070c86 0x106c2c286ef0dee)) (q (w 0x29c2c087cb09c2 0x17341428283032a 0x1da422c85af04d2 0x254605382828c87) (w 0x4340bd804d0c85 0x1f1403287150216 0x93429c85548c87 0x16ac37885250dbe)))) (q (q (q (w 0x16143e982b10dde 0x1f2c23d80a70612 0x724087884509e2 0xa3414982350086) (w 0x106c2d782690b9a 0xe04258850c92f7 0x1f1c2d5806904fe 0xfac2928335087e)) (q (w 0x1554202840307c6 0x1a54126853910c6 0x1bb437886ff0dbe 0x13842c287d30dde) (w 0x15942b385810f96 0x30c2e681cd12f6 0x190c41d87d10836 0x1f143e880650e2a))) (q (q (w 0x42c0bd89508a1b 0x17643e9464384d2 0x2082286c50d0faa 0x14424a8c8230bb2) (w 0x1604141880f056a 0x57413485af0c86 0x2544085817b0ef2 0x14e426e854692f7)) (q (w 0xac441085ab0a4a 0x1de4053830908b2 0x43c422880f08f6 0x8d417180430392) (w 0x9a42e6828d0526 0x1c8c124897b1076 0x16bc28687e700ca 0x1c0429289988a8f))))) (q (q (q (q (w 0x137415a85b90b56 0x11642e685110a72 0x11ec3bc882105ce 0x3943ae816f02f6) (w 0x194391824912f6 0x203c2b2850d0fce 0x187a26ec5470b02 0x1fe420c84e306aa)) (q (w 0x1374087804d00e6 0x17342a38581101e 0x1c8c124897b01be 0x254428687e700ca) (w 0xabc04d850d054a 0x1f14443897c80e7 0x25dc2dc42498136 0x1c943fd853900be))) (q (q (w 0x654281881106da 0x29c4d08281035e 0x10c0e4824b108a 0x163c268883b00ca) (w 0xa3417182690526 0x7342bd864301ce 0xccc499860280cb 0x209226ec7e30662)) (q (w 0xa3412484dd00ca 0x177413485cd0136 0x1cc2bd82af0bc6 0x1ce1aa87ca80cb) (w 0xa3a124c66b0cd1 0x8dc0ad42af85c6 0x5ec11bc30300da 0x113c22c876909bb)))) (q (q (q (w 0x1436117806c8a07 0x1f2c1aa85030c01 0xa0c47b82350b02 0x13d43e78269082e) (w 0x19421787d110fa 0x1cc20645478136 0x140e11a85030b02 0x151e04d85470fa5)) (q (w 0x19421785cf0fa1 0xfac2ad46018136 0x2440578715049a 0x11f4292852d04ba) (w 0x82c2cf85a90b56 0x10fc47b82810352 0x1a7c20185730a06 0x1bfc38186df0d2a))) (q (q (w 0x1bbc37686eb0de2 0x105c0e686010b0a 0x21f427a87cf04d2 0x26c216842f0fa2) (w 0x39c07281050186 0x1f4c0328547020e 0x2b414640918136 0xa04441821b0a07)) (q (w 0x9a42ec86a311ee 0x123c25d45478afe 0x1f4a301c3550c03 0x1f3c04887d50a8e) (w 0x217408440918136 0x76c206804d08b2 0x1c0c371863b0d4a 0x26e25e86c90d9e)))))) (q (q (q (q (q (w 0xc0c3bc81630a21 0x26c0d9806d0c77 0xd54271824b0a72 0x23dc11a8581101e) (w 0xa0c3ae8195056a 0x9a420b88c1050a 0x208440b85471046 0x26e21780fb1092)) (q (w 0x1604036863b101d 0xad447b8235038a 0x164c2d344e3902e 0x155441885250c77) (w 0x1c0c37886db0e0e 0x14e425e86c90d9a 0x6cc0e4880f06aa 0x9a4146829305c6))) (q (q (w 0x1a6441c46438ba6 0x14e42aa86e10dc6 0x169c407843f0a4a 0x190c2b285810b52) (w 0x164c2d546438ba6 0x155441885250cd3 0x1c0c37886db0e0e 0x14e425e86c90d9a)) (q (w 0x6cc0e4880f06aa 0x9a4146829305c6 0x24ec036469f8ba6 0x12f425b81b30aba) (w 0x1b8c38187090d92 0x14e42aa86e10db6 0x16ac407852506aa 0x11d434f85650b02)))) (q (q (q (w 0x174c27984e30c86 0x39441d875d0496 0x151c411809b0186 0x21243f388171042) (w 0x29a04dc42f01f6 0x9a414182351212 0x140e2bf850289c7 0x19404882a50135)) (q (w 0x62c126870c80cb 0x9042f389bd0123 0xaa439987450e82 0x128a04dc065023e) (w 0x128e04d87d10af6 0x190e29c835512fd 0x1a7e13486a311ed 0x1c92351c5e91141))) (q (q (w 0x93439146c9849a 0x1b36120831b0316 0x29602180470149 0x1f3c2bd823512e5) (w 0x1b7e05e85748d9f 0x1f2c0e484930032 0x3c40d782b10c86 0x1f143b489a10612)) (q (w 0xf8c4d446e18b5e 0x20434a80af0dfe 0x6a4052891b0ae6 0xbfc0be820b0432) (w 0x1f1c12687150dc2 0xa0425184170856 0x138c06186cf131e 0x75c12081cd0b5e))))) (q (q (q (q (w 0x1ccc08f81d103b2 0xa4c14687cf00ca 0x1f442bd823504d2 0x1f3c4b940818136) (w 0x180c0e487ca8947 0x1bfc3a886cb0c46 0x246c2b9869512ae 0x128c14081a90f92)) (q (w 0x10ac061867f0f8e 0x1da42c683e1082e 0x1f5443a85dd0a06 0x15ec14982350102) (w 0x1ccc3e287cf0fa2 0x47c0e881d903ae 0x206134809b00ca 0x1164049815d1195))) (q (q (w 0xa0410c82830186 0xb8c120826901e2 0xbbc10582f70ef2 0x1d0c40b86cd05ea) (w 0x24e1fa8823131a 0x6bc10d85ad0d91 0x3ac00981cb09ee 0xc8c0c2818b08ee)) (q (w 0x26dc4c782830502 0x15ec351858b046a 0x20404985e91346 0x47c12081cd04d2) (w 0xc82040c09b00ca 0x202049c17f05e2 0x8d447b409b8496 0x1d0c2bd87450e82)))) (q (q (q (w 0x2041518065054a 0x12f442085b8823f 0x6ba0e8c3550a72 0x74439e84f7118a) (w 0x16bc17384590ba6 0x15ec2c584d10616 0x75e3958931131e 0x86c25383bb0a65)) (q (w 0x75c3a388831112 0x24c42bd858b0e82 0x21240e689170e8a 0x9a408f857b0b1a) (w 0x20415282a30e86 0x16400541d780ca 0x6cc0ed83570be2 0xe341b586850dd2))) (q (q (w 0x149c2a7845108aa 0x164c25085b70b6a 0x18f433c87050d8e 0x2f437f86bb0aea) (w 0x6434a869b0162 0xce40e484bf080a 0x82c0d4873b0a1e 0xa3414982e305fe)) (q (w 0x75c43985d3046a 0x24c414181950186 0x10ac424811f131e 0x162c2c684d1082e) (w 0x1cfc39a8737039a 0x1d0c2bd872d0e82 0xa8c0328269054a 0x104202cc09b0102))))))))) (q (q (q (q (q (q (q (q (w 0x178c3a2409b8832 0x194152874300b2 0x23d202cc0810546 0x143419040658b9e) (w 0xb04105808185ea 0x1eb42f3811f85a2 0xa7c3dd82a51192 0x16414f87bf00b2)) (q (w 0xb44160820a83af 0x1efa125c7bf03b3 0x18ec2db44bf8bce 0x1bbc3df86f10e0e) (w 0x116410a841b0b0a 0x1d9c10584f10b9e 0xbdc17782f50f82 0xc8c18f82e305f2))) (q (q (w 0x1eec15288c90f5a 0x75e0eb8059053e 0x75a286c4930961 0xa7c15287ad097e) (w 0x76441041d780b2 0x7641198958897f 0x84c13782e08a1f 0x20440b84be8be3)) (q (w 0xa5c3e88189097f 0x188e0eb80590f7a 0x18bc099808311e5 0xde231dc1610c52) (w 0x65c19a880509f2 0x18fc34b81db080e 0x28c1f480a88c7f 0x5440aa812b012e)))) (q (q (q (w 0x584307862f0c76 0x134419a83788147 0x4ae34b863f080e 0x21c054853f0459) (w 0x5840988133028a 0x168e2ca85a2828b 0x201419f833d11e1 0x205419a837909f2)) (q (w 0x20121bcc78f0fca 0x134427484c70926 0x1a5437f863d03b6 0x9e42d18379080e) (w 0x1ab405180f7028a 0x4ac37886290c9e 0xfbc0d9848b07ba 0x1fc149812506be))) (q (q (w 0x4c05882710786 0x111c076875d0742 0x16b421f844d0896 0x1f943f38815039a) (w 0x116417182410f1e 0x85410682f70ef2 0xbbc10582590e46 0xc8c40b8081063e)) (q (w 0x42c06189b90c46 0x1f440c4810f009a 0x75c02c87bd052e 0x201203fc1d71042) (w 0xcd419c880f0a1a 0x19e41b8837306aa 0x35c41c86950dfe 0x16b421f844d0eba))))) (q (q (q (q (w 0x13cc02f83eb1042 0x1c8c03f8417108e 0x1adc1058259042a 0x188c191831f05de) (w 0x1f440c48081102e 0x75c02c87bd052e 0x26d40ec85f080ff 0xbe418f83210522)) (q (w 0x205c040807f1046 0x1ef414b87d10312 0x1f444ca81d700b2 0x75c02c87bd052e) (w 0xbbc2ab820a80ff 0x12fc40b8323063e 0x62403f85650102 0x1643de82970fa2))) (q (q (w 0xd54206407f83ae 0x1f444ca807e8147 0x75c02c87bd052e 0x4ae14b87d280ff) (w 0x1efa0a2c90f00fd 0x19ac31841d780b2 0x5142f181d683b7 0x178c2f4812b00fe)) (q (w 0x1ef203fc07f028a 0x1d0a095c7310552 0x4ac0a2c29f053a 0x62c12687128257) (w 0x16415187ad00b6 0xc8c17a824a83af 0x16c12087bb0642 0x1cc415187ad0bd2)))) (q (q (q (w 0x75c02c807f0256 0x16e02c807f0e62 0xa5c3998091039d 0x16c14e80590256) (w 0x7643a2409180fe 0x244190832305ea 0x17a40e782410e82 0x16409582970e66)) (q (w 0x16602d807f053a 0xd041c688fb0cdd 0x15bc28e85a680b7 0xb3418f82830dba) (w 0x2462e7882480ff 0x73e2e385650b91 0x75e3fd8339100d 0xae0158219035d))) (q (q (w 0xd9a04ec3df0139 0x147c2a4424b865e 0x9e61998494849b 0xfea1b1c32f06c5) (w 0xcb41a743678662 0xd2e196834a869f 0x152a1a6c32d0699 0x147429943798a3e)) (q (w 0x125628e853487f7 0x24ba25fc57b0519 0x147c4d944e9865a 0x143628a852a89e7) (w 0x99a0dbc18f036d 0xc9c1a042678322 0xd76194835c8683 0x12420cec18d0339)))))) (q (q (q (q (q (w 0x1ac46d44918a32 0x14ce26b86028a57 0x213a29ac2d71315 0x16044964549908e) (w 0x155e22a88a28a97 0x74218cc3190a1d 0x136c32141d189b6 0x168e11a89088a1f)) (q (w 0x2a2e3c4db0c3d 0x17bc00545c98bee 0x2e2fa800a8bdf 0x2da2f8c611016d) (w 0x19140fe40b78c26 0x17d6326822c83fb 0x99a116c6510459 0x195413345f78ca6))) (q (q (w 0x180e340838c84cf 0xe32307c6830719 0x1a241c646118d0e 0xebe34583ae871b) (w 0xf4a309c68d07a5 0x1aac21c43d38d1e 0x187e35f84908873 0x158a248c6bd0921)) (q (w 0x1bf42cc45638dce 0x188e381862c8b33 0x17d22f8c7030be1 0x1c0c30945f58e06) (w 0x10e638184388c27 0xeba2b1c6ff0ac5 0x1aec1e943af8dc6 0x18a6335862a87a7)))) (q (q (q (w 0x8b205bc66b016d 0x1be4301422d8cd6 0x17be37d85ee8c07 0x17da0fec6fb03f9) (w 0x1bec30745f78df6 0x18ae37486368c1f 0x182a316c6e90ce9 0x1b64338460b8db2)) (q (w 0x2e36c800a8c63 0x1722306c6b90c19 0x1ae430845c98d72 0x185e33086168c23) (w 0x6231bc7e30031 0xcc400c4397872e 0xcb619680188663 0x6231dc7850031))) (q (q (w 0xcbc00c4325864a 0xcce1998018865f 0x621c8c3910031 0x1e6c00c439d873a) (w 0x18fe3ee80188c7b 0x62321c7d90031 0x1fac00c46458f8a 0x193e3f780188c9b)) (q (w 0x62328c7370031 0x1c6400c46538f62 0x5e00b83a08033 0xe82008c0110741) (w 0x64c30f4015802a 0x12460c984908743 0xc622a5c54b00d9 0x176c4c44319861e))))) (q (q (q (q (w 0x190626b86408c3f 0xa141f08025035d 0x5400b88b68cab 0x132a330c8170022) (w 0x19be0e0866b8b02 0x19c629c894d0cf5 0x19d61fd821f0b51 0x1a060d2826d0509)) (q (w 0x227a341c0ad1151 0x127c28a820f0756 0xd543db4685893a 0xa6c3df46878f66) (w 0x115c22986108d13 0x1a3629c87b68d17 0x1a3e40483390ff9 0x1a5613481a30509))) (q (q (w 0x202234bc4e50f69 0x13bc3f8469b89ca 0x139440346ab89ca 0x23440df83308d5b) (w 0x19d633a85a48663 0x17c613281130be1 0x2640a8890b02a9 0xe642ad46b982aa)) (q (w 0xe6627783eb0b0a 0x76418c82fd0641 0x94c12c865a85fb 0xc8212cc323063e) (w 0x764129831985ea 0xbf418f425384b2 0x9ac016828085fb 0x8c410582018402)))) (q (q (q (w 0x1fc191831f0a6a 0xeec10d83fa8d77 0x15ac2d385a90502 0x21b420246bd8aca) (w 0x16a410a88b28d7f 0x166c2e246c78b5a 0x1aee16686ba8d93 0xa0c016821b035d)) (q (w 0x16b42d4856f0502 0x9ac10082828d9b 0x184436b850c8403 0x1b6606184048d9f) (w 0x1b7617b82f90ef9 0x1912370c3bb0b51 0x1b8e0088015002e 0x207c00880150c9d))) (q (q (w 0x22403780ae8dcf 0x2262ed86c880df 0x1ba62478539096d 0x1e22377c2e90b6d) (w 0x1bc60c68193093a 0xffa37cc5390aa5 0x89c2dc46fb864e 0x176c4414225844a)) (q (w 0x1a463018690844f 0x12ea37ec3070d91 0xb2c3af46ff807e 0xb344d34701859a) (w 0x1bfe01e86fe8e07 0x1282382c2cd1261 0x217a383c3a9075a 0x126a172c2e50b2e))))))) (q (q (q (q (q (q (w 0x123c37f470d875a 0x1cde29285a48e33 0x4400b80150c7d 0x1e6e48f86f48f0b) (w 0x1b8a3d8c2e30b6d 0xe8c48346e38f9e 0x145428c849a8f8b 0x1f7645d86f28fb3)) (q (w 0xc723f1c2010415 0x2944a547e785ea 0x1f8a015c02b015e 0xbfc10540a591ee) (w 0xb640d789308fc7 0x263c0d747eb9226 0x29c4d087ef9262 0x5c373483b897e))) (q (q (w 0x14dc2dc46e7903e 0x1f6641387d8908f 0x24c2427c5d71105 0x4dc07548738436) (w 0x22d41a7837c826f 0x9e6290827890eb 0x213a443c23d0499 0x1a7c3f746e18dc2)) (q (w 0x16ee18185ba9147 0x228c439c8730b4d 0x228e2eb859b0d3e 0x1f5a459c1950509) (w 0x22d6194832706d6 0x1002462c1b9051d 0x2302200c33f01a2 0x13642c248cb81ca)))) (q (q (q (w 0xb8c38d84b891a3 0x13642d985b90aba 0x23342c087a10a72 0x1e9a38dc6eb107a) (w 0x1ea238dc71b0af6 0xfbc24548db8bc6 0x1632231c46311e3 0x15ec3d488f38bc6)) (q (w 0x235a47dc42d11eb 0xb343d449078bba 0x10b403c810e9213 0x130e20d84c280f3) (w 0x10fc226874d01ae 0x85427285cf0b5a 0x76410587ab0646 0x1e5417a82ef05f2))) (q (q (w 0x1e9c3cf87a50d76 0x1a431e46bb91f6 0x444085810f01be 0x44614d879504d2) (w 0x8c4485c53504bd 0x492489c2cd0646 0x15b42b784ad09f2 0x14bc10885a70aca)) (q (w 0xbbc0ec820b0646 0x1aec03c891305ea 0x1e9408887970bce 0x1e647d87a7085a) (w 0x178417982c912e9 0x1e603c87a8824b 0xc7a03fc5e700fd 0x4443cb85e7023e))))) (q (q (q (q (w 0x10b43d280790f52 0xe0203cc8fb0f4e 0x16ac24084a9094e 0x21ec26141118b52) (w 0x2194088843f08f2 0x24c431e82010562 0x40c06f80e70612 0x8d414880a70186)) (q (w 0x1e5413487a509c6 0x1e9c2e885af0f52 0x1e5c216817b11ea 0x1c6c46841118312) (w 0x16043d084590836 0x23d43d385d10222 0x5ec3b281890f2e 0x1a7c4394111885a))) (q (q (w 0x1eac2ec86830b36 0x1e5413487a90222 0x1e5c47a87a70536 0x1e9421680790312) (w 0x1a0c10d888280f3 0x44649882690bb2 0x1754212824f0731 0x86c0d789870f4e)) (q (w 0xc2414841af8a4a 0x9a42b2859f046a 0x6be0d785a6894f 0x109412785250731) (w 0x178c23d87a70b56 0x44425381af0b9a 0xa0c4988949020a 0x1c440bd82690f4a)))) (q (q (q (w 0x4460c48797030e 0x14e43d085810469 0xc3433389430ab2 0xb9c12783eb09de) (w 0x178c2ec87a70f56 0x5ec3b2815d0b9a 0x6243cb81870e22 0x1e9408888f7056a)) (q (w 0x116438d8584835f 0x1e842e8842509be 0x8d42bd85810f4e 0x23dc0d7869f0f56) (w 0x6243b287970222 0x1612088c7a502f6 0x160438d87a109be 0xd9c2ba41af8ba2))) (q (q (w 0x80422384a50733 0x24c42d385a901be 0xa4405384e30612 0x129c13487a5046a) (w 0x15ec0d787a68403 0x7240e887a0835f 0x252406f85cd0c7a 0x29c27182010366)) (q (w 0x1e9420c81af0526 0xb9c0a0830b04d2 0x130a053c7ab08b2 0x137c2d58201887e) (w 0x1e84498821b0ba2 0x160447b820b0f4e 0xc0c17f85650af6 0x9a43d2806d0526)))))) (q (q (q (q (q (w 0x56c0d487e2894b 0x1034300844f0f3e 0x1614375882b119a 0xd543d385d109be) (w 0x43c3d08931085e 0x10c0e4804711ee 0x18f425281b3038a 0x1e9406180df01ce)) (q (w 0x8da023c1110832 0xa0c0d788f7089e 0x29c3b280470b46 0x10643d582690f4a) (w 0x11e03c879d0222 0x26f404082591215 0x29e3d285e7059a 0x29c3cb8547008d))) (q (q (w 0x1e43ce81110f4a 0x10bc2bd88f2808f 0x44610a825e814f 0x113418f85ad05ea) (w 0x179c12988e505a6 0xbf20adc7a50312 0x16b20d7c2f90afe 0x2040ec83230222)) (q (w 0x802040c7a504a6 0x20427781118b9e 0x1d340d787ab01ae 0x1e5c0c485e702b6) (w 0x1e5405387a70536 0x1e43ce87a5008e 0x1e61718978808f 0x1612023c0470f51)))) (q (q (q (w 0xd542e34081884a 0x116021804482b7 0x1e7a0e2c5df11ad 0x176c0d7420189ca) (w 0x97e2ed895884b3 0x1a4a17ec5e50b19 0x26744da44a591c6 0x14e43d544a9859e)) (q (w 0x17ac33683408a8f 0x14fc2cb889e8adb 0x10342dc85b70796 0x26a2e3c82b107a) (w 0x9ec24f409b9056 0x177e4368827080a 0x124c25546018d42 0x8f41dc466789ee))) (q (q (w 0x175c34f85a88773 0x3cc2fd466d8b36 0x1aee1c6841101de 0x14f41a985570c25) (w 0x219c25b453d9056 0x15dc364440f881e 0x17141dc891c8aaf 0x22f2309c0ad039e)) (q (w 0x123c26b871b8672 0x17406781008fc7 0x62c0c287110e9a 0x21ce023872f02ba) (w 0x1d9431084590135 0x26aa04dc17f10e6 0x1e8427b879f0672 0x167c10d89be8c43))))) (q (q (q (q (w 0x24c42d485ad0aca 0x3c422c813490e7 0x11dc43987a890f7 0x1ada44fc9090f4a) (w 0xc7c4de88d185de 0x242449887a5113e 0x235e2f387a8913f 0x10fc43d489f913e)) (q (w 0x1d9410d87a90b5a 0xbd417b82ef0416 0x30c49888d70f4a 0x1cbc2148909134e) (w 0x227c35187a7008e 0x72a214c3f50f56 0x3ac009806d045e 0xc7c18e8581030a))) (q (q (w 0x269c4a48429051a 0x235c484804704d2 0x1a8e46889308853 0xc8a43dc67706e1) (w 0x4d404d843f0d8e 0x764215879d01e2 0x15ec06987a511e6 0xbd415087a70bd2)) (q (w 0xbdc3b282f90f56 0x11c39784290f2a 0x15ec3d488f3082e 0x10a43ca82a10f4e) (w 0x1eac22c80470e5e 0x26e17b876505f2 0x104a353c6a70809 0x20ac4a7836f01fe)))) (q (q (q (w 0x227e20286930d32 0x15bc25e85c50a8d 0x113c03682910366 0x234641588cd081a) (w 0x21ea0c5c18b04a5 0x1884129c35511a2 0x62c388805d07d6 0x10ac2c5879d09a2)) (q (w 0x26c3d488f3082e 0x1e9c2f4857b01a6 0x1e9421487950542 0x1d3204dc0470e5e) (w 0x10144cd80cf05b2 0xdcc3d4867910da 0x13dc3cf83eb0672 0x17420b84c509a2))) (q (q (w 0x15ec2c6842b0f3a 0xa9c3d382990f2a 0x11c397809b0f2e 0xc1c2a384bc8853) (w 0x3c414987650366 0x19dc41588cd0826 0x9a41f5825306e2 0x17420b84c509a2)) (q (w 0x1e7421487a106aa 0x1e542bd858d0856 0x1e5c15387a70532 0x94e023872f0136) (w 0x3f447e81950c81 0xd5419c889f0186 0x184c06183e08853 0x9a421f846902be)))))))) (q (q (q (q (q (q (w 0xb5616a893c8a8f 0x1e942a3866d0f51 0x15ec2c6842b0f3a 0xa9c3d382990f2a) (w 0x11c397809b0f2e 0xa3c17188308a8f 0x143c25b81b30aba 0x1c2c2a387ab0a72)) (q (w 0x104c352890d1176 0x10ac3ce835504d2 0x13442bd858d082e 0x1e9c14c8795098a) (w 0x1cbc04d8797054e 0xb540754547808e 0x168c009800d0416 0xa4c3b281cb05fe))) (q (q (w 0x151c07884bf046a 0x1e9425a84290f3e 0x105c26284d104d2 0x15ec2c6842b0f3a) (w 0xa9c3d382990f2a 0x11c397809b0f2e 0x16dc2ca85c685ab 0xdbc1b9840b07ce)) (q (w 0x20f44a7820d0ba6 0x1a4c34c820b0f56 0x101417182ff060e 0x3fc25f82350eca) (w 0x1dfc3d280f101fa 0x105c26887a30f32 0x1e8427b879f0672 0x10ac3ce84c505aa)))) (q (q (q (w 0x15ec14c87950b1a 0x26c3cb82a70f4e 0xaa07ec0470e5e 0x14d449886cd08e6) (w 0x163421587a511ee 0x13dc12987110af6 0x1e5426282d50f42 0x1e5c15387a70532)) (q (w 0x7fc023872f0136 0x94c388817d0f52 0x20ec45187a88057 0x13dc3d282930056) (w 0x9a426282d50f42 0x1e9c2bd82990f2a 0x1cbc04d8797054e 0x1fac3a6402b808e))) (q (q (w 0x59c22c83110f52 0x1eac10583030eca 0xac3f780ad0556 0x10ac3ce87a505c6) (w 0x13dc3cf857b0b1a 0x1e5426282d50f42 0x1e5c15387a70532 0x3f4023872f0136)) (q (w 0xa643ca82690522 0x1e5c15387a70af6 0xae023872f0136 0xaa07ec24f0ab1) (w 0x1e5c15387a711b6 0xae023872f0136 0x26e18e87e70cb5 0x101207fc07111d1))))) (q (q (q (q (w 0xd7c263425381a6 0x127a16ac57d0a82 0x694144435f89da 0x182c1f58062896b) (w 0x1c00284450d62 0xdba1c2c38b070a 0x77426444ed8f36 0xc9c0cb835e8a8f)) (q (w 0xb4c2d641978656 0x134277836e86bf 0xc9c19481890212 0x1f5c20b86f5123e) (w 0x166c16885a68b47 0x166c46e45c78a5e 0x188634984048c17 0x42a32dc17f063d))) (q (q (w 0x422366c42f0312 0x155a388c17700ee 0x17a42c845578bae 0x5d42434765885e) (w 0x94e19382528f37 0x15dc2e088870b89 0x1fae02c87988f3b 0xd8424981c312e1)) (q (w 0x1f763ee84b68387 0x1fbe2f38189090d 0x229a41dc493095d 0x13b42c2487b8bce) (w 0x119a276c3270652 0x1064490488782f6 0x234627f858e913f 0xc9232ac07d0ca9)))) (q (q (q (w 0x1ada46bc06700e2 0x7e4149806d04de 0x1f7c3cc81c103ee 0x236e3f084df09ea) (w 0x235c340c0df0d01 0xa9414d87990f5e 0x238e138829291bb 0x1f7c3cc81c111ae)) (q (w 0x188227ac4df09ea 0x12ca310c0c3064e 0x6941408503043e 0x16402387af04d2) (w 0x11643f687e10536 0x1f0c310882b081a 0x43442281890ed6 0x42a310c329021e))) (q (q (w 0x237431048e98db2 0x23d619386d891bb 0x23743e1818911d1 0x237619386ed10da) (w 0x13d4474c5810fbd 0x11c03e87d709be 0x188446e858500b2 0x23760e081f68c43)) (q (w 0x1fb43f48189035d 0x1f842ea85cf0f86 0x1a408748fb8b9a 0x23ec20d86209213) (w 0x188444c87e48c43 0x242e05387e88c43 0x13443686d90219 0xc9c04084ed0dda)))))) (q (q (q (q (q (w 0xa943e14425884a 0x1014061810b0312 0x106c2c286ed10da 0xc9c283879911f6) (w 0x242c3f2862109a2 0x134447d84248db3 0x1b6431087d70fca 0x23ec2c244259216)) (q (w 0x1f84056854a8c43 0x1ebc1fa87c28db3 0x3e2489c29f054a 0x1faa30dc45b0c36) (w 0xe1c30d491789f6 0x261c58009000e 0x124c36c81a1095d 0xe1c4898798870f))) (q (q (w 0x86c2574387922e 0x1f9427b86670db2 0x10921c3c493070e 0x30c084438b885e) (w 0x13d627a88da8c37 0x4243b581770e2d 0x22d4061845907d6 0x20ac48f8405081a)) (q (w 0x1bac37a804d10da 0x23ec2c284ed0dda 0xca421687d709ea 0x16042128417064e) (w 0xe2c3f283870fda 0x10140c3861a82ef 0x1bb402f886d0e2e 0x17e193808109da)))) (q (q (q (w 0x173c02f804d09d9 0x13ec27c87990fae 0xe2c3f2817709a2 0x109420b83870fda) (w 0x14e43ee808080bf 0x137c19583290b9e 0x18c306863882ef 0x74c05081b7070f)) (q (w 0x1eba050c007000a 0xa6c02382b5096a 0x52c0a1830d00b2 0xca4209840d0012) (w 0x2647d841701f6 0x28400485a30f85 0x12dc45a80c30456 0x233448f84050976))) (q (q (w 0x1bd4124886d1056 0x13b437b86ed0dd6 0xca40bb88fb0102 0x105c07d832b064e) (w 0x1b2004c4df06d2 0xa6c3e140478f62 0x2421687d68143 0x17e02f87df084a)) (q (w 0x109402f842f0fc9 0x52e2eb858c80bf 0x5de24d843f0e6d 0x1b20e9c2770ac5) (w 0x13943ed438b85f2 0x109648587e500be 0x13b22d1c07d0fd5 0x1342d187d7083e))))) (q (q (q (q (w 0x1f0c0c488fb021e 0x109448587e50536 0x22d406b83848b47 0x1bec202819706de) (w 0x1bd44368827123e 0x3ec19383290dda 0x10b43eb84eb082e 0x1f6c48587e50b46)) (q (w 0x1f5c275862100be 0x1f942d18417085a 0xe1602f87db1216 0x168e48588fb0fc9) (w 0x209c47a88b3093d 0x1f6c195832710da 0xe143d7826900be 0xe160e0829280bf))) (q (q (w 0x242c3f2805f112d 0x106c3f2405f8b46 0x109402f45a39216 0xbc086405f8b46) (w 0x23a427a4425804e 0x82a27ac4d109be 0xa4c036826f047a 0x18363f081c10342)) (q (w 0x183413888d703ed 0x1e640e084c90526 0x1836249858100b2 0x186e26483db06c5) (w 0x42400483770fad 0x242c3f2805f0216 0x69406f82848013 0x188603e810e86ef)))) (q (q (q (w 0x1b660c48667885a 0xa6c27a87c30fae 0x242c3f285a30b0a 0x21b437684f591f6) (w 0x168c19380c3080a 0xddc3d7890b0fca 0x1c5e02c879904e2 0x243eec1890141)) (q (w 0x9c41bb87af0e2e 0x1e6448587e5064a 0x2630687df00b2 0x1bac1bbc8fb0101) (w 0x137c0d984bb119a 0xd1c01887d703ee 0x17c1958329004e 0x1643cc890b0fca))) (q (w 0x282306c60d0fbe 0x69435b87af05de 0x19c03681f703f2 0x1e643068009037e) (w 0x242c3f287e100b2 0x13 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,127558718005315),(5,14794586003383372529668),(8,1053962173398220933),(10,1053962173398220935),(11,1053962173398220947),(12,657604719426961424),(21,1376296),(34,9076843046387410083975),(35,14094060140229508939870),(44,41),(45,2150183033198643116711202311913476),(47,13154590787),(48,103669226351078687398985736),(50,572023680109109270),(54,1556646),(55,62871559003799854209179781),(57,1035933472311009344),(60,7748766891393960289271083610914886),(63,1139516820744831124),(64,1693423836756508745),(66,25942836127355921462632720756362311845709443399697),(68,9408979023552426025150),(72,139654889218169),(73,9445786914166779773087),(77,9445786914167585112236),(78,131401304367238),(81,1540287703718494281),(82,76473192193772023891460264),(83,16980582553),(84,17613853160286055090968586459025743899),(86,140203437580460),(91,15975105562108967944211),(126,111225898266481892702822417),(127,7969754636151019479173),(136,995365344758267924),(143,9445872505100829171872),(145,119858781192347),(146,77077654945958849548648596),(149,136351522684969),(154,423388948413464596),(155,8154186043692512592004),(162,136349642825769),(165,1148557009912512728),(173,316951037252255750937244737544),(175,463921344053166100),(185,8191070527389791625358),(187,7221171720673890716718013046562884),(197,1153060608532816017),(203,13134626771565946511401),(206,10773132750418941878276),(215,9445881522748195872928),(219,1324083581899038726),(225,77077581330140232613699719),(226,140204444418241),(231,1153061708313116862),(232,38690312164585299381829670),(233,15385134050507932082197),(234,9445872495206029926560),(235,138553767559237),(236,1139539361538744494),(237,3547423),(254,14499618255385133416482),(256,1026913082138239016),(274,14093889002891697856559),(275,1148557009039663292),(278,130870278536229392593764366),(282,16510263471),(283,122057536045215),(287,1071984270166614182),(292,3547457),(293,126457663250566),(294,131407076245678),(297,1531272256314318873),(300,1148557008905445536),(303,9408979023553499766974),(304,77077581154466859448402056),(307,1819486138784964626),(316,15436906723),(325,1031423832416747653),(326,16510337205),(330,846776247090651269),(342,1531279404549349396),(343,135251876954175),(353,1053946228801650845),(355,1139539361270186141),(362,9408884439714182586569),(370,14093884495993535733819),(376,1053948428495978655),(377,1148546560793501868),(381,13208364209916567396422),(382,1139547611432943809),(384,210562785525782),(392,250092300385911634847986851862),(396,1153027619291521184),(402,80273342496835),(406,108311694327940),(407,109411205955716),(408,116009819324548),(409,124804368744580),(416,11953940561512800755716),(421,112163609419908),(422,125357748953220),(423,125358017388676),(430,12027736546106405347334),(431,9445872506202152771741),(433,113263121064070),(434,576527279736995862),(435,14631461010),(438,139654889455711),(443,13872640660700003901507),(444,139654017433774),(450,135255433822377),(451,89159755044199986152652804),(453,17114341542),(454,15053020595190753755202),(456,112709740839044),(459,113809252466820),(460,9224480046622554079378),(462,120406322233476),(464,1837524729771876418),(471,128452353245149422426816524),(476,135255970693295),(489,129661352860747545828704270),(496,99517749108884),(504,9076870068535266418854),(506,17114341557),(509,130307430383788),(512,12544240884268300181509),(519,272378244514564324466952290326),(522,31435318265738591692029960),(530,118760477499525),(532,54707730724255594604732441),(540,15237560095721850101786),(561,9445705857071746121887),(584,1819510331262394434),(586,138554371571884),(593,864795044452089920),(594,187473041489942),(595,9372085538151772627102),(596,5192928283521803750417711762768029),(602,1031427680908943508),(607,16711663797),(609,576527279736979476),(610,17181909224),(614,1071984270166769830),(622,122057536037017),(625,9372054003608532197524),(628,125357748953253),(630,38690090808156715959738376),(633,139654017376430),(634,13872712735887368675381),(641,140203437498540),(646,1639370194458083372),(647,4685936913867256152086),(648,38387195094810624813957151),(661,1040442026653720711),(665,1612345298226061350),(666,1153060604975915181),(670,124826276771591933368328265),(675,609138438975003871658112262309),(676,6641516983253956198440),(677,128658364154028),(683,1148557009912316094),(689,229256362475570),(694,2028429149014349121198275170451460),(697,102767107283366575902031892),(716,1819523526945357882),(721,10268385347),(733,1108012513872961695),(739,9445881522747860328621),(740,14942159955973048942596),(751,126034354072509867390173237),(757,14351864145614343290884),(758,869298093987987615),(759,14499438098204019703812),(760,124823546369709808344530963),(761,14647012050793696116740),(762,124825649438156246720233486),(763,1769946542883889170),(764,3318039),(765,15089733908562725355524),(766,945855437886095507),(767,27808540622222377347088392),(768,103669226409639227658108981),(769,14352044320389790793794),(770,3547445),(771,227055460089926),(773,1153061709319413917),(775,14499618272979467206722),(776,14942340130748496445506),(777,77380661402828025145737388),(779,3350805),(781,609136625549358429276619456646),(783,77078356106902126760206496),(784,972888031773327513),(785,3383583),(786,2941257),(787,3547417),(788,3547421),(789,3252519),(790,3252551),(792,3285317),(795,129202415255684),(797,80273342496803),(798,756685010740740136),(799,1026900988382969956),(800,3800484191129942917142),(801,900800198816596040),(802,864771401797632064),(803,14610298719827390726178),(804,14905446625006743552034),(805,15089914065743839068194),(806,138548264091780),(807,1143994578694602878),(808,684627416702812184),(809,810728206269186100),(810,68916188124400893555802249),(812,3416373),(813,1153027620231151775),(814,125357747904517),(816,1117012568181407864),(819,110512261300377),(820,1139540462862303355),(821,1044962122311188646),(822,9408979025202498994357),(823,1044962122311188649),(824,945894393597824536537906061406),(826,9445872513899271258316),(829,13208364209916567396390),(830,9445786914166779674781),(831,7084351434311667490839),(832,1031423831812808851),(833,140203437473964),(834,3969674219586581375372662935562599130225475618),(835,1035937877538168884),(836,138550545686593),(837,14942340133497141215263),(838,1035926878865449012),(839,1144039663100477509),(840,12433582936723997425730),(842,99517144924293),(843,1026919679208005684),(845,1144039658134380649),(847,9445881522748195840181),(849,8633945526240131063985),(851,32644834507279763644121108),(853,125357748330601),(854,138553766912105),(859,1053947328648847525),(860,26125523834744210752942738446213621525698821931025),(861,465523892125557326702786892617929470451716),(862,9445872512250003554485),(863,229254080528404),(865,210562785673238),(866,140200686010534),(867,77380587561800835915980974),(868,9445881522749001416894),(870,136902150922388),(871,269902968788186869195566759980),(876,110513871986841),(878,106115690905630),(879,9224480046619869487251),(880,77380661434362020442513596),(881,981897982156210240),(882,227057339220018),(883,1144034165945630846),(884,13208440771110232694854),(887,115457138711704185023717407),(888,1603406818918072355),(892,111225898343045287002300496),(893,186923151458371),(894,9445881522749001416863),(895,13208337187768711176199),(896,106115557138460),(897,139101174407316),(898,139101174407332),(899,13134550210374026240036),(902,107598235323386772811522116),(904,761195758468890769),(908,13208337187768912502791),(909,31435797993684394764959764),(923,1153060609606778989),(946,136904768495769),(950,711649014467035166),(962,8634103167071704154212),(973,9445732885817342550173),(974,77380661420850670529659086),(984,14094172730220193202270),(994,1878051628054618189),(1004,1878059875465732164),(1006,725163660766896181),(1009,3800484191129942917140),(1011,1153027620096835759),(1013,1376323),(1015,9335052421375085519001),(1043,3416421),(1044,314467903286622320447688409120),(1045,3383639),(1046,103366240837765),(1047,17181794492),(1048,14093884496543895527486),(1049,1153061709118554334),(1050,2941269),(1051,1153061709319864540),(1052,186923151335444),(1053,1044962122512498852),(1054,3383679),(1055,17249017920),(1056,3137895),(1057,138549270151198),(1058,118757927362696),(1059,14094388903002306756670),(1060,119305065267224),(1061,1148557007965921468),(1062,1153058408301666473),(1063,1148557009912430780),(1064,2810197),(1065,1116981226327506974),(1066,1153061709319733436),(1067,1148557007965921461),(1068,423386748182626324),(1069,544987236656513044),(1070,1116981228542558238),(1071,115457101795697489711996990),(1072,1148557007965823149),(1073,111225898316024788682407984),(1074,135253286338695),(1075,2941271),(1076,17114120351),(1077,17114218655),(1078,3416405),(1079,8597047495454515265576),(1080,8597047484457519939624),(1081,9445872505102641103029),(1082,70126110225834137407783044),(1083,2793757),(1084,27807802878564067291856908),(1085,1139548159443738805),(1086,977386682523910208),(1087,1144033612632408136),(1088,977367990826237982),(1089,1153061709319864508),(1090,6863004042621361627236),(1091,9371950412021949014169),(1092,140204712886460),(1093,14462382474972792766470),(1094,135802303979668),(1095,8633945523490613739689),(1096,9335178522163913654413),(1097,977366891314610204),(1098,14093889002892302204990),(1100,16712007896),(1101,136903694819497),(1102,1535797300042727512),(1103,186923755470921),(1104,17181909208),(1105,77078356174458872298643624),(1106,846776247359185044),(1107,9445872513898734166197),(1108,17114316978),(1109,12752068743),(1110,106114214781063),(1111,5192928284428055208616731950260389),(1112,9445872513898734067869),(1113,99517748903973),(1114,12101964889459450839107),(1115,1116972980930379896),(1116,2793781),(1117,3481959),(1118,31435797993684394429415444),(1119,1026904286045216792),(1120,139100368904340),(1121,12752117929),(1122,1107989973884592297),(1123,1148557009912512744),(1124,810736453880905780),(1125,139100368904345),(1126,3383655),(1127,2941285),(1128,1121531562649387177),(1129,17114218662),(1130,1144050653451976769),(1132,1359935),(1134,1044962118485704840),(1135,12544812889798481444884),(1136,77077544301523753260679304),(1137,16510140563),(1138,9445872482559699689625),(1139,516135),(1141,3449175),(1142,3137879),(1143,9445881522749001547998),(1144,9445732883617715658912),(1145,139104933036248),(1147,1139539361270243502),(1148,1139539360733315220),(1149,84121297559619),(1150,12148048020),(1151,2793801),(1152,103064763441275221303672900),(1153,9335097462319832735940),(1154,9335097462319832735908),(1155,17114800344),(1156,972888031169290375),(1157,16711360579),(1158,3514711),(1159,17181909145),(1160,128654874362028),(1162,140754200363239),(1164,1153027620096925856),(1165,1026930679088717888),(1167,3514697),(1168,1531279404817907785),(1169,98966515687445),(1170,15503704245),(1171,9445881521099734106305),(1172,8191210155471317229725),(1173,1026930678283411508),(1176,12617949348),(1177,9076816013242425368754),(1178,130869466744369514490789896),(1179,15772049460),(1180,8634116660276118233255),(1183,14610298737421724516418),(1184,1053948428361834670),(1185,3481969),(1186,12101519024299711209542),(1187,1157562008733728868),(1188,103366241173637),(1191,3481929),(1193,9335097462319832473764),(1194,14093889002891697963059),(1195,26598876928343399387545608),(1196,9445881522749001547966),(1197,1040437078246555688),(1198,124807187701924),(1199,267426484283635825973005680660),(1200,102767107283366576170664000),(1201,87971199090697),(1202,7969898756287098986644),(1203,76169411045732989051043988),(1204,98966247776308),(1205,141304291860606),(1206,14093889002893577035807),(1207,13577871061738043801648),(1216,9445840957362442461344),(1217,16510263462),(1218,99135754527523827859202056),(1223,12617949317),(1224,12953370783),(1225,14093889002893577347166),(1227,3137893),(1231,8449626707038779580580),(1232,1144019871287582878),(1233,16711590054),(1234,128655814025388),(1235,12617949332),(1239,3481957),(1240,1144050652847792159),(1242,1053948428361777309),(1243,106115557138606),(1244,118757994471557),(1245,9445881521099733713055),(1248,1139548710138978476)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ec0db83eb070d 0x247c25b84bb116a 0x13b437586f5119a 0x1f5c3ef88fb0102) (w 0xca40e6850709f6 0x3ec1958007000a 0x134448587e50b46 0x432002c7eb0012)) (q (w 0x11643f640078caa 0x216c22784830bb2 0x21143b583270652 0x30c06f832500d2) (w 0xed448587e5000e 0x10b4212834f0762 0x1fa4134805f000a 0x1f943ee810a8013))) (q (q (w 0x243d7842d1216 0x65c27a879880d3 0x1a6443689af0dda 0x1ebc03480c3080a) (w 0x1f942d183270012 0x2600287db1216 0xd3401784e911f9 0x17e02f80050012)) (q (w 0x243eb84eb06ed 0x143ed890b0fca 0x1a42ef86ec80d3 0xcac193805f0f5e) (w 0x1f943eb84eb0b46 0x1400487db1216 0x141508734800b 0x17e0d288fc8013)))) (q (q (q (w 0xde2034c4190ff5 0x9ac14040a18466 0x9444474197834a 0xd362c0828e864b) (w 0x1d421a7c02f069d 0x8ac0db437785b2 0x19ba1c3c4b70976 0x3642fd43b18926)) (q (w 0x5c32844e98196 0x13b63a08011002a 0x87c27ac2ab0415 0x7c22d1c5a90b4a) (w 0xec2306c02d0046 0x15bc4c043b189f6 0x178418f89b50952 0x1e22254c57f05f2))) (q (q (w 0x138426a877f00be 0xb5e16b879089c3 0x1cb232ac0e70515 0x15ec11a47178546) (w 0x2b40cf88a28f33 0x1e343cc88f70502 0xac436f47db84d2 0x82c31d82790dbf)) (q (w 0x1e340cf81bf0382 0x21ca3eec57b04d2 0x179417e832308ee 0x2941088141094e) (w 0x15ec3ed82930fba 0x23dc141898f0502 0x1d8c134878d0f32 0x1e0c2f282f70b4e))))) (q (q (q (q (w 0x18ec06f872d0546 0x1f74052821b0efe 0x263c141857b0526 0x1e343cc88f70502) (w 0x41409b42a384d2 0x179417e832310e6 0xa0c4c7857b0f1a 0x263c075413784d2)) (q (w 0x4c05382690506 0x1e343cc88f70546 0x129c0728716894f 0xa8c00981370f06) (w 0x1f743bf80a50422 0xa0c4c7857b0526 0x1e343cc88f70502 0x29c38b40a584d2))) (q (q (w 0x82c3bf82ef0f06 0xa0405281a9034a 0x9a43c6879911ee 0x84c0f840a5897e) (w 0xa8e17a88c4826f 0x64c0c783550975 0x1c5e2178906894f 0x12e2052c0a50f21)) (q (w 0xce424f47638a72 0xa3a3ccc193031a 0xa141f081e1015a 0x7862bf82690f1a) (w 0xa4a3edc2a70f05 0x37c073863b037e 0x786134857f03c2 0x1e340cf81eb0135)))) (q (q (q (w 0x1e4438285e7059a 0x1f7602c877e8137 0x1e643c3409b8136 0x39c34a47df8f12) (w 0x10b42c0850a8d2b 0x17c0f6810d09c6 0x784134878d050a 0xa9c39680590efe)) (q (w 0x26c3c180a50f1e 0x1bac466876283db 0x1e2c20d87eb8b0a 0x18ec0df82930b02) (w 0x1e4c2e881ed01be 0x1cb43bf81e10d2a 0x26c3c182a700b2 0x9a40c9818f09a2))) (q (q (w 0x1bc204dc0a50f1e 0x1bb42d588270a4a 0x130c3c88585087e 0x1e243c184d50ba2) (w 0x7dc13f81a50d46 0x6fc033806d03f2 0x37c073863b0836 0x2943c7878d0186)) (q (w 0x15fc3c985650136 0x1a0f0c5810f16 0x23342538787085a 0x1e2c27082690dd6) (w 0x1e3c0f0805f0b02 0x1c3c341ed814a 0x1e3c1348417083e 0x1c0c3c846a3814a)))))) (q (q (q (q (q (w 0x16142e8885b8f06 0x17c27081ed0d46 0x1e4c052878f03c2 0x7862c0878b0afe) (w 0x140c10582ef09c5 0x8d43c688fd033e 0x18ea0f6c1e1051a 0x6fc0f680df01ce)) (q (w 0x78613481e10526 0x69410582791265 0xa020f6c78d033e 0xa02270c2690556) (w 0x7b4270820b05ae 0xa3411a878d017a 0x7b613482930382 0x138410582131291))) (q (q (w 0x18ec0d1802303f6 0x8d414681bf03da 0x26c134878d0526 0x64c0c787ea8137) (w 0x173c3c484d50846 0x1cb4052878f034a 0x1e2c2bf879303c2 0x230a04dc09b0b02)) (q (w 0xa044a081ed85ea 0x1f6c134878d0136 0x78439680a50f1e 0x294153878e8137) (w 0x26c42d81e10e5a 0x2960e383f08137 0x1f720f0c5250939 0x11ac085409b8136)))) (q (q (q (w 0x112c1fd85a685af 0x108e0d4895287e3 0xd2a0bcc179063d 0x17742c543b7876e) (w 0x63c3b144e18aee 0xaf40cb418f8326 0x1a8e0338108857b 0xa4c03882710c75)) (q (w 0x16040e086a30212 0x186e30d866e8c77 0x1e2c27f829d0efd 0x1d8e04d8781094e) (w 0x16423ccc8cf0f31 0xd441d847db885e 0x26c15087808fbb 0x216e0c0831e8fd7))) (q (q (w 0x604439c9190649 0xc8a447c78d11ca 0xad4439c18910e6 0x173c3c948978f1a) (w 0x1e0c2e6878d035e 0x62404d87810536 0x26c3c0829b0f06 0x228e14d8782835f)) (q (w 0x22d604d87810312 0x113420180d70e95 0x231604d8781087e 0x16a414d811f0f05) (w 0x1e4404d87810f1a 0x47e39688b50b26 0x1b9408f85e71145 0x26c3c081930322))))) (q (q (q (q (w 0x1e4420d88c50fd6 0x1e0c169888e823f 0x1e0414f829b0efe 0x8841fd47eb8136) (w 0x10b44b243bf877e 0x47e08f878e911f 0x64413e85e7112d 0x1dfc3c18791031a)) (q (w 0x1e04150872d053e 0x18ec3c548978136 0x35c3a5818109b2 0x1dfc39688970186) (w 0xa6c14f82a10f06 0x106c04d87810b0a 0xa840d7872c8c77 0x1bac31d809b0f02))) (q (q (w 0x1e3c3c8811f0cae 0x1dfc3c68872823f 0x1e04150872d053e 0x35c13e41af8136) (w 0x1fac0d7874b056a 0xa843c1872d0bce 0x47c34e86050536 0x1e440c681910f1e)) (q (w 0x1e1a08fc09b0f02 0x29c215872d0ec6 0x35c13e8657119a 0x64415a82d30e96) (w 0xbf404d8781031a 0x1bc20c6c4d10af6 0x1dfc34c8505135e 0x1e04069829d0806)))) (q (q (q (w 0x1cb20d7c4d10136 0x14940d7863b814e 0x6342d485a7087e 0x1f7a0c6c57b0b16) (w 0x63c3c584fd09ee 0x1b943c986cb0d82 0x6442c9859b0ac6 0x162c0c684d10326)) (q (w 0x6363c8811f0af6 0x1e243c38799094d 0x13fc28285090f16 0x63e2bd858b09a2) (w 0x1e0c0c782970efd 0x47c04d8781031a 0x26e3c8811f0bc6 0x18ea0c6c44d0b51))) (q (q (w 0x26c3c8811f083a 0x47e1ea848c8137 0x2920c7c5950ac5 0x1439a40a58b02) (w 0x6461958490800b 0xd3a0c9c32b0741 0x94c00241af876a 0xcae2ed85c684a7)) (q (w 0x19ea0a5c5770295 0x135438c434f89aa 0xed62c085ba8743 0x1ba2063c0c70be1) (w 0x166c37043d589a6 0x129e2ed88ae8923 0x1b3a2ddc4190c81 0x179c0c545c78a2a))))))) (q (q (q (q (q (q (w 0x17c620c850e8317 0x14f20c0c1810951 0x15fc30944a988aa 0x10a626b84288a7b) (w 0x1242152c2a50055 0xe943e244918bae 0x18ee20d81348c27 0x10a21f2c3e50951)) (q (w 0xbc43a4429884e 0x1ac45b44a986fa 0x67c382406b8f4e 0x74e0e984048c83) (w 0xefe2d683bf027d 0x23ba2b6c09b0ad9 0x11343a846578bb2 0x167422488b08d9f))) (q (q (w 0x1b8641a85328893 0x104a374c3f70919 0x10861aa842101de 0x7ca378c57f0df9) (w 0xd5425b46fd8a0a 0x1e12396c48f0e33 0x15fc2ba47359006 0xf425e474b8b36)) (q (w 0x6441ab85390826 0xf941c686110bf6 0xf9604d88cd1056 0x7da01cc039036d) (w 0x3b23b1c067037e 0x116a3bfc013001a 0x104a3c0c60f0d6a 0x173c2aa478386aa)))) (q (q (q (w 0x185406d47858a72 0x6230ac09b0bd6 0x1c8400a8011002e 0x47e08f84868033) (w 0x171a390c44d0b55 0x1e1e2a98559041e 0x4f411d821d09e9 0x4ee0ac81730276)) (q (w 0x5ce2ca84510b65 0x10b402c86210055 0x1bc62ec86f089eb 0x2a23c4c52f0b49) (w 0x26c04240a98136 0x1a1604d8684810b 0x2a2f5c09b0bd5 0x26c2f7400b8136))) (q (q (w 0x17ee04d85fa8bdf 0x17222f9c09b0be5 0x26c32445c98136 0x1ae604d86b88c93) (w 0x191a325c09b0c95 0x26c0fe46478136 0x1aee04d86ba83fb 0x1ffa04dc09b09d1)) (q (w 0x1c7a274c4ff0a0a 0xaa3c5c73d00ee 0x18e40db4297852e 0x1e3605986ff0b92) (w 0x124c0e084fb0991 0x1e461aa83d48f1f 0x167c14981b90415 0x1b2a3c9c5650ade))))) (q (q (q (q (w 0x1cb419c87998bbe 0x19c08747c5891e 0x1c6a07fc0ff116e 0x17ec1c6471b891e) (w 0x10ec1ee84ec8fbf 0xeec2ed825f0d92 0x15fc166822710ae 0x1d4328422785f2)) (q (w 0x1d6280852b03f2 0x960fc802503e5 0x132220fc41f0819 0x14ae2b8856b0a02) (w 0x886110821f027d 0x107a3f5c41d0821 0x64a42bc45506a6 0x64e1aa83570136))) (q (q (w 0xb72439c5ef1115 0x1852102c1ff040a 0x6e448842dd8166 0x172a30ac06d0d06) (w 0xcdc3ef45cb815a 0xe162c083848d07 0xc3e1878315105d 0x133a18ac2fd1035)) (q (w 0xa7c3d2482f8382 0x147429185a69117 0x228e2c0878e912f 0x148428f81eb0a8d) (w 0x132402484c68a8f 0x133a024c5210a3e 0x148428f81c910ca 0x24fc316835c915f)))) (q (q (q (w 0x22c62b589488c5b 0x1eea45ac29f102d 0x1a441f648c58542 0x15640b98455074e) (w 0x144c29c87850822 0x179440d43a78fc2 0x144e02c87a487db 0x225a348c5e5112d)) (q (w 0x1f86103881b136e 0xc3c2bf825f1035 0x176c44b48cf8a3e 0x225e103881b136e) (w 0x148c2d389b71189 0x179c40d851d040e 0x43a46bc81b118b 0x161420b806d03c6))) (q (q (w 0xfac33387f683c7 0x78c379894310c6 0x148c12085a7062e 0x96c00c830f0a3a) (w 0x14e41ca839f0736 0x144c2e784d91036 0x235c3a088cf103e 0x43a0f1c81b0bce)) (q (w 0xc5c3b2842f03de 0x206c0f188170d22 0x10ac3fb41ef8a26 0xc5e26884db0b22) (w 0xd5441c88ff06e1 0x1fdc1f5805d087e 0x1d6c06684170856 0x15ec17e40cd862e)))))) (q (q (q (q (q (w 0x1eec0f784ed019a 0x1a442d287e105a6 0x206c0f188170bca 0x96c00c851d0a46) (w 0x144c1ca839f0736 0x203427e85908033 0x15e418a40cd8032 0xd320f1c019101a)) (q (w 0x1f843dd41ef926e 0x203427f87a5053a 0x78e0f185870032 0x78c263804906c5) (w 0x15e4290839b0a3e 0x332024c019101a 0x12602485e90856 0x1e92066c57d0b85))) (q (q (w 0x13240e081e38552 0x203428f85210b02 0x13b402488170032 0xa761ca839b073e) (w 0x12440b81e503c5 0x78c15081ee83c7 0x64406830f053a 0xe7c2768049102e)) (q (w 0x1612024c3950736 0x173c40f41e389ca 0x147c29185cd019a 0x33600c880d061e) (w 0x7be28e85230b49 0xce41ff843f1036 0x151a14ec7f707da 0x148428e84ad0b02)))) (q (q (q (w 0xa343dd43179006 0xc5c3d2829f0b02 0xc3c0f1858509a2 0x3360668019101a) (w 0x206a0f1c42f05f9 0x205c2bc842f11e6 0x12400c880d019a 0x14842c084c8819b)) (q (w 0x203418bc1c10a3e 0x205c445801907db 0x1cd2024c0490eca 0xe5427b84fd053a) (w 0x64406839f0736 0x33606686ed10da 0x22d214ec0e30211 0x33602487a5019a))) (q (q (w 0x1b212fc57d04bd 0xc3c02480cd03ca 0x64492880c8093 0x12602487bb061e) (w 0x33606f80e70c6d 0x205a187c0590055 0x16ac40d43958836 0xa0c0618403087e)) (q (w 0x13f62bc839489ef 0x12427e84170629 0x1241ca8019101a 0x80c280825c8033) (w 0x972024c019040e 0xc5610380190406 0x81c40188850959 0xe56290851d0412))))) (q (q (q (q (w 0x22bc134829b0f75 0x12427f881706c6 0x16040e08317099e 0x1f3c290839b0a3e) (w 0x20ba024c3150032 0xc56290851f0b02 0xc5e03e842d1089 0x107a27ec2a70e82)) (q (w 0x102c1d345139056 0x16e42ae8719096e 0x90426c85391062 0x12440680190f9e) (w 0xe9e41e88cd1056 0xc2438d84fd0fed 0x1354061819500da 0x1eec1ca82831262))) (q (q (w 0x1f3c10482070536 0x15ac024880d0032 0xa1225bc5af056a 0x1eec072810903d2) (w 0x5c414d875b0e82 0x12dc186815d02de 0x643e78241074e 0x250c37b82490ad6)) (q (w 0xa9c3a041718de6 0x5c646c817083d3 0x16143dd84d50729 0x203400c87cf0536) (w 0x148c27b44b78092 0x206a27bc2b50a3a 0x15fc40f44fd8bb2 0x5c625b86eb02e2)))) (q (q (q (w 0x6425bc29b0f9d 0x1eec0b889828a8f 0x234a0b8c41b0a8e 0xa6c3dd854784d2) (w 0x5c42e8881f0b0f 0x231a0b8c0190f9e 0x10a41ca46918aee 0x1d043fb82990f76)) (q (w 0x643e7842f0856 0x5c440b8049101a 0x10a635f86ca872b 0x5c440b83951131) (w 0xa1407282de82e3 0xe5610482030502 0x81c101817104b9 0x161c3e741718032))) (q (q (w 0x1804206425d8032 0x1eec24783550672 0x268c40187f70832 0x134418785050a12) (w 0x25142a7872c8b0f 0x170422785868c03 0x13f412e88170aee 0x124406851f0a46)) (q (w 0x268c3dd425d82e2 0x13f600c87cf052e 0x178c0f7843f113d 0x1c64365886d1036) (w 0x123c28487f709a2 0x13f429c85051006 0x203412e881f02e2 0x15ac14041ef8092)))))))) (q (q (q (q (q (q (q (w 0xc340b7875a89fb 0xe5427b82d9074e 0x13f4124886d1286 0x1bb437586f305c6) (w 0x161403682930dee 0x1eec3a082690836 0xa9414d82a703d6 0x17440b884d10482)) (q (w 0x643e781ef102e 0x12b20b8c25d103e 0x148428e81e503ba 0x77425941eb82e2) (w 0xd543fb41ef83ca 0x334142425d885a 0x1eec3a081bf04d2 0xa9414d82a703ba))) (q (q (w 0xe560b880190f9e 0x15d41d3c0bd06cd 0x148c2bd826911fa 0x205c0ee8521073e) (w 0x2262259c171072a 0xe5440b817103ca 0x14cc247879883cb 0x1fdc40184d70672)) (q (w 0x79420b843103d6 0x205c0d98049101a 0x12cc3dd8171072a 0x79414c874083cb) (w 0x12cc3dd80190f9e 0x643e7829703cb 0x1eec13483988033 0x14841cf85230032)))) (q (q (q (w 0x7942bd81cb0026 0x205c0248171040e 0x178c2624013872a 0x1262e486388033) (w 0x6440d4171870e 0x1e74234814a8397 0x16940e584ff0736 0x227a0f2c5230a3a)) (q (w 0x10fc39686cb10da 0x16940f2881f0a72 0x2034268851d0a46 0x1fdc282880309fe) (w 0x178c40d81cb0a12 0x16920e5c81b0f4a 0x1640e541e588d2 0x148c2bf89268397))) (q (q (w 0xce435f41eb8a3e 0x7c24f429781a6 0x149c309855a872b 0x148c16c87208733) (w 0x6cc14744698a3a 0x13de1fb84848967 0x148607780f30bf5 0x7a60e581e9102d)) (q (w 0x205c0f488c50f9d 0x7a640d87410396 0x20ca0f5c5e103d5 0x161e28f85230bb2) (w 0x156a18ac3151019 0xbdc190455b874a 0x206c2f387e08c27 0x6cc46c88308d7f))))) (q (q (q (q (w 0x1cd638c84bd0aba 0x10b43fb853904ba 0x11341af474183d2 0x1d04406435f8bce) (w 0x1bac1c288cd107a 0x7a421687f70102 0x72c40b87cf0ba2 0x19c066408184d2)) (q (w 0x1d060f4810b021e 0x6fc06685fd0c6d 0x484146806d0ad2 0x1a543a0817b0612) (w 0xe7c104820708d2 0x16bc040881b03d2 0x1692040c6bf061e 0x1a844368839087e))) (q (q (w 0x205c28e8523083e 0x97418a41218396 0x482103c1e906a2 0x1d6c3bb80d708b2) (w 0x14742f3835f0c26 0x10b43fb81890026 0x12f2090c20703d2 0x48440d42078366)) (q (w 0x173c26141218f76 0x35c08887ee84bb 0xd7c309875b08ce 0x14741cf839b0bce) (w 0x7a40c485af0026 0x1eec14d87cf0242 0xc3c04081cb102e 0x79432b40139036)))) (q (q (q (w 0x147428f85230bb2 0x161a040c57f1036 0x14742d281e905ae 0xa22088c5d90a46) (w 0x44408682df03be 0xa4c0c181bf019a 0x7a410482030e82 0xc3c040857f04d2)) (q (w 0x207c44b8013103e 0x12dc3dd40818026 0x7ac0e588170102 0x205a009c013103e) (w 0x20600981cb09e2 0x4c0e584d9102d 0x134404087a507da 0x157425c40138026))) (q (q (w 0xa72040c5391326 0x9c1a540cd80e2 0x180c3578444804f 0xf3c1e385588223) (w 0x72e01f82dc8243 0x11120efc4650de1 0xd6c20941e58712 0x204a0f4c5210bf6)) (q (w 0x7ae3ab88110c16 0x80e19e870d07fd 0x1d42104c2cd06ed 0x1f5214ec76107ea) (w 0xa3216bc76903be 0x1f4c3bd858105ee 0xb407542df9022 0xb5a016c7030e0a)))))) (q (q (q (q (q (w 0xefa18ac45508ae 0xd2e0c285e7089a 0x1e1a1afc2a90055 0x26443bd43778b9e) (w 0xe6e2cc86e48713 0xe7e3b3886b0f81 0xa4c2c0857f1025 0x1efc0ef87c0878f)) (q (w 0x172413343ed8ece 0xd2e169834a883f 0x1f7a233c0130a05 0xc8a234c33b06a6) (w 0x1d8225bc2cd0bce 0x89c3a3451d9196 0x2252113c7310e8a 0x216a28fc08111ce))) (q (q (w 0x148e2ed82f905a6 0xa422c3c0131381 0x16662b285930f62 0x17f600989a50521) (w 0x35422084430fbd 0x18de2a388248c17 0x1afe0bd81870e1d 0x1bc61e283cb0aa5)) (q (w 0x1bba386c3370719 0x16541c646ef8b2e 0x1d062dc85b70796 0xd6429c817300b5) (w 0xf2c088475b86aa 0x174442f85b90b2a 0x64c2ca86e48eef 0x32c19c833708d2)))) (q (q (q (w 0x1e6638187308327 0x180c31883530681 0xea422286af0d62 0x18c60c886e48683) (w 0x2b2358c42d0215 0x11343a940ad8026 0x182c1e681528f4b 0x1eb2094c12f0252)) (q (w 0xe0c0f2412f8a8e 0x1d140ec884a82a7 0x1c341ff41e58026 0xa7614e874e8707) (w 0xffc20680210395 0x1bb4375886d1056 0x1420d858506ca 0x209438187c08397))) (q (q (w 0x151e2268758879b 0x11a619b835708d1 0x156a386c17b0e91 0x48421a8111075a) (w 0x15fc17c80888243 0x104a2adc7c90113 0x62412c47b181ee 0x1cfc40e87cd1032)) (q (w 0x6043af47bb8026 0x4c41287d30e8a 0x17642f387d48303 0x1c1c21a84448f9f) (w 0x15fc17c85c4888b 0x115c07c84128e0f 0x2c1c6861d0792 0x32c06c80050136))))) (q (q (q (q (w 0x16c429c86308017 0xd5c3d8845a8b63 0x4307805b0d6a 0x9a41f085028003) (w 0x116e00987bf104a 0x182a281c17b0d61 0x6c1b9460b8192 0x624092831e8c3b)) (q (w 0x14bc0d646318026 0xbce00982f2835b 0xbc2105c0130415 0x4c25342f18026) (w 0x152e009854a894f 0xb0a163c013058d 0x4c4da42c38026 0x187e009861e8d63))) (q (q (w 0x19f235ac01311f1 0x4c35b467d8026 0x24e00980928d6f 0x23da0ecc01303b1) (w 0x4c27147b18026 0x1a7e009869e89c7 0x1b1a008c0130021 0x4c00a46c78026)) (q (w 0x5e0098016802b 0x19b2092c0130249 0x4c12c466d8026 0x14f6009853c84b3) (w 0x168a0c5c0130315 0x4c19245a38026 0x4ee009813a864b 0x24e22e5c0130b95)))) (q (q (q (w 0x4c30a47e18026 0x4e00987928c2b 0x21ca30ec3a50c39 0x26da3c9c0050166) (w 0x62431883210466 0x2cc06d46318bc2 0xe3402d86170f06 0x1caa06dc021000a)) (q (w 0x73a30bc18902fe 0x21f2092c1250c62 0x424085804d06e2 0x18c63058404839f) (w 0xa0c2e583b90f61 0x15fc2cd83b987c2 0x140c3fd45cb84d2 0x1712281c74506da))) (q (q (w 0x21843f7c57f015a 0x1d143fbc5d90b36 0x1932401c7310e8e 0xfbc373480d802e) (w 0xd7c39746e787e6 0x7a41c6481780b2 0xffc37d80c5067a 0x100620d84010806)) (q (w 0x14f40cf82c91261 0x44c05b46fb84d2 0x1bee2f086fa816f 0x209422787d3102e) (w 0x1d1415087be9037 0x1cca40dc81b103f 0x20e63d6882f8542 0x216e3e082a10e8d))))))) (q (q (q (q (q (q (w 0x1fea431c0590f51 0x6240924885911e 0xbca092c0c30bc2 0xb2619083230592) (w 0x9544db82f3063d 0x17340c482c904a2 0x49618781250986 0xb82164c8510f05)) (q (w 0xc7c170c5a104aa 0xbe438381270642 0x3ec2f081890302 0x206c227812510c6) (w 0x6fc0974125904a 0x49609287d2825f 0x16860c2817f0e91 0xbca40dc1b9136d))) (q (q (w 0x214618f832304aa 0xc1c435856f0b89 0x113c04448638afe 0xc9418d488b824a) (w 0xd2c3b0489785e2 0x227e3a380c3019e 0x196e3be86dd0cb5 0x61422486e70911)) (q (w 0x21c1d74449889a 0x24fc19e852707d2 0xb43b080b10be6 0x15402e87fd0892) (w 0x5942ff84130076 0x196c22b845301e2 0x1a64415818b0e4e 0x1f3c44f84030d26)))) (q (q (q (w 0x1d1c3f6885b059a 0x113c20d84971116 0x694382402d824a 0xb4445880910b6) (w 0xc92016c125102e 0xa2414184a704d6 0xb04192403b859a 0xbcc192832082cb)) (q (w 0x214416882c104d7 0xfa646483af8bb6 0x1b1c15e859f07e1 0x12dc1288535064a) (w 0xbbc19243f1859a 0xc6218fc323063e 0xc7c16081d9064a 0x1f3c224c1890633))) (q (q (w 0xb444587ab094f 0x14f2016c12500b2 0x9a434f8931033e 0x1e5c22788390f9e) (w 0x49401687d500b2 0x14d634f89a6896f 0xb6c3f745ff8186 0x35c3a886cf10aa)) (q (w 0x166c22785ff0f5a 0x39c09786448bff 0x1643cb853501be 0x115c042412f84ea) (w 0x4cc38a8769010e 0x1f0c0ae818702f6 0x12dc3e7812e810b 0x4be092802d0faa))))) (q (q (q (q (w 0x1f1c0d9807d03e1 0x15043e587c5069e 0x86c10a86e30f92 0x220c223844b0a5e) (w 0x1643cb841b0b46 0x196e11e85370b36 0x1f1c43e807d0219 0x1a4c466865a8d8f)) (q (w 0x15fc2e280ad0cae 0x17fc201844f0b36 0x914116465b8836 0x104c1c685fb0082) (w 0x5240898083010e 0x4c40998715012e 0x1f0c0ae8187010a 0x73a020c4530c52))) (q (q (w 0x2ac1aa871507d6 0xf5c2a083df0f96 0x1694223844b0dc6 0x253c02c87970d8e) (w 0x15fc32b859b0d32 0x7c2042c41b0806 0x21f40838355040e 0xf5c2a0848b0f96)) (q (w 0x1694223844b0dc6 0x85c3a88041010a 0xb6c109821f043a 0xb8c056865b056a) (w 0x15fc32b85c50a6e 0x4bc3d682d7062a 0x1a74349882b119a 0x113c20d85ff0806)))) (q (q (q (w 0x1f542cd80590f2e 0xb409287cf096e 0x1cac0698766805b 0x21637f83868083) (w 0x20ea04bc2a70e89 0x5440640ab89f6 0x1f743db41258022 0x32405980db0826)) (q (w 0x106c49f80010be6 0xb2000c7b50042 0x10b408640db854e 0x1754261412f80fa) (w 0x4bc103c0c3039f 0x1643d481d7045b 0xb5e2ea8584848b 0xffc18ac86d0dda))) (q (q (w 0x125c06d8745048a 0x17a06dc02d0836 0xb406d8807040e 0xb434480590f52) (w 0x91629684ec81b7 0x175426180c30771 0x9a43a3859b0afe 0x36c016844f054e)) (q (w 0xf7e1ab84128773 0x211225bc17b111d 0x12dc3a945ff80fa 0x6ec0fb465b8e92) (w 0x1b1e181806c8d13 0x81c36ec5d90a69 0x1a3c43f80068dcf 0xc5440483ff1242)))))) (q (q (q (q (q (w 0x1e134841b00be 0xee418786e7040e 0x1cc21dcc0db005a 0x1b9e491872901ae) (w 0x1c9e3da80d30e75 0x16ac045808d07f5 0x60c386408b827e 0x1c361538730811b)) (q (w 0x99c1cd47dd8536 0x171c24c82b70d16 0x15642aa830d0746 0x1d3c38980c9049e) (w 0x140ae8183030e 0x1bac26187dd01f6 0x1bcc4a186f70492 0x1614376886d07fe))) (q (q (w 0x114c22b841b0baa 0xb8c32b853707da 0x176436480ad041a 0x113c06d857f005a) (w 0xcdc00040db8772 0x223c49587b3092e 0xfb422b845301b6 0x3ec00280590f2a)) (q (w 0x130c06183b90fba 0x21b41ff86eb1056 0xb42ea85850dda 0x6016829b0836) (w 0x406dc29b0f81 0x1ea2000c02d0772 0x141c0fb402d910a 0x6940554267834a)))) (q (q (q (w 0xe6e19a891b056f 0x22921dcc19f08cd 0x126618280ad0586 0x1ea22e3c1bf11a5) (w 0x1f4a3f7c0590fee 0x1a7c444480d854e 0x203242dc5d91077 0x1fbc40187f70df6)) (q (w 0x39c2e3864c8df7 0x1fbc134845b01be 0x421f86fb0fee 0x126414646fb889e) (w 0xafc167826a8fdf 0x1a1a135c5e110a2 0x7c215fc3510762 0x10b449581a1133e))) (q (q (w 0xa4c08780ad0ae2 0xcd40df806700da 0x37407184050ca6 0x38e0c1857f0186) (w 0x1714167c3050b45 0x200e2ec87f78b36 0x200c3df480d8afe 0x10fc22786fb0afe)) (q (w 0xa6c39946fb8002 0x1f4c456864c90a3 0x482442c7a90ef6 0x6143b4488b849e) (w 0x614135489f82ea 0x2296394873304d7 0xa6c3a280890e65 0x22be37d844f0542))))) (q (q (q (q (w 0x22d60c481830ea1 0x1f1a462c3b10f95 0xc82463c87d0c42 0xbe418f870705c2) (w 0x20340c042e18bc2 0x3ec000843f089e 0x10b427b48cf915e 0xf7e07b83de89ef)) (q (w 0x233e37d829b119d 0x10fc227880d0fa5 0xa6c45781890002 0x2243cb48af8df6) (w 0xb843e948d78f52 0x16446b857f1006 0x49c13a843f089e 0x22bc00088cf0df6))) (q (q (w 0x24c2170c6fb0536 0xbfc10546fb834a 0x123c1c342ff8606 0xd441d888129007) (w 0x17cc07a84130f06 0xda43f6833b0d1e 0x21ea457c41b07be 0x1f0432088cf8026)) (q (w 0x235e3ea8825087e 0x23660c282d3063d 0x235a0b2c1650c25 0x1643d580010542) (w 0x1d1c15382e10e8e 0x129c3ea461385c2 0x4bc1ef87fc894f 0x1fb420d80c30c16)))) (q (q (q (w 0xfbc11d809e87bf 0x2022025c37b0096 0xd441c3848f04ce 0xcc0df88ab0096) (w 0x1f409780df0c9e 0xcd4457887f0ffa 0x1bac43688cd080a 0xe14409841b0dda)) (q (w 0x1df402c87ab04d2 0x106c1ef82d70067 0x1643d58695094e 0x10d422b893f030e) (w 0x5ec3be868b0c72 0x184c412851d0886 0x27e17087ed0002 0x20ac11dc6eb05ad))) (q (q (w 0x129c20d809f04cf 0x184c02c87ab104a 0x22bc3fe409f85c2 0xcc43684f7080a) (w 0x1643d5841b0dda 0x101216bc1410c56 0xd5445783e31202 0x13d42e687fd0912)) (q (w 0x1e041ef82d70b0a 0x10fc227841b127e 0x147422187ed086a 0x1a541c288130002) (w 0x1eac1348613104a 0x604f82e100b2 0x1b404fc3030f61 0x12f440481b30df6))))))))) (q (q (q (q (q (q (q (q (w 0x233411d42d785f6 0xf3c22b877d05ae 0xe14409841b0792 0x8ee02c87ab04d2) (w 0x106c11d82670001 0x1eac4128613094e 0x129c06d82e100b2 0x209402c87ab0c26)) (q (w 0x694045400185c2 0xb6414182890ade 0x21fc2ff87fc8117 0x89e11387328477) (w 0x185216bc3f50cfd 0xb8617c831d04aa 0x1eb21c3c0d90f25 0x17021e4c7d30a6a))) (q (q (w 0xf3e12583d907b6 0x1d321ecc0ad0c29 0xf7e3cb87a90a46 0x1eb221ac19f1261) (w 0xec3af44a784d6 0xf24067826b0dce 0x18ec2e680c3044e 0xee40b800106ca)) (q (w 0x129c135c26905ad 0x1cca16bc127114a 0xf2637380cf07ea 0x9ae1fa826b0e65) (w 0xe7c3b3856f1375 0x1cc43d680f105f2 0xf2426185cd04d6 0xec16b829d0afe)))) (q (q (q (w 0x26dc170403b902e 0xa7613486c50372 0x10fc14e883b0fa5 0xb8416883d885af) (w 0xb5c3d687bf073f 0xf2640b83650b9a 0x1cc4253c0f107d9 0x401d83c904d6)) (q (w 0x17c09789608077 0x130c37680c310da 0x2b2135c41b0b0a 0x9a42bf828d07c2) (w 0x37c07386448793 0x234c1fa81bf0792 0x1efa27bc30f04d2 0x13dc18787ad07d2))) (q (q (w 0x1ce1cd807287d3 0xea1cdc1190275 0x15fc3f7403b87d2 0xd940e580f10e92) (w 0x25a0e5c4c30186 0x25e40b81cb03be 0x25c06785350e89 0x1d120e5c4c30186)) (q (w 0x25c0e580cf0bb2 0x25e01d80010986 0x72e3bd80f10e89 0x25e01d85d5012d) (w 0xf6443588610395 0x10fc40b836504d2 0xec00080970baa 0x194a04bc03b0e1a))))) (q (q (q (q (w 0x1a1c038838504e2 0x38c351812f0212 0x194a071c1830f2a 0x4ec03880670232) (w 0x81c1e441198212 0x17541b2413b8076 0x1bac34385128397 0x175425885850926)) (q (w 0xcd449581a10a5e 0x1643ca841b07fe 0x106c18a87b30f7e 0x8b402c879507b2) (w 0x25c09d80590f2a 0x193209dc0010076 0x1b7422d4207837e 0x216c1038636845b))) (q (q (w 0xc3c11680df01ce 0x8b604b813b087e 0x106c1a984690c61 0x93441943158882) (w 0xdec280847107de 0x43c202833506fa 0x1f4097842d0186 0x38c3a783150f66)) (q (w 0x21b4415840d06a2 0x17542c286ed0dd6 0x7fc07d80050836 0x3d402c879507b2) (w 0x17642cd83ed01ee 0x4ec11681cb0f7e 0xee000803b012e 0x3f204bc265016d)))) (q (q (q (w 0xe7c3a240b787d6 0x38e15085cd0e66 0x13b439c83450781 0x118422e846b06aa) (w 0x1cf410f821d08e2 0xc7419087070ca2 0x15bc13881bf0382 0xf64454806d04aa)) (q (w 0xa8439985e105f2 0x161207ec03b102e 0x103441586eb01c6 0xec000841b01fa) (w 0xec440840e3902e 0xa6c07140fd83ae 0x9c41c240e38076 0x20dc11083d88277))) (q (q (w 0x9642ec86cf0ea2 0x22d407d83df0302 0xec02c80c301ae 0x95419041cb81c6) (w 0xf62116c5e105f2 0x117437188370a62 0x1764367880d08c2 0x22d41ef818104b2)) (q (w 0x62412c418181f6 0x23ba132c7970f52 0x14041f78471049a 0x126a17cc37d06f6) (w 0xc86247834f0a9a 0xdfc29784790b49 0x6cc19088710f92 0xe1414985850f96)))))) (q (q (q (q (q (w 0x2ec46689af0dda 0x3b4349869910da 0xbe419a802f080a 0xf640ff859b0afe) (w 0x4bc03e83690312 0x14041304321885a 0x1dfc19083cf12b6 0x16420d807d025e)) (q (w 0x166c0c4857f030e 0x15cc21f87888643 0x150437143458806 0x168c26784470896) (w 0x256c1c2806d0ae2 0x10341a883550f96 0xd161a286931056 0xf640ff83210f8e))) (q (q (w 0x1f4c2bf859b0bb2 0x164132841b0312 0x17641b483448643 0x8b43e988c70b36) (w 0xc842bf83d903fe 0x106c0c0812704ca 0x9d400081cb00b2 0x20da071c0e30076)) (q (w 0x6062ec844d0442 0x38a0e5c6670ff5 0x82a01dc03b0536 0xa843e040e385de) (w 0x100c21f88ce8443 0x20941e686410186 0x106c20886a110da 0x8b63e080590f56)))) (q (q (q (w 0x26dc14081dd0bd9 0x1df44c8817f0372 0x1f04134822d01e2 0xa8402c87ab0e8e) (w 0xec3ea80010e8e 0x21fc31087fc83bb 0x20943e78318845b 0x1eac3ea81dd0312)) (q (w 0x1d820eec03b00b2 0x99606180cf1182 0x77401d82a70e8d 0xd1613483848643) (w 0x1eac061800703b9 0x1e01d832100b2 0x4bc41580a30ff9 0x1c1fe849f0d82))) (q (q (w 0x6541a28813091e 0x9a402f82851012 0xc84000841b0186 0x1e02c803b0f56) (w 0x28e00381cf03b9 0x175431c80330b09 0x10341ac8611127e 0x204c00387ed0836)) (q (w 0x39c0c3823b068a 0x110c22087fd025e 0x77411681830ec2 0x419080590f56) (w 0x106c13380a30076 0x99c206400783ba 0xd14409800706aa 0xec3d580010836))))) (q (q (q (q (w 0x19ba000c1dd00b2 0x1e28083850ae2 0xec0ee800101b5 0x1ccc3cc87448003) (w 0x23c2b788908067 0x4fc141808b033e 0xd3201dc2950512 0x46c44b408b8382)) (q (w 0x36e0cf84fc8147 0x23a08dc0a30279 0x4e418d83bd04b6 0x23e05182f10236) (w 0x23e047834b06d9 0x68c047807f0ebd 0x168425a8289033e 0x185c03f408f8e02))) (q (q (w 0x30c04780cf0e8a 0x1d4444f803a80ff 0x1f4c06782090d9e 0x1fe061807f0e66) (w 0x1d14047c5e707e1 0x67c13485fc8147 0xe2208dc289111a 0xb3409cc9b70372)) (q (w 0x179c35e413d8236 0x9a432086fb0bfa 0x12ca09fc843059a 0x14e4075834f1162) (w 0x13c2fd862d0162 0x5ac29081010826 0xce419f838d024e 0x250c20283990242)))) (q (q (q (w 0x189c436882b119a 0x1bb437586f30e4a 0x130c120825b0dee 0x24417b85ed0b0a) (w 0x23c3f4877b100e 0x114422c85af0836 0x9a4051800108aa 0x4fc04781390df6)) (q (w 0x11642d7807f027a 0x1b1a051c30f0002 0x5ae3d881398372 0x13c49a41a3934e) (w 0x14840f485fb0d52 0x22f419e833f071a 0x2c41a287cb091e 0x25243e4819501d6))) (q (q (w 0x114420d86fb1262 0x1ccc134800108aa 0x5f438a816b0f86 0x1da40d1815d02ea) (w 0x5620bec00108b2 0xbfc45586450172 0x9a44988949033e 0x1ec417f88c2839f)) (q (w 0x5f40b581ce83bb 0x28c3e987690346 0x113c18785af00fe 0xc7a03fc00108b2) (w 0x179c051c17f02ca 0x1efc0bec76702cb 0x1164187807f0f5a 0x1c0c3af407f8002))))))) (q (q (q (q (q (q (w 0x5fc0c2831e82ff 0x4f407883650b9a 0x30c01980cf0e02 0x202019c30f00fe) (w 0x20f416f89910366 0x2442c286eb119a 0x106c09f808f0ef6 0x1fc18780010b5e)) (q (w 0x10fc292895e8103 0x1cf443d85a7091e 0x65439d83450026 0x179c38286410df6) (w 0x1f9a09fc745059a 0x229c2cf820b064a 0x2440bfc2cd0c82 0xd9409a85cd087e))) (q (q (w 0x106c040813f01e2 0xcc18780010b5e 0xacc105403380fe 0x19140dc80b900ff) (w 0xbfc00988ab00da 0x9a44988949033e 0x192009c16b0346 0x4c3b4806581e2)) (q (w 0x401987330fa6 0x179c46c4013861e 0x59403287668067 0x4c3d687310f7e) (w 0xe0a009c30f0002 0x4f2032c60b0bf6 0x2212040c00108b2 0x20406f80e7011e)))) (q (q (q (w 0x164009830f0312 0x192040c00108b2 0x1da2032c0d50192 0x422c80c98346) (w 0x27c455413d8fa6 0x37c0738645039e 0x1da40bd87d3027a 0x113c009830f0102)) (q (w 0xbc2040c00108b2 0x27e0bc832304aa 0xb4416083250125 0x27e2f3809f0127) (w 0x23243d687670f7e 0xc3c00084590102 0xbd407140818026 0x4f60c4801281c7))) (q (q (w 0x46c09fc1ed136d 0xd5407e4179861e 0x19c087842d0ff6 0x101420683510c9a) (w 0x1bb4375886d1056 0x23c048841b0b0a 0x37c07380010b5e 0xc3c09e81790186)) (q (w 0x9aa048c0810026 0x4bc20687c7062a 0x3d407b886d1056 0x16141b286ed0dd6) (w 0x4f607d80050836 0x8240bd87690b9e 0x246a0bcc001134e 0x6fc19a83510096))))) (q (q (q (q (w 0x101420686fb1156 0x1bb4375886d1056 0x68e2e7841b0b0a 0x6ec0f882311185) (w 0x68c13f81bb8f62 0x40c322817b030e 0x30c06f80e7020a 0xc3c00087d302f2)) (q (w 0x40e04880810026 0x8242e7813d0191 0x20404887d3134e 0x326000830f0026) (w 0x1014206836900e5 0x1bac436882b118e 0x173c20d85850dda 0x24408180c90186))) (q (q (w 0x204009830f0002 0x2062f3831880e7 0x1cc3d688c90f7e 0x1a0a009c30f0026) (w 0xf840ee40738676 0x3442fd4091934e 0x113401d40c9818a 0x2443a2403b85b2)) (q (w 0x23043ab410384d2 0x1d52082c3451022 0x1caa09ec8071182 0x5e615381038206) (w 0x422c830f0026 0x1cf41d088028347 0x1be439e41cf8e76 0x69428384af0926)))) (q (q (q (w 0xcf41d183ab0e76 0x1cc2fd8739071a 0x36a0eec3350042 0x8dc17f82930586) (w 0x6dc29c834e81b7 0x3ac4a487b10446 0x9a41ae85fb0162 0x184431c838d00b6)) (q (w 0x16e193860f0ce6 0x1cec0f4c16b0df5 0xd6c39e41ed867e 0x114439c805b000e) (w 0x1cea02dc35108aa 0x1e0c19c873d0762 0x106c209835100b6 0x1cac0f688cd1056))) (q (q (w 0x7a40e7405b88b2 0x9a402d840b070a 0x233402c872b0e8a 0x1144308863908b2) (w 0xa9c193800108aa 0xea43758111024e 0xc9c22a84510986 0x1bb443680c3080a)) (q (w 0x106c00085d10b0a 0x16e18780130346 0xdca0d1c39b0c85 0x1bd448f81cf92c6) (w 0x196a0f4c41b0b0a 0xe940f4802d1196 0x1402c808d0222 0xdc1b741e981f6)))))) (q (q (q (q (q (w 0x1bac41583570826 0x1dba01bc6f5123e 0x1ec44618303025e 0x8b62818209934e) (w 0xff40f4860b006e 0x4c2e885850b5e 0x115422884590836 0x3ec002830f0002)) (q (w 0x8dc35a423b80b6 0x17c0eb877102f6 0x113c12ac3690672 0xffc02d830f08b2) (w 0x1614376886d0476 0x106c00080130ba2 0x422c85af045a 0x8ee187805b01f6))) (q (q (w 0x8b212dc2ff00d9 0x16bc11d840504aa 0x17442c286ed10da 0x1164227841b0026) (w 0xc3c02d80fb0002 0x8ee3d886fa845b 0x6fc0f8821305fd 0x69437d80671156)) (q (w 0xbfa12ac8070c9a 0x1ec44558931033e 0x39c06f863f04cf 0x37c07382550476) (w 0x8c40f841398272 0x19c0dd423b8f62 0x1dc43b681a50df6 0x39c06f81390ef6)))) (q (q (q (w 0x21b406184050672 0x4e62e885850dda 0x5ec0e541bb8836 0x9ae18b864284ab) (w 0x9ac455830304cd 0xaec286426784aa 0xd44186878507aa 0xd14025824f0ee6)) (q (w 0x5740c386bf05c6 0x1f448488ab037e 0x99c3b788810eda 0x4440dd804b8ba2) (w 0xcd41d486110dae 0x37c07384c3080a 0x1bdc124822d0186 0x1bac46686ed10da))) (q (q (w 0x17442c286f31286 0x114422c841b0026 0x14187800108aa 0x1fc202dc05b01f6) (w 0x224c31041bb825e 0x1282116c08d0ea6 0x5cc37281910a9e 0x7a41b985f7086e)) (q (w 0x7c30c85f907fe 0x3e419d80d50036 0x1bb4413886d10e6 0xb9418786f5123e) (w 0xd5401f8329107a 0x215c1b280b3081a 0x17442c286eb1056 0x16c07d80010836))))) (q (q (q (q (w 0x18743bb401b8026 0x1cc03283ff05ba 0x6c4b682e70b2a 0x247c41e86ed10da) (w 0x103401f83290dea 0x20ac42b83650166 0x106c2e885850dd6 0x4c02d80fb0002)) (q (w 0x1c402f863e8037 0x3e60bd81090d46 0x2c407c805f0ee1 0x1dda07cc0fb10e6) (w 0x64617380f5062a 0xce401f832901f2 0x130c20283a90676 0x20f4376886d0036))) (q (q (w 0x1614375882b081a 0x174402d83650836 0x6e18780010026 0x64420d81390001) (w 0x103401f8329107a 0xea41b286eb1056 0x1614376886d080a 0x174406184c30836)) (q (w 0x4c02d801b0002 0xec016401b861e 0x21cc06a822d011a 0x103401f832900b2) (w 0x106c2c286eb1056 0x17441b280b301f6 0x17c0dd402d8002 0x17ec01083948077)))) (q (q (q (w 0xf2c01d8203071a 0xb9c2ae85950b72 0x209c436802d12da 0xca4187883d0dda) (w 0x1bac415840d007e 0x2cc00d841b0b0a 0x4c2e8805b06ca 0x9543bd402d8002)) (q (w 0x17ec3a040d58412 0xcfc06a82e701ea 0xca441e85d10076 0x20ac20d840d007e) (w 0xb426184050752 0x161437586ed10da 0x174402d83650836 0x6c18780010026))) (q (q (w 0x1dcc1ac8602805b 0xd1402582670daa 0x92411684410652 0x250c37588cd0dee) (w 0x42e885850de6 0x2254316403b8836 0xb9c2ca85b90796 0xca441e803b12da)) (q (w 0x1bac415840d007e 0x17441b2841b0b0a 0x10141d483350002 0x39406f80e70986) (w 0x21b400d802d0186 0x161402d830f0dda 0x106c00080130ba2 0xb61a2873c8037)))))))) (q (q (q (q (q (q (w 0x21b420280c302f1 0x174420d85850dda 0x21b424782028077 0x1cf439d8777104e) (w 0xec15382e70252 0x1bdc0ed805f068a 0xfc194883d061e 0x6c375882b081a)) (q (w 0x101405980c307fe 0x106c2c286ed10da 0x16c00085d106ca 0x63c200403b8026) (w 0x41409e8359091e 0x20ac376886d00be 0xfc3c980cf0dd6 0xd640ee404b8186))) (q (q (w 0xa9c4b6802d0b2a 0x1bcc4a186eb107a 0x106c00085d10b0a 0xff402540d58652) (w 0x103401f80d50042 0x1bac1b280b31056 0x420d85d10b0a 0xc3c0598021083e)) (q (w 0xfc194883d05ca 0x1614375882b081a 0x4c2e883650836 0x16c01d801b0002) (w 0x1d140f6872a8043 0xa9c439404b854e 0x106c206803f0652 0xc3a06ac6eb1056)))) (q (q (q (w 0xd9406a801b0096 0x106c2e8858500b6 0x12e01d80010026 0xd644c985950221) (w 0xb9c44a802c81ab 0xc3c41e804b054e 0x6c20d85850dd6 0x400985d100b6)) (q (w 0xb4338875a8097 0x2334025800301de 0x1034194830f107a 0x106c2c286eb1056) (w 0xea402d801b06ca 0x4c2e880210986 0x1e52001c03b0002 0x674222401b8232))) (q (q (w 0x4841d882470f6a 0x18cc1b583510d0e 0x12142f586b307c6 0x10cc06280d10192) (w 0x1d3c0ba801b0e62 0x160c1b4803700ca 0x250c37a891f104e 0x1643ca87af0de6)) (q (w 0x1d9c22a8451089e 0x1014061800308b2 0x1bb443683ff087e 0x400985d10b0a) (w 0x8640d8401b8836 0x1e3c0fa806f015e 0x704280807b07ee 0x14dc34687130b02))))) (q (q (q (q (w 0x4842a98241049e 0x5d408883ad074a 0x12dc39886e7019e 0xffc061801b0f66) (w 0x250c376886d080a 0x4c2e885850de6 0x1643ca87af0836 0x11643b3845508a2)) (q (w 0xdc200dc0030002 0x194c058846907d6 0x1a8c389804d00e2 0x30c010c7110212) (w 0x17442c286f5123e 0x11443d7841b0026 0x1d9c0bd86670f66 0x1643ca800108b2))) (q (q (w 0x82016c01b0006 0x5ec33387b30f5e 0xec4279878e8043 0x1bfc3db803b8b02) (w 0x23342d7807307ca 0xc02c87950f5e 0x104c19c83370676 0x17442c286eb1056)) (q (w 0x12e20d80010026 0x155412d852503dd 0x1c4c057824104ae 0x16c41bb80b707c6) (w 0x2d432980710052 0xafc209804b0162 0x44409380210efe 0xce4308802d0986)))) (q (q (q (w 0x199c3d9892b066e 0x1bac415817b046e 0x1bcc4a186f5123e 0x106c00985d10b0a) (w 0x113c02c87950f5e 0x11643b3845508a2 0x6c19a80030002 0x6e00180130e1a)) (q (w 0x127c171855d10bd 0x7043da801f00da 0xc5434382bf05ba 0x1ebc41e882706d2) (w 0x103401f80030f2a 0x2cc1ff86eb1056 0x1614376886d080a 0x174400d83650836))) (q (q (w 0x16407d80010026 0x7c09787b2803f 0x101406180590f2a 0x17442c286ed10da) (w 0xc009841b0002 0x7e00980030e1a 0x4ba010c2bf1255 0xb602c87950186)) (q (w 0x19c40b983e306ed 0x1ebc216868d06f6 0xea400387b700fa 0x1edc1ac802d0986) (w 0x250c41e88cd000e 0x8419a83510de6 0x1614375882b081a 0x106c00080130ba2)))))) (q (q (q (q (w 0x7c00180590f2a 0x4c001870d0036 0x2341d281ce8007 0x101406180d70016) (w 0xdc436882b123e 0x161437686eb0dea 0x114422c80030836 0x2042009c0fb0002)) (q (w 0x4a00dc7cb02ca 0x1cca009c0010b9e 0xdcc03185e71116 0xe9430484870e8a) (w 0x10400585ef02ea 0x32c06b80d90dce 0x247c4a1840501a6 0x1bcc01b886d1056))) (q (q (w 0x2437686eb0dea 0x9d402c841b0b0a 0x114422c844f0006 0x160c219843f0002) (w 0x4c00085cf06d2 0x2e0b287448013 0x24009c89d07fd 0x68a004c0010836)) (q (w 0x196c3b7810900e2 0x35c04686a3111e 0x594463401f8186 0x7c44e84048043) (w 0x116422780030836 0x260008009087e 0x30c06b808d0211 0x106c0048012805b)))) (q (q (q (w 0x59439940098002 0x20e2009c72b0e8a 0xa84395829b0016 0x116400182750012) (w 0x2602c802b0002 0x2e17f89290415 0x6a01bc29b0005 0x1061a883550762)) (q (w 0xf40db82290b69 0x14e438c84bd0aba 0x104209803b0036 0x5940eb403d8b5e) (w 0x20f401e404b9236 0x1614375882b119a 0x106c01b804b0b9e 0xea4307863500b2))) (q (w 0xc9c000845508a2 0x5ec11b86670012 0xdc010403d889e 0x860bd803d04aa) (w 0x1da401ec1890101 0x422c877b006e 0x218042 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,69277353590888),(1,66527567872052),(2,548888),(3,127007083511977),(4,544993836008202308),(5,8191138089630942093469),(8,119860593524869),(9,761191904204537880),(10,119860593524871),(11,119860593524883),(12,16980582632),(13,1035920833698906176),(15,549711874598476233902611742741),(16,51082761127398473762332765),(18,1044931881915957381),(19,112163609419913),(21,1376296),(22,689125513335390229),(25,139101174309021),(27,66527567872065),(28,1324083581899038729),(29,1144041314314469545),(30,139101174309017),(32,8449369981512074190912),(34,9076843046387410083975),(35,14094060140229508939870),(36,1328598175166021636),(44,41),(47,125906229469332),(48,103669226351078687398985736),(52,16913072217),(53,74960817064825511073480744),(54,1556646),(57,262470492037462823644113813510),(58,571989053166296435671879008280),(60,7748766891393960289271083610914886),(63,75564874335436931207626906),(66,886453928013460644046087454743),(68,140204712902849),(69,127006345150633),(70,88520953937948),(71,1139516820744904864),(72,9334867750697464750228),(73,9445872482560572203167),(75,130868175467782954218061843),(77,1842008535035191302),(78,131401304367238),(79,9334921788944586891417),(80,139654017433777),(81,1153060605781155999),(82,1071984270167023791),(83,16980582553),(84,2150128559605231334346751075393563),(85,1040457421158686884),(86,17114325164),(91,111225898266481892233060369),(99,15237249312708716838931),(102,761196308493181061),(106,519972726879255024911401767367396037247004),(109,4503167879816138989033119236219037),(113,12953575596),(126,9298059841938081497157),(127,614083547715527965501539106936),(129,6678482546592699367448),(136,32039965719552235623956508),(141,869298094323605652),(143,1153042465383112864),(145,119858781192347),(146,138553096519884),(149,136351522684969),(151,110512261243028),(154,423388948413464596),(155,6973648475517619568776),(157,15503532179),(159,106115557138601),(162,136349642825769),(165,140204713124056),(169,191321265004572),(173,316951037252255750937244737544),(175,463921344053166100),(178,139101174309023),(181,1139514621721649311),(184,59485062437019034444379781391863300100),(187,7221171720673890716718013046562884),(190,9334921794992503947294),(191,9445872497404247711913),(192,9408978983416090566804),(197,16980123793),(198,1153060609606516893),(201,562167573797939605874769175981462533611526),(203,1031427681311695017),(214,76473302878739515617616004),(215,125359158239381),(225,77077581330140232613699719),(226,140204444418241),(229,1135000025568583752),(232,38690312164585299381829670),(233,1032544755960121347877407989797),(234,9445872495206029926560),(235,138553767559237),(236,139101174472878),(237,3547423),(239,17114833055),(240,13135149190774271000612),(241,1139547611432755353),(242,9408830375624443101208),(245,9445768893167844507676),(247,8707894634869595381927),(254,1769972931565568044),(256,1026913082138239016),(258,864795044384989340),(259,1135000026038288516),(261,12483674284),(272,1144013269855313945),(274,14093889002891697856559),(275,684616416888258584),(282,16510263471),(283,122057536045215),(285,626455393059973521956687609992),(287,1071984270166614182),(290,76473302878760408888573976),(292,3547457),(293,126457663250566),(294,131407076245678),(297,186922882850869),(298,1135000025501474888),(300,140204712665248),(301,11544084639),(302,572023680109608980),(303,9408979019154983493822),(304,77077581154466859448402056),(306,9372085499664435191829),(316,15436906723),(325,1031423832416747653),(326,16510337205),(330,846776247090651269),(331,15385039469419541471257),(334,1153061705292882089),(337,1107991623152033961),(338,11275280449),(342,1531279404549349396),(343,135251876954175),(347,1040457421158785193),(350,1031430430090764457),(353,103915996954781),(355,139100905914525),(356,1535784103688347670),(359,9445881522749269835967),(362,9408884439714182586569),(363,9445881483161414377536),(368,1153061705292939433),(377,140200686117036),(380,2854842515468004493660620172019128238775476360),(381,13208364209916567396422),(382,1139547611432943809),(383,12819202207),(384,210562785525782),(391,168),(392,250092300385911634847986851862),(394,56494644254892364997884182707214368774),(395,110512261292185),(396,1153060605781156000),(399,1153027620096778400),(402,106115355779241),(405,1148557008569901229),(406,108311694327940),(407,109411205955716),(408,116009819324548),(409,124804368744580),(416,2150183034105780180760295616249860),(418,15503630505),(422,127006345150630),(430,12027736546106405347334),(431,11275280409),(433,113263121064070),(434,576527279736995862),(435,14631461010),(438,139654889455711),(444,139654017433774),(450,15503605929),(451,1955489992997716795398),(453,17114341542),(454,15053020595190753755202),(456,112709740839044),(459,113809252466820),(461,549711874266461908909560070291),(462,120406322233476),(463,1153061709319512233),(467,14631461013),(471,1148557006153785504),(472,127008962560169),(474,127005539819679),(475,130305551278212),(476,140199880630437),(479,633901773084911518938060529812),(483,97867675975782),(487,77380661420849021262028934),(489,129661352860747545828704270),(490,1612358492500041798),(492,17114169513),(496,99517749108884),(498,37726427255221043837611314374441409947670505734148),(506,17114341557),(509,130307430383788),(519,272378244514564324466952290326),(522,31435318265738591692029960),(528,1540287702308691987),(529,9335097462319832539309),(530,118760477499525),(532,197368243322900),(538,103366241132713),(540,15237560095721850101786),(548,1153060605781155993),(561,9445705857071746121887),(563,17114243244),(564,32039854962522750940889106),(584,1148557009912176828),(586,138554371571884),(588,9408699764637844086932),(593,864795044452089920),(594,187473041489942),(595,810717205649104919),(596,70126110225834137407889544),(602,1031427680908943508),(607,16711663797),(609,576527279736979476),(610,17181909224),(614,1071984270166769830),(622,122057536037017),(624,17114800360),(625,1144049558168707220),(628,1121524411662123108),(633,139654017376430),(634,13490192537),(638,135802303979684),(647,4685936913867256152086),(648,38387195094810624813957151),(655,115465624218484440495349854),(661,8781690621112601616550),(665,1612345298226061350),(666,1153061709319413908),(670,1153061707239014572),(675,139103052849180),(676,6641516983253956198440),(677,15503704236),(683,1148557009912316094),(685,9408979013656820613184),(689,229256362475570),(694,247610980104290664207699984388),(697,102767107283366575902031892),(707,139105066721452),(716,14094442973685693276254),(721,9445872513898734149806),(733,463926291855605782),(739,140199679303815),(740,1823994134176776196),(741,1148557008100040852),(751,126034354072509867390173237),(757,1751936540138848260),(759,1769950938648330244),(760,572013782424141846),(761,1787965337157812228),(762,124825649438156246720233486),(765,1842008532686258180),(766,135252883685548),(768,7261914759720135192425719245905990),(770,3547445),(771,227055460089926),(774,792726454291046533),(779,106113676853272),(781,609136625549358429274606190726),(783,9408979014204630933664),(784,972888031773327513),(785,3383583),(786,2941257),(787,3547417),(788,3547421),(790,2150187984958800258232302042628102),(798,756685010740740136),(800,1139516820744937641),(801,900800198816596040),(802,864771401797632064),(803,1783483730447679532),(804,1819512527466643500),(805,1842030525603495980),(806,138548264091780),(807,1143994578694602878),(809,810728206269186100),(810,1031423832416788613),(811,1148557009711120606),(812,3416373),(814,125357747904517),(816,1117012568181407864),(819,110512261300377),(820,1139540462862303355),(821,1044962122311188646),(822,1148557009912299701),(823,1044962122311188649),(824,945894393597824536537906061406),(826,9445872513899271258316),(829,13208364209916567396390),(830,1153027619291398301),(831,7084351434311667490839),(832,1031423831812808851),(834,484579372508127609298420768501293839138852),(835,1035937877538168884),(836,8560077473055761301639),(838,1035926878865449012),(839,1144039663100477509),(840,140204713124072),(842,99517144965253),(843,1026919679208005684),(845,1144039658134380649),(847,1153061709319479477),(849,761196308224704647),(851,32644834507279763644121108),(853,125357748330601),(854,138553766912105),(856,106115557081245),(859,105015844151461),(860,3189150858733424164177580376726053472253952017),(861,56826646987983072107273790602774519812),(862,9445872512250003554485),(865,210562785673238),(868,9445881522749001416894),(870,136902150922388),(876,110513871986841),(879,74357276694911356073320595),(880,1535784104560762918),(881,981897982156210240),(883,98966516727829),(884,9445723876418057928849),(887,14093889002891697938463),(888,13577380158383141281863),(893,125906699329705),(894,9187509969790390550692),(895,13208337187768711176199),(897,139101174407316),(904,761195758468890769),(907,17114800281),(908,13208364209916567371849),(909,31435871794171488485277716),(912,1139548160517439645),(915,1026919681288339477),(918,13208364209916567396425),(922,7748766872050519959116361157361729),(923,1153060609606778989),(928,67798375982450341819159346552366448702),(933,1148557008368713906),(945,1044928033289609351),(946,136904768495769),(959,98966516703367),(961,1540287703315718166),(963,61147084226913641971237213551484043330),(965,8486263457566811160592),(966,487301631484059928958695479796112610729988),(968,1612358492500041801),(969,1106912743459423043588),(973,9445732885817342550173),(974,77380661420850670529659086),(978,1139532215181967388),(984,139100905971886),(989,69276413722648),(994,33249297426095926753697845),(1004,1878059875465732164),(1005,140754200363161),(1006,98966248038465),(1007,262470492037476332790507159556),(1008,1040433780048076967),(1009,3800484191129942917140),(1013,188022796787734),(1019,9445881522749001416924),(1030,140204712902876),(1037,869298644079419559),(1039,138550545940601),(1043,3416421),(1044,314467903286622320447688409120),(1045,3383639),(1046,103366240837765),(1047,864774699459543093),(1048,14093884496543895527486),(1049,1153061709118554334),(1050,2941269),(1051,1153061709319864540),(1053,1153061709319733429),(1054,3383679),(1055,17249017920),(1056,3137895),(1058,118757927362696),(1059,14094388903002306756670),(1060,119305065267224),(1061,1148557007965921468),(1062,1153058408301666473),(1063,1148557009912430780),(1064,864774699459452952),(1065,1116981226327506974),(1066,1153061709319733436),(1067,1540300899669893193),(1068,423386748182626324),(1070,1116981228542558238),(1073,140754602934431),(1074,135253286338695),(1075,2941271),(1076,17114120351),(1078,3416405),(1079,8597047495454515265576),(1080,8597047484457519939624),(1082,70126110225834137407783044),(1083,2793757),(1084,27807802878564067291856908),(1086,977386682523910208),(1089,1153061709319864508),(1091,9371950412021949014169),(1092,140204712886460),(1094,135802303979668),(1095,905316444572688532),(1098,14093889002892302204990),(1100,16712007896),(1101,136903694819497),(1102,1535797300042727512),(1104,17181909208),(1105,130857387729065),(1109,12752068743),(1110,106114214781063),(1113,99517748903973),(1114,88520954216476),(1115,1116972980930379896),(1116,2793781),(1117,3481959),(1118,31435797993684394429415444),(1119,1026904286045216792),(1120,139100368904340),(1121,12752117929),(1122,8449500604049652498496),(1123,7084310920612691902528),(1126,3383655),(1128,1121531562649387177),(1130,1144050653451976769),(1134,1044962118485704840),(1135,12544812889798481444884),(1136,77077544301523753260679304),(1137,16510140563),(1141,3449175),(1142,3137879),(1143,9445881522749001547998),(1144,9445732883617715658912),(1145,139104933036248),(1153,9335097462319832735940),(1154,9335097462319832735908),(1155,17114800344),(1158,3514711),(1159,17181909145),(1162,140754200363239),(1165,1026930679088717888),(1167,3514697),(1168,1531279404817907785),(1170,15503704245),(1173,1026930678283411508),(1176,12617949348),(1177,9076816013242425368754),(1183,14610298737421724516418),(1185,3481969),(1187,1157562008733728868),(1188,103366241173637),(1191,3481929),(1193,9335097462319832473764),(1194,14093889002891697963059),(1195,26598876928343399387545608),(1196,9445881522749001547966),(1198,124807187701924),(1203,76169411045732989051043988),(1204,98966247776308),(1205,141304291860606),(1206,14093889002893577035807),(1207,13577871061738043801648),(1217,16510263462),(1218,99135754527523827859202056),(1223,12617949317),(1227,3137893),(1232,1144019871287582878),(1235,12617949332),(1239,3481957),(1240,1144050652847792159),(1243,106115557138606),(1244,118757994471557)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bfc38e803b0f15 0x104c1b883e507d6 0x247c3888469009a 0xb404d882b119a) (w 0x1bac37a80c30196 0x16bc20d85850986 0x3ec19380030002 0xcdc19d817b046e)) (q (w 0xcdc1c685cf0672 0x841938459089e 0x422884550012 0x35c3d2801e8097) (w 0x199c025825504ba 0x1164227800302f6 0x1c3a00fc0210002 0x13403b837107d6))) (q (q (w 0x32c016891f08d2 0x106c2c284c30dea 0x223c3b783270006 0x130c06180d7011a) (w 0xc010801f0b9e 0x24000845108b2 0x4c15080028013 0x240008459006e)) (q (w 0x302004c0590056 0x190c3a980dd023a 0xa4410585690cce 0x4e0c488ab1186) (w 0x1d5c3e580331021 0x4c3e3401f8382 0x82c137801f06aa 0x1b44618647041a)))) (q (q (q (w 0xd72009c2e305d6 0x1d041d283730a72 0x13403880130b72 0x54c14d88b50212) (w 0x17ec37786730d5e 0x1e4c2f785eb0be6 0x35c06c803f025e 0x101420680c30196)) (q (w 0x21b4415883d123e 0xd9437686eb0dea 0xc000841b0b0a 0x4e07d80050012) (w 0x861aa80610819 0x12e0e58319118d 0x4e00085cf0025 0x1b9c3a2803310a1))) (q (q (w 0x1bb4436840501a6 0xc13a841b0b0a 0xcc39940138026 0x9d406986e70e8a) (w 0x42e7801280b7 0x7c2ca80468027 0x1da2023c3270682 0xf41b485730082)) (q (w 0x3f4023831501ea 0xda419d833906aa 0xd441fe83270836 0x179c463403d807e) (w 0x21c2020c1cb0096 0x1c1be87cb0ce2 0x6243e3887d00fa 0xd4414d803d0082))))) (q (q (q (q (w 0x20ac466883d081a 0xd9437686eb10da 0x402c841b0b0a 0x4c19a80090006) (w 0x15ca01ec0010b9e 0x3d430b404b918a 0x110418a83190d76 0x3f402585e7008e)) (q (w 0xcec19c885706aa 0xea41fe832706d2 0x106c206803f06a2 0x12e4178002808f) (w 0x14fc2cb820d0c95 0x16e42db87410416 0x1b417182ef05ea 0x406a801f0096))) (q (q (w 0x103441e83a9064e 0x106c2c286eb1056 0xbb4078873c803f 0x7f4036865f0382) (w 0x894107859705c6 0x1bc42ac85b30b72 0x147c31683c50796 0xdc023801f0882)) (q (w 0x20f44a1840d007e 0x1bcc436882b119a 0x16141b286ed0dd6 0xc9c00480010836) (w 0x173c01e80130752 0x106c44e40138002 0x51c21c401f8002 0x64c03987410abe)))) (q (q (q (w 0x32c1ff833710ae 0x103401f809b107a 0xde20d84031056 0x1d4c0c1829b0081) (w 0x103401f8387006e 0xd94375882b025e 0x1400480010b0a 0x100c06b80c30542)) (q (w 0xc009841b003e 0x16a004c0010b9e 0xc00984c30536 0x600085cf0012) (w 0xaa001c183111d 0x22a000c0590002 0x1c642da880b05c6 0x161437588cd107a))) (q (q (w 0x2628c85170a36 0x1e8c20d82690b9e 0x1f32009c0590002 0x1cfc40c8165054e) (w 0x16cc22c8775062e 0x106c2c286eb107a 0x1643d185170a36 0x43dc80130fea)) (q (w 0x12e440540138b9e 0x146428b81b30382 0x1bac4668293003f 0xde3d1841b0b0a) (w 0xf640e857f00b2 0x201fc5d50f99 0xfa01bc059006e 0x15fc134803707ea)))))) (q (q (q (q (q (w 0x4009881d0f72 0x207400487f48027 0x151c0c1880d111e 0x34c06b873f0eb2) (w 0x1643d188190186 0x146428d856304c6 0x106c00985850dda 0xf1a01bc44f0002)) (q (w 0x98c28b80090e32 0x146c3768563003e 0x161437588cd0a32 0x402c87a30836) (w 0x20742ec84828013 0x1dd42a9845907c6 0x145c28a842d062e 0xa8439f401f889e))) (q (q (w 0xdc261843f003e 0x250c02c87a31032 0x106c00985850de6 0x2600080090fea) (w 0x145c00485b30079 0x158c13186eb107a 0x146c20d85850dda 0x2032004c0010a32)) (q (w 0x944358401f889a 0x4a01bc31f0cfa 0x6041ec403d8536 0x173c15087ba807f) (w 0x40098009007a 0x223417f828c8003 0x8dc1618289033e 0x1e0c43385328013)))) (q (q (q (w 0x1424215858e8027 0x1d740678742807b 0xdac31283d48083 0x1edc34387b51256) (w 0x1ecc27f850507c6 0x113401e84c50912 0x1ef43df857b0bc6 0x2600081750012)) (q (w 0x243b388c10ef5 0x10426e87b08013 0x9a406182831042 0x9a41f082ff097e) (w 0x29c3df40478186 0x40a025c7bd0dce 0x1dec3a480a7019e 0x30c02580470ef2))) (q (q (w 0x30c00084590012 0xb0c4d34009889e 0x15fc24c828f0372 0x1e0a023c2691046) (w 0x1edc34382fb10ce 0x10ac426406186d2 0x60c217810a80c7 0x1be28284e080cb)) (q (w 0xf8441285dd0a79 0x1ee13488c1008e 0x17642cd844d059d 0x1ef43e087bf0aae) (w 0x113c03dc00100f6 0x208c2e588208103 0x12fa045c0c30002 0x1d1a04dc26912ce))))) (q (q (q (q (w 0x26c05385cb04ca 0x22e18580c30116 0xf8423380c309c5 0x113c045409b8af6) (w 0x22c000804a8117 0x2606180090102 0x30c040c8c11041 0x1cdc410408b8002)) (q (w 0x11fc23b849b0b32 0x42408688270e16 0x103402686a1121a 0x1fe41aa83390042) (w 0x203c2478269025e 0x17c0008805068a 0x24000808b0082 0x15ec271408b8186))) (q (q (w 0xc2c061808b0167 0x219c1ea408b8b5e 0x1edc34387b5081a 0x178c26284ff0a0a) (w 0x15ec00487bf007a 0x22e000808b0f7a 0x1b405ac23d09e5 0x70400383850a56)) (q (w 0xa3c1828824800f 0xa0c060c2c30372 0x446080470af6 0x119c411404784d2) (w 0x26c061826907c2 0xc2c061800104d2 0x14c02480388137 0x18400980210456)))) (q (q (q (w 0x34407887af0f6e 0x10bc27f8731018a 0x1ecc495890709c2 0x11943da80630ece) (w 0x73403d806f0bba 0x1f0400087bd0186 0x13142eb87be8073 0xe2029c5090093)) (q (w 0x12c004808b0136 0x26000808b0136 0x1f4401cc7031041 0xb2c3e9404b8186) (w 0x1ee13482831182 0x9a41f085fd09c5 0x30c025857b0117 0x17a401b404b8b5e))) (q (q (w 0x3163d6809b830a 0x1eb406286cd0dcd 0x30c02580c58f7a 0x208c1fa87d08097) (w 0x32e23387d48193 0x32c068c2a3136d 0x3242bd828307c2 0x12c06280c304d2)) (q (w 0x2600080c30012 0x22aa025c0010101 0x11643bc817501b6 0x2060df8269089e) (w 0xc0c17f82c30869 0x22ec385851e818b 0x1fac064c6a5121a 0x203c062877901e2))))))) (q (q (q (q (q (q (w 0x4040834500da 0x3a43a188b7037e 0x402580e501c2 0x1fe4459871a8097) (w 0x17c4028269025e 0x2060008345101e 0x24613480911041 0x16e41e8855d0d09)) (q (w 0xc340aa896d0dde 0x9240ed88270e16 0x243415a81950446 0x1ec422086a90d42) (w 0x4d43f58283050a 0x116417380f11042 0x1d0c0b680910ef2 0x9a402f88050102))) (q (q (w 0x206000875d0fca 0x2460cf813709f9 0x2252065c27f0475 0x16ac292849d132e) (w 0x11ec35e40d5891e 0x1fe433380d581aa 0x24c440281950e36 0x116441080cb0df6)) (q (w 0x159404882ff0ef2 0x22ac0df82e30526 0xd1445b880f00ce 0x413480e701be) (w 0xcf404388788123 0x230c03f40db8886 0x67c05c82ff0b0e 0x5ac4a4893101d6)))) (q (q (q (w 0x4410809104d2 0xf4401a87de81cb 0x10142dc801d0226 0x1c2c080815102aa) (w 0x243431381db10da 0x110c22086a90d42 0xb9c07881350fd6 0x5b4072877908b2)) (q (w 0x1d7404080910e86 0x43f280090096 0x37c2e388b6803b 0x1ec4410403581ce) (w 0x8d40cf82810002 0x74411857f07b2 0x24ca00ec2690002 0x3a418483310666))) (q (q (w 0x6fc04580c501c2 0x16bc25f82350526 0x742bd830b04d2 0x2061dc89308097) (w 0xa4c0df82c30c9e 0x11c07080e9046a 0x742bd82690096 0xe5c0538124808f)) (q (w 0x39c06f839d0722 0x3bc03984048097 0x115425e86cb10da 0x74429c80f308a2) (w 0xf43fd83550a1e 0x15ec3a287e91022 0x2f42c3857480e7 0x1bec075819f04f2))))) (q (q (q (q (w 0x1cc3d8898f1262 0x6cc0df808b0096 0x12fc11a829305c6 0x9a400485af068a) (w 0x12e023801d0af6 0x1ce14187b112cd 0x1dec3fd80f10025 0x4e3a28811100e)) (q (w 0x15d42de84c50a12 0x2094183806f04f2 0x15ec13480df017a 0x24610382928117) (w 0x142441283070025 0x39c01181fb0a0a 0x82c109808b0122 0xd1413f82ab0f62))) (q (q (w 0x8d414980730366 0x9a418584bf0af6 0x82c36f864e8027 0x1bec0cf827907b2) (w 0x1cc009898f1262 0x12fc11a8293037e 0x15ec023804b068a 0x4e134830b003a)) (q (w 0x13f400ec19f01c5 0x22dc0df829300da 0xb2c14a811b01c2 0x8e13480010fa2) (w 0x6fc498801d0c89 0x12fc11a82930586 0x15ec03d80e101d2 0x7600982690046)))) (q (q (q (w 0x22da011c0e31185 0x82c0df82b30172 0x38c2b288c300da 0x2524498819f0bfa) (w 0x43e88039027e 0x9a4068403984d2 0x2f4499820a808f 0x1bec322819f04f2)) (q (w 0x1cc251898f1262 0x6fc11a84bf068a 0x9a401c857b0526 0x11c21a85fc8097) (w 0x7401c857b0096 0x2152009c2690026 0x4d421f87bf0bae 0xe627f8048803b))) (q (q (w 0x19ba025c5e30319 0x1b427f823f016a 0x1ce2bd82930ae2 0x21b4284892b0809) (w 0x84c35081f30dfa 0x7600e8411042e 0x20cc3d9853700c1 0x1bc2ee803d0f6a)) (q (w 0x43de801d089e 0x3c438b8730803b 0x1f0400087bd003a 0x1b8446f401d8ece) (w 0x10c4310407b8f6a 0x1ec28280488117 0x1edc00087bd0f66 0x1ee41a83d48093)))))) (q (q (q (q (q (w 0x1edc34387b511be 0x13143d984ff0a0a 0x15ec3df85e3007a 0x21a42b7801c8123) (w 0x1ef42bd829307b2 0x12200ec7c10002 0x2443e0801d0366 0x1f0402980010f7a)) (q (w 0x4c00087bd0122 0x2443e080390012 0x400987bd0012 0x65406a88048013) (w 0x32c2c384fd0df6 0x22ac0df89a10526 0x4bc40780df116e 0x208434a83450cce))) (q (q (w 0x9a42d7845905ce 0x418b877900fa 0x9a401a40138616 0x4c411812f003b) (w 0x62408740138002 0x1fe403e80130fa2 0x1a2009c0010e86 0x163c2848739014e)) (q (w 0x106420b80130af6 0x15244b44013883a 0x400484190026 0x8c40364009839a) (w 0x6e40d2850703e6 0xd627f89148027 0x1414037896b0989 0x202434f80808073)))) (q (q (q (w 0xe601c8807128e 0x1fe437d80130f61 0x254a009c821100a 0x30c45e40498342) (w 0x14e1408283032a 0x22da037c2c91241 0x206351810900e2 0x82a048c50706fd)) (q (w 0x62404740b592a6 0x32e280880e818b 0x1ec40cb895d0169 0x2d60fb81fb045e) (w 0x3460d2807d0a0e 0xcb4105806b0d11 0x12bc4a9826d005e 0x65c144895d0502))) (q (q (w 0x35628381a5039a 0x37e25783b70959 0x1b02070c42f11e5 0x1e7424d844f0c0e) (w 0x19d42d2838f0a4a 0x1ec20240e58bae 0x1234443848280f7 0x16941c783930766)) (q (w 0x153c1b540e78cea 0x12441fd884e81d3 0x2d60d280b481d7 0x20c207cc24f0a21) (w 0x234207ec78311da 0xbc1db41038af2 0xa14017c4af095a 0x18a082c5670ad6))))) (q (q (q (q (w 0x20d41ff41138bc6 0x1ed449583d5087e 0x15943e0850501ce 0x10bc07087170b22) (w 0x178c01a86870f6e 0x5dc1ff40e18226 0x15dc2ee85888233 0x47611e85a28237)) (q (w 0x14d2090c44d0f35 0x49646a801d803a 0x1d0c41080c50fa2 0x243a094c5cd0002) (w 0x8d43d841378b9a 0x1cec247833900a6 0x15ec03185050e72 0x1cf43a284c504d2))) (q (q (w 0x4a42e68035026e 0x61401b41298012 0x174c41d8822806f 0x20842e6817f0fa2) (w 0x123c0f041378002 0x1a6440785a7135e 0x67c20183450b0e 0x1bec4988805032a)) (q (w 0x174c3e841398082 0x4e434f8823059a 0x208409b843f089a 0x4de07d85cd0002) (w 0x21bc3e5867f00dd 0xb6406041398f8e 0x3ac34740c184d2 0x24c4029819f03ae)))) (q (q (q (w 0x49c0f5848f0182 0x14142bd8269006a 0xbea060c4c50a12 0x10142a68693119a) (w 0xd5424780cf0d4e 0x1fec40881d70ebe 0x23342a6872c81d7 0x101424786930d4e)) (q (w 0x99440987fd0d1e 0x1d2c22383a6824f 0x3ac093866d0a6a 0x141413c82690182) (w 0x17342628509006a 0x14a060c5d30072 0x1f2c43782d9091e 0x73404d87d31236))) (q (q (w 0x14e284850504d2 0xd541ea80cf0851 0x1f1c48d87cb0ea2 0x23c23b817e827b) (w 0x1734075813d011f 0x21bc0478806827b 0x7340008053027a 0x13142848505006a)) (q (w 0x23e2e6857b0b1a 0x49c14e82d70271 0x14c047803901d6 0x9a428285090182) (w 0xd40e68001098a 0x4142c540398b9a 0x4da029c505034a 0xe600481290072)))))))) (q (q (q (q (q (q (q (w 0x1b643e881251041 0x22842e687430ff2 0xe420b841d0832 0xe600485cd0002) (w 0xba047c4fb005d 0x2132060c4b512ba 0x1744ab40eb8862 0x49601c87be820b)) (q (w 0x39421f84a700dd 0x1edc3438731091e 0x43de803501c2 0x24ac3e0859b0f6a) (w 0x46a037c7b30832 0x1f0403785090856 0x43de85cd0ba6 0x1cc4078817c81cb))) (q (q (w 0x106434680e100c2 0x1ed408987b300de 0x1eb400087bd006a 0x1312030c5cd01ca) (w 0x494030806f8a0a 0x242e680390f7a 0x21b40e940098002 0x10643c185bb0d42)) (q (w 0x127a030c48f0672 0x209c2b1840504ee 0x441040e590da 0x1f1401e87fa8237) (w 0x15ec08188110a72 0x496004842f104a 0x1d12093c5370999 0x2409281298532)))) (q (q (q (w 0x1d52092c11b0bba 0x30c06b872700ca 0x494403406584ea 0x105c44d8068824b) (w 0x202092c11b024a 0x238c45b41378736 0x424351807103ce 0x11d4236839a8273)) (q (w 0x42e0ba810b0102 0x4f606180d30e86 0x4fe282842f1131 0x1c64171855d01f9) (w 0x1a940d988bb00da 0x3f629c87830be2 0x2408d813f0251 0xc3ae4125824a))) (q (q (w 0x203a001c0c301ae 0x4a60d981c10a66 0x4fe27f85090fe5 0xe1403685bf047d) (w 0x219419741478382 0x51e27f814682a3 0x494000883f1041 0x54e13888b6824b)) (q (w 0x1c243918943016d 0x7c429c883104ae 0xc0c01d81a1101e 0x22ac0df82e305fe) (w 0x16bc08480dd116e 0x56c40740dd819a 0x1c8c138824f070a 0x1340338077116e))))) (q (q (q (q (w 0x56e232886280cf 0x1d120b5c45d0cc1 0x5b608d8125121e 0x1a9a0b9c5390e59) (w 0x123c1aa872d01d2 0x23344a780351022 0x1fec20286930d32 0x1bc031880703ae)) (q (w 0x5b414c87d281d3 0x14142c5416d8012 0x30c026841482eb 0x10bc0c486cd021e) (w 0xd404d875682ef 0x5e60ca827c8137 0x5f639d80eb0fe1 0x21240be85050b21))) (q (q (w 0x5fe03187f082fb 0x164428281c51011 0x75c1aa81768303 0x1d9427f85051022) (w 0x4943a280eb0ff6 0x3a20b6c11b02da 0x1bc0eb40e981a6 0x4940744177880a)) (q (w 0x3a6004816d0236 0x5b61ad83590fbd 0x107403480eb0e89 0x49408d80e9031b) (w 0x1d740c1813881d3 0x400480c301ae 0x86c08381f08237 0xb6c39080ff042a)))) (q (q (q (w 0x85410985aa81ff 0x3b44dc860d08ea 0x4e42b7827101fe 0x16040bd825b070a) (w 0x15c426740ff8382 0x16e41a88537070a 0x1de422c82e7081a 0x1a4c415883d01fe)) (q (w 0x16040e0811b080a 0x173400482750a16 0x208c3fc8339092e 0x3a42f387d10bb2) (w 0x4f43ae40ff8002 0x13cc337411b81ae 0xe140ff8571047e 0x5cc094880f04b6))) (q (q (w 0x46c2028693119a 0x49600088230672 0x4e60b988411129 0x33606681530709) (w 0x35c3ae81830d46 0x49a09ec0010186 0x20f420685b906a2 0x4f420286931056)) (q (w 0xb9c09c880f0382 0x3fc092877908b2 0x17642f388230fa2 0xce42e680e90012) (w 0x43a180010ff2 0x16ac2c980dc81ff 0x42c163852f020e 0x176441185cd0016)))))) (q (q (q (q (q (w 0x8dc23a85e70fa2 0x1cd2005c17b08da 0x14e41aa88cd107a 0x68412b81f081bb) (w 0x19a2083c07704b6 0xbfc2da852f043a 0x3b405c815905c6 0x25bc0f740298052)) (q (w 0x1c2401480af0482 0x41c0d984bd1176 0xcd439180770e22 0x1a4c36d8405016e) (w 0xd5429c800b01ba 0x11b411b803b101e 0x208c2e6847d08ea 0x42f387d10bb2))) (q (q (w 0x26e4033400b82f6 0x5ec08d800b108a 0x176441185cd04ea 0x2e00085e70fa2) (w 0xa61aa80c90819 0x228c01d823d00d9 0x208c014880f0382 0x2c3bc845900cf)) (q (w 0x173400085d91046 0x201400087f90e86 0x4074800901fe 0x1c8c15c80f88017) (w 0x60c0c3880f0eba 0x199c003815d016f 0x16bc00483170ef2 0x179c3e880b98002)))) (q (q (q (w 0x2162064c0e90002 0xe0422c8351066a 0xc5c240877906fe 0x1f421680030cce) (w 0x141c0e140f98a0e 0x3242ec882281ff 0x1d0c005800101d2 0x179c3e8400b8002)) (q (w 0x2c00080e90532 0x334407400b8012 0x30c13d85bb0d46 0x32606b875d0306) (w 0x208c22c81370ef1 0x60c226844f101a 0x121c0648848820f 0x35c3ae844d0306))) (q (q (w 0x1d0c00580e90012 0x55a064c001089e 0x1dfc0918257013a 0x111c076860d099e) (w 0x168c0408351089a 0x15bc2b882710826 0xe14415825b00da 0x203c34985810382)) (q (w 0xce407e8237080a 0x116405c87790ff2 0x3a4005844f04ea 0x1d72040c0010012) (w 0x56c3bc8163003e 0x3a40ae80811046 0x276227800b0002 0x422c885d0101))))) (q (q (q (q (w 0x100c21f85a28103 0x15fc36483050b36 0x22f42b0827c8217 0x704333850a8237) (w 0x43a091c1fb03e2 0x86c05785ad08e6 0x1dc09182170432 0x9041278723030e)) (q (w 0x42c34e8249061a 0x2b400f875d0572 0x208c2bf86c905c6 0x3a4004809d0102) (w 0x113c24b87430016 0x1d7203bc0c90002 0x20606180d7020e 0x43a180e90012))) (q (q (w 0x2be2bf87f6813b 0x326223844b0cc1 0x1f144078541015e 0x15fc32b85370002) (w 0x111c1eb8660815f 0x21240ea84870916 0x2bc41141078ff2 0x195c08380010ba6)) (q (w 0x42e988230afe 0x14402b85fa815f 0x7da028c339130a 0x17d40d981b50196) (w 0x17ec04a814d0152 0x15e3f281950336 0xcd4209835105f1 0x212403e80570236)))) (q (q (q (w 0x36c1c680510ff2 0x2bc0c38723049e 0x1814415894f041a 0xc1405682b903b6) (w 0x115c063853705c6 0x1a4c34c816308a6 0x195c364875d0d3a 0x15fc00f810b0ef2)) (q (w 0x242e9882303be 0x1d0c00587e501d2 0x27403b8001089e 0xebc4d8877880a3) (w 0x1d0c3e88189013e 0x1de000808080af 0x1de4391825704b5 0x904186814302de))) (q (q (w 0xae408d819503e2 0xb8c244844d0eba 0xdbc03683e3009a 0x23344a7812906d6) (w 0x1a4c34c82490c0a 0x1fe419c84050d3a 0x102c22780010cce 0x22e408d409580ee)) (q (w 0x17ec19f819b080a 0x115c07b80f5071a 0x1de415c80db08a6 0x61c0bd875d0e46) (w 0x43f2815d0306 0x113c0578094813f 0x256000874300ae 0x121c23184470cc1))))))) (q (q (q (q (q (q (w 0x2a63fc884903aa 0x14403b809f0129 0x2c074800900ae 0xb2028c0010e86) (w 0x84407402d8282 0xb4010c04d019a 0x30c44787f90d46 0x406b875d0306)) (q (w 0x15742e985b6805b 0x243438586a10bbe 0x1de417383390822 0x223c3fc8339005a) (w 0x1d740c180c31046 0xb6000800901ae 0x1d740168183007d 0x3a400480c301ae))) (q (q (w 0xb600080510e86 0xce401fc0b90ff1 0x1044350886d080a 0x41a026c0011046) (w 0x58c17186570622 0x77c3bc801f0eba 0x3a4005857f0d92 0x1d0c028802d009a)) (q (w 0x23ac20840578002 0x1c8c06d86b90c5e 0x58c1068057030e 0x1d7417180ad0572) (w 0x1f94004801f0d92 0x77c3bc857f0016 0x144016804d01d2 0x75202bc0010e86)))) (q (q (q (w 0x101203bc7f91092 0x27e19c8095894a 0x4bc280877f0495 0x25419a838106f6) (w 0x1dc03e83f30306 0x198404f87f91092 0x9d402b846108ba 0x13400580e90012)) (q (w 0x43a18051005a 0x113416983be805b 0x62406180d70eba 0x19842ce80e6809b) (w 0xce44248077023e 0x13409a8405087e 0xebc20886a110da 0x2401687d10312))) (q (q (w 0x125c3a1800b01d2 0x422016c00100a2 0x30c02886a30042 0xce406b875d0306) (w 0x243a180030ff2 0x174c42340038002 0x16041c28571099e 0xd54036880f05c6)) (q (w 0x20f4206812906a2 0x1014349882b119a 0x208c01f88230672 0x117c33040218002) (w 0x843a1403f88c6 0x86001800100a2 0x118422e85310cc1 0xf64226880d106e))))) (q (q (q (q (w 0x2bc1218554809b 0xe3432b85270a6e 0x4541e184610c92 0x112c0988661022e) (w 0x17ec2d1843f088e 0x4a40cd806d0b92 0x18a446689430236 0x1a7434986990c0a)) (q (w 0x199c3fc8339080a 0x15fc2cd80030fca 0x3dc1ec820d03fe 0x58c00482b901ea) (w 0x1d0c016804d0eba 0x3a40ef87790016 0xe3202bc0010042 0x4c433081170786))) (q (q (w 0x1f9421f84470896 0x27e2d1806c812b 0x5b408b84410261 0x27c0e0880f081a) (w 0x46c0cd85fb012a 0x1a4c30286291056 0x3a400484050d3a 0x25600580010fca)) (q (w 0xbe43bf88e1079d 0x1fe4424807d025e 0x36c04a83350672 0x58c02b81870e46) (w 0x3d4026875d0572 0xf643bc81ff01ee 0x2413a81df0afe 0x402887430016)))) (q (q (q (w 0x166c1858003005a 0x1f42001c0e90042 0x3a400180218892 0xe00087430016) (w 0x8dc01d80fd101d 0x441184590ef2 0x1504407402d889e 0x111c225815f0cc2)) (q (w 0x1b240ff85a3087e 0x166c2bf83d90cae 0x113c33387f9005a 0x21c0b6402d8002) (w 0x203c09984130106 0x150431480971056 0x100c330869d0d26 0x168c21f84470896))) (q (q (w 0xf6432b86c903fe 0x114c411859b0afe 0x1c8c3bc82b908b2 0x60c0c3817b0eba) (w 0x1f94004802d02ba 0xc40287430016 0x27422780e90002 0xdac19b8786805b)) (q (w 0x37429c86770db6 0xec40740518ba6 0x1f9424483e300a2 0x1460008823100a) (w 0x1a4c01d80dd101d 0x8dc028843f0806 0x115422c84510ef2 0x1fe422788051046)))))) (q (q (q (q (q (w 0x100a028c0010cce 0x52421f813110ee 0x1de42d182b902c6 0x56c36481ff0eba) (w 0x166c2bf83d9003e 0x116442e401f889e 0x20400f882300a2 0x2a200fc40b0002)) (q (w 0xb2028c74302f6 0x1d0c0058009003e 0x7e00080e90006 0xb617385d31129) (w 0x1fe402bc5d300cd 0x19e0ef83171046 0x19a02bc0571045 0x93c41440678002))) (q (q (w 0x203c3ae87230572 0x1c0ae8183030e 0x16bc02b87f90cce 0x4033877905ce) (w 0x212403e809080af 0x203c20683550ff2 0x195c1eb854107b6 0x198434984611056)) (q (w 0x10fc223844b0806 0x14bc3ae85a501ae 0x166c2bf83d9009a 0x43a180571046) (w 0x14403b803e80af 0x1d0c0bd87f91092 0x2400f8056807f 0x3a400188050016)))) (q (q (q (w 0x2c07480210002 0xa64001c0010e86 0x224411401f8012 0x1272010c44f08b2) (w 0x66413e85610a52 0xba4175812d0c92 0xe3404c8155029e 0x13c02a85fb0b92)) (q (w 0x181404b88270202 0x1aa4350862703b6 0x4d43f584430882 0x1d7400480d30fca) (w 0x5740c587230066 0xc078800b0632 0x1f440b287790042 0x14600080e9003e))) (q (q (w 0x1f44028839f1045 0x3a4000800b003e 0x15402e856c80a3 0x21b40808405009e) (w 0x1aa43508627012e 0x34c09a87eb0886 0x24028804f81e2 0xcc3ae80030fca)) (q (w 0xc640ae818b0e46 0x5943bc80210016 0x4074801f0fa2 0xc2f180e88007) (w 0x14600387ca8017 0x15639481210e55 0xdac1ff83e70221 0xa02bc6930cee))))) (q (q (q (q (w 0x15a02ec0e9014e 0xce40b98355119a 0x1bc01a873b0e7a 0x35c005800300ba) (w 0x115400480d3000a 0x1e94243405788a2 0x212402a80eb011a 0x4227845900ae)) (q (w 0x34c005800301d2 0x1cf202ac00901ae 0xa402bc0a7006a 0x34c005800301d2) (w 0x1562e980550012 0x1e9424b856501cd 0x2124075817d0b1a 0x19e089873880bb))) (q (q (w 0xc000805500ba 0x35c2d7800b01d2 0x1ea02ac00901a6 0x29c037873b0672) (w 0x15414c805706aa 0x2407480030016 0x1ee42488a080ab 0x1ea040c13f0989)) (q (w 0xc00480010532 0x46202ac0550016 0x1a842c9886d104e 0x123c19c878300c2) (w 0x3942c9811880c3 0x1e32041c86d104e 0x1b2c29982fb0a76 0xce424780610106)))) (q (q (q (w 0x192043c0d906aa 0x140e6808700de 0x1b2c300400580ae 0x123c35380830cf2) (w 0x1c5c39d40658672 0x14032806f1012 0x212002c05706aa 0x3cc2e486cb0c72)) (q (w 0x1840cd808301de 0x34c38d8339091e 0xa64002406186aa 0x3a4001800b00aa) (w 0x403d40058012 0xa64002800b0006 0x19439d40058012 0xd54053806f00b6))) (q (q (w 0x156000807b00ae 0x15e24783390105 0x15600580550011 0x12c191859f0649) (w 0x1d4a025c2d3030a 0x28c3b7405b80c6 0x11dc08e40858856 0x7141d785c511de)) (q (w 0x18c3fe859b0aee 0x20c32e816c810f 0x110435486a1012e 0x1044207805b0886) (w 0x3c422c804b026a 0x14e404287d7091e 0x1bc450850902fe 0x24069800b098a))))))))) (q (q (q (q (q (q (q (q (w 0x20e037877080b7 0x1d540ae804f0e39 0x20c03783190316 0x1a8443682530126) (w 0x15c1698355081a 0x15e1aa840d0d42 0xc9418e853900f1 0x10fc02b85a90b3e)) (q (w 0x21b445d870b0806 0x103435086a5121a 0x20a02bc35501a6 0x28c0e6876b00c2) (w 0x2402d805708b2 0x21ba02bc00b00aa 0x1f1c262805b80c2 0x7342c180570f86))) (q (q (w 0x2c02a800900c6 0x3c419c810480af 0x62c3b984e90e3e 0x20400d809b098a) (w 0xc6200dc0350f96 0x18604388a108de 0x60412c846f0ab5 0x19426285051012)) (q (w 0x6c069806106aa 0x1f0c02d87c680c3 0x6c02b84c500c2 0x1540e6858300c6) (w 0xbca00dc0090016 0xf7436440558656 0xc3a02bc59b0b86 0xce4353401b8036)))) (q (q (q (w 0x16a030c80100b7 0x1fd43ac8801019e 0x10ac02581750e7e 0x145417e830f03c6) (w 0x6c3e685e50a32 0xabc4aa401b8af6 0x178c2c5404b84c6 0x6e2bd801b09a2)) (q (w 0x16e13485810bf9 0x400180590f4d 0x108c02d40658036 0x12ac0d684ae80b7) (w 0x62418c830e80df 0x1e600d87430bce 0x16a040c189075d 0x6ac257405b8926))) (q (q (w 0x13c43974083868e 0x38c128831c810b 0x2262d780878076 0x23607182710699) (w 0xb0419287e100ea 0x1cec24980490112 0x1ce404284d109ca 0x1d603280790e7a)) (q (w 0x76421d82451105 0x97c02b854303ca 0x1cec19582f30d92 0x1d43a3857d09ca) (w 0x1d603c80650e7a 0x802042c29f0055 0x9bc1a6408989e2 0x7040fc83250626))))) (q (q (q (q (w 0x7e2048c4d1063e 0x11240424093864a 0x1eaa03ac07500f2 0xcb4037408589e2) (w 0x10ec00a80170022 0xeec02a86c900ae 0x2142be884b1106 0x4626880890926)) (q (w 0x1540ec854304bd 0x460088089010a 0xaa00ac5430991 0x5e03c806509e2) (w 0x1a5c2498049010d 0x7ca02ac5af09a2 0x69402483250fc2 0x22fa037c493057a))) (q (q (w 0x134402a806f018a 0x19400b807500f2 0x1ecc03e809280ab 0xb0416687e10e62) (w 0x134400b805505a2 0x1e8200bc07500ca 0x1cf43db84f1018a 0x1d403c8065002e)) (q (w 0x2140c4861e802f 0x1e8202ac0110112 0x15602a808589e2 0x20606280810f81) (w 0x152043c07d03f1 0x1d400b82270102 0x194277807900ca 0x69c055401780f2)))) (q (q (q (w 0x1f840494055868e 0x5e2f3801680cb 0x13c43d1807d0121 0x2054000880b0e7e) (w 0x179c00b87f50036 0x19603e806480eb 0xb0403284f10f45 0x1cfc3fa807505a2)) (q (w 0x205400084d11016 0x4277801b002e 0x5e00d8017102a 0x5c03c84d90001) (w 0x19611980a4802f 0x6c00b80fb0289 0x1e62d7800680eb 0x1e4040c2e11045))) (q (q (w 0x203c3fc80750f4e 0x38c1a640758036 0x1e613481c10c82 0x1d43de80590f4e) (w 0x4aa03ac01b101e 0x3ec00d8075059a 0x2340354089802e 0x1f841928093004a)) (q (w 0xb0404487a70a02 0x203c3fc807505a2 0x3ec09540258036 0x1d600d806b802e) (w 0x13a012c5e70049 0x11643ae872309a6 0x214c0ae80330316 0xc3f280170632)))))) (q (q (q (q (q (w 0x2012019c01b102a 0xcc3de80d509a6 0x205402c87a70006 0x1643d380810036) (w 0x6c3fc85e70036 0xb340354025804a 0x1e9a019c01b004a 0x76416880330046)) (q (w 0x212012c01b004a 0x1c3db40118022 0x16bc01582a10f66 0x212019c00109b2) (w 0x16e268879f00b6 0x16c37d80790ffd 0x427284d90066 0xb8411040338552))) (q (q (w 0x4600084d90022 0x134434d806f1025 0x1364008805b05c2 0xaa4019800109ca) (w 0xaa008c017004a 0xaa416881d90046 0x4600b80250022 0xd841978271051d)) (q (w 0xec42c081c105ea 0x13643db80550076 0x415087b30d2e 0x176c012801706be) (w 0x139400040118022 0x136402d4023804a 0xce26c87fe8057 0x8c01586fb00f2)))) (q (q (q (w 0x400b80110552 0x4600882cd004a 0x8e40a84e70005 0x1d743918021009d) (w 0xdc0c5815d10a6 0x1d43d380230632 0x5c00d87e50f7a 0x13bc00040178022)) (q (w 0x179c00880170043 0x8e0d280c0802f 0x201426b8079101d 0x1e9c00184d10046) (w 0xb34008836900b2 0x5e00d8815002e 0x5a011c4db101d 0x142008c0110042))) (q (q (w 0x4278879709b2 0x1f1c2d7801b0fa2 0x1f8400a40178022 0x240a00ac57d0416) (w 0x15d41fc86e30686 0x12416a801504e6 0x15f424980550c8a 0x13643e487cb01fe)) (q (w 0x5c3ea859b09ca 0x13c43cb84ef0f8e 0x443e8800109a2 0x1940f940118036) (w 0x5e37d87b1037a 0x152a00dc24d12b1 0x15c00d402185fe 0xe04260837a8037))))) (q (q (q (q (w 0x256422e866107e6 0x15f42ec86c900ae 0xae0b58486804b 0x1d74391844d0dd1) (w 0x59c0b181691092 0x5aa01bc7f902ba 0x14b42d185c500ae 0x166c44485a5040a)) (q (w 0x10f41b3404f8bb2 0x9a432a4051817e 0x15e213829680ab 0xa202dc32902d9) (w 0x58435c402989b6 0x1ae26b872c80cb 0x12037c5d905f1 0x134400240758fea))) (q (q (w 0x178c08984c50fea 0x1d203cc30f0022 0x4203ac4d10a12 0x146403040818532) (w 0x134428280050a2a 0xc3c03c80110032 0xb622c802c8033 0x19a030c4090975)) (q (w 0x1ea03cc41d0832 0x6420e84190bc6 0x1d0c20e80808033 0x8203dc0190f7a) (w 0x201401184930092 0x1ec18b87f909ce 0x44187801f09a2 0x203a010c019102a)))) (q (q (q (w 0x139c26987f9000e 0x6440a8011003e 0x1c05b4023861e 0xda433380f9006e) (w 0x22aa003c8230022 0xec2a28363047a 0xa440788a30762 0x20142e980070ff2)) (q (w 0x4441184590046 0x1de403d830f0f7a 0x92003c0190042 0x84405681b10062) (w 0x203c0e088dd03f2 0x86268849709a6 0x2374011c3cf06fd 0x1dfc0d0804f08f2))) (q (q (w 0x4bc1ec804d0cce 0x1f42168021100a 0x15fc2ec859b09a2 0x124c02483d88043) (w 0x136c273880f100a 0x8626880210ff2 0xc3c03d801f000e 0x441858019102a)) (q (w 0x134c1a2880e800f 0x2054187801f004b 0xc600c80070022 0x1c1b48013061d) (w 0x17a01bc0190062 0x124c18781a5011e 0x208c2e98029101e 0xed440740298ff2))))))) (q (q (q (q (q (q (w 0x7c37d84db0f62 0xa422c8779061e 0x9a44118011102a 0x1fe40188805000e) (w 0x9a014c019006e 0x69415b80b5120a 0x1ec421a40278926 0x7041478305015a)) (q (w 0x15fc00984d3101e 0x7c014800704d2 0x6440a8011061e 0x2014013880e8027) (w 0xda426884e709b6 0xc3c00f8013004f 0x6440a8011000e 0x4e08f802a800f))) (q (q (w 0x4c064846111e1 0x4e2ec87f900ee 0xc3c20b86210ff1 0x1c20c841d0e86) (w 0x12c0bc401f8032 0x160446e883d0cb2 0x198c33285010382 0xa6288830d101e)) (q (w 0xae4173824f0ba6 0x6243ae87230fa2 0x7c0ae8183030e 0x1f401f877908b2) (w 0x1d0c20c87f9061e 0x1ef44118007083a 0x93c014401f8032 0x61c3ae87230572)))) (q (q (q (w 0xb9c310815d0306 0x1f418b877908b2 0x17342f387d10f7a 0x10743a18417003e) (w 0xc3c00384190ff2 0x201200fc0191046 0x9d40688039004a 0x10743a18815003e)) (q (w 0x6400384190ff2 0x1f4470401f861e 0xf3c254810c804b 0xa62bf807d001a) (w 0x21d41e781bf04c1 0x6240c3807d0052 0x7fc03740298afe 0x15fc03e83d9084a))) (q (q (w 0x15fc2cd800d079e 0x61c0c485d9004a 0x1fe4187801f0026 0x105c20e87430832) (w 0x192006c019000e 0xae31188cd00c2 0x17cc49f809907a5 0x1b440ed806501ee)) (q (w 0x154402d867b0da6 0x126c220819b0a9a 0x1b041868407093e 0x113c01586630d26) (w 0xdd40d781b30906 0x1bc14982e3066a 0xf3c05880bb0036 0x1dfc07681ff041a))))) (q (q (q (q (w 0xa4006812f07b2 0x205440280db091e 0x5742cd807d0fca 0x1c8c127857f0042) (w 0x1d7415c8025101e 0x176401f87790306 0x61c0c487bd0fa2 0x1fe4187801f0026)) (q (w 0x105c20e87430832 0x8a006c019000e 0x13c09784790efe 0x15fc012800d0a0e) (w 0x166c3fc830f00fa 0x6240c185d9030e 0x105c20c801f0026 0x64003841d0e86))) (q (q (w 0xc3c00f85d9003a 0x64003841d0e86 0x3606180b2800f 0x24009c4d10989) (w 0x178c18780d30f72 0x4c0024019800e 0x442f180190e7e 0x4e1878079061e)) (q (w 0x35c002854701cd 0x38426885050aca 0x10bc3ed88f30e2e 0x4c00380110bc6) (w 0x178c02e4019861e 0x10640a5854901ae 0x4c07d8019082e 0x4e18781cd000e)))) (q (q (q (w 0x44185800d000d 0x1d4006c0130d22 0x1b2a00cc30f0022 0x200403583390fb2) (w 0x134400285171016 0x14c01a8019001a 0x4c00885e300c6 0x29c033400d861e)) (q (w 0xc3c006841d0832 0xec2a28362801b 0x8435183b11146 0x136c40784e7100a) (w 0x1d740c1888f0ff2 0xc2c069874301ae 0x30c18788150006 0x343de8011000e))) (q (q (w 0x1c06188c08027 0x4bc3fc40198026 0x6402080270037 0x1c06180030026) (w 0xe0068815061e 0x107420c801b0e85 0x30c187800d0006 0xa940084003800e)) (q (w 0x1fca003c0030836 0x1ffa006c4eb09aa 0x3600687f109be 0x1a5a009c4e50065) (w 0x420d80110536 0x4c00383450006 0x52009c0030002 0x2b41a6857104de)))))) (q (q (q (q (q (w 0x1f7400840158382 0x21a00cc0030836 0x13bc00a87b30142 0x13643db40158536) (w 0x1241ed80148037 0x124c1d888a30382 0x4268841b0022 0x5600380130006)) (q (w 0x6400a829b0035 0xc20d80110002 0x42688016802b 0x4c00a81a50006) (w 0x1f439e4017800e 0x2d415384d90fe6 0x1c268841b0022 0x427780150026))) (q (q (w 0x1fca001c0170006 0x51c039400789b2 0x160430d40118382 0xcbc33740138382) (w 0x4426240158666 0x13bc003401189fe 0xd542108170800f 0x1543b18642802f)) (q (w 0xd140068681034a 0xc94184400d89a2 0x1b4149823104de 0x1d8c03880148033) (w 0x5609d81c103ee 0x18a00dc4d10001 0x8e41bc401d8bd2 0x1bea00fc4cb098e)))) (q (q (q (w 0xa8431e8653008e 0xc32640218552 0x9628287da8047 0x62013c0030f7d) (w 0x124c02281f90716 0x87c14040198b02 0x9a424981a9095a 0x124c0d480df09f2)) (q (w 0x249415589a68053 0xac4492402b817a 0x124c2c0802b0aea 0xa4105402b84d2) (w 0x260c015800f038e 0x87c143400f8b02 0xa2a014c1a9095a 0xae0d58083005e))) (q (q (w 0x132c00f81c9072d 0x124c2c0802b02a2 0x82a00fc00f04d2 0xa41438495058a) (w 0x12bc256802f0692 0x72419781ab0106 0x160426484c7014a 0xa600782690926)) (q (w 0x2b402887b100fd 0x7c3a5859b0a86 0xa413484930846 0x724432866a803f) (w 0x193413484930b02 0x124c015801f001e 0x1ada007c01b04d2 0xe1403681f904de))))) (q (q (q (q (w 0x704280801500fa 0x1f4216837e802b 0x3600687b28037 0x1cea00fc0030e89) (w 0x137c275873d001e 0x3e15387dd0e72 0xa6c00784ef0019 0x204426a8806801b)) (q (w 0xc187800d002a 0x1d8c011400d8002 0x9c02a8681034a 0xc3c14d84d1001a) (w 0xc15387450002 0x20b405d8020801b 0x206c144828109fa 0xc940f981fb0086))) (q (q (w 0xc3c0d284d1057a 0x5600187d2801f 0x3e0068001001e 0x3c00080030d59) (w 0xc40f400f803e 0x3400a400f801e 0x1aac36c830e801b 0x4c4568018802b)) (q (w 0x134400384930382 0x62427a8015061e 0x6000800f001a 0x1e21380d30fc5) (w 0x12006c4190559 0x20fc20b87fb09b6 0x131444c803d1022 0x1ea440c857b0022)))) (q (q (q (w 0x1a843658016801f 0x3cc00380570336 0x2424787e90e8a 0x32003c7a91032) (w 0x20940618791106a 0x1f4c00387170d9a 0x1fec3d48819000a 0x14144088069100e)) (q (w 0x3c268850909fe 0x1ac40340058f52 0x2c35280251176 0x1e40c84db0f06) (w 0x1dec1b686c30059 0x1fec00e83170fa6 0x20944088539000e 0x1ea421787170206))) (q (q (w 0x10ac44d4007800a 0x34c0bb400d8f52 0x1a84005800910da 0x1fec40c878309b6) (w 0x2400888108013 0x1c00687450f52 0xd441804007800a 0x1dec1b6801b005a)) (q (w 0x142404583170902 0x20fc20e874500d2 0x20444838825000a 0x1ea400384170206) (w 0x1643d48007031a 0x140008820800b 0x6 0x0)))))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4142,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1062 85),(R u42 (R Z2139 u41 41) 42),Z3335⟩,⟨Z191,(R (R Z1336 u92 92) u122 122),(R u112 Z2481 112),Z3661⟩,⟨Z587,(R u91 Z1592 91),Z2683,Z3880⟩,⟨Z815,Z1870,(R u121 (R u91 Z3040 91) 121),Z3983⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4165 u62 62),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1112 85),(R u43 Z2232 43),Z3432⟩,⟨Z372,(R u28 Z1410 28),(R Z2567 u58 58),Z3718⟩,⟨(R Z668 u69 69),(R Z1657 u92 92),(R u101 (R u85 Z2745 85) 101),Z3913⟩,⟨Z922,(R u101 (R Z1904 u69 69) 101),(R u121 Z3144 121),Z4027⟩⟩,⟨⟨(R u1 Z104 1),Z1182,(R u42 Z2336 42),Z3512⟩,⟨(R Z455 u75 75),Z1530,Z2626,Z3775⟩,⟨Z724,Z1735,Z2849,Z3935⟩,⟨(R u91 Z971 91),Z1957,Z3258,Z4049⟩⟩,⟨⟨Z161,(R Z1232 u120 120),(R u112 Z2416 112),Z3613⟩,⟨Z491,Z1551,Z2656,Z3829⟩,⟨Z779,Z1801,(R u57 Z2927 57),Z3960⟩,⟨Z1019,Z2009,(R u112 Z3300 112),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4147,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1073 85),(R u43 Z2179 43),Z3352⟩,⟨Z284,(R (R Z1340 u92 92) u122 122),(R u112 Z2485 112),Z3670⟩,⟨(R (R Z612 u75 75) u92 92),Z1603,Z2693,Z3884⟩,⟨(R u112 Z822 112),(R u37 Z1879 37),(R Z3099 u122 122),Z4001⟩⟩,⟨⟨(R u65 Z66 65),(R u21 Z1140 21),(R u42 Z2239 42),Z3454⟩,⟨Z402,(R u28 Z1414 28),Z2586,Z3724⟩,⟨Z678,(R u37 (R u1 Z1672 1) 37),(R u56 Z2766 56),Z3918⟩,⟨Z927,(R u37 Z1910 37),(R Z3207 u122 122),(R Z4032 u62 62)⟩⟩,⟨⟨(R u65 Z130 65),Z1199,Z2365,Z3524⟩,⟨(R u42 Z466 42),Z1537,Z2642,Z3784⟩,⟨Z737,Z1757,(R Z2855 u120 120),Z3940⟩,⟨(R u91 Z982 91),(R u37 Z1969 37),Z3262,Z4071⟩⟩,⟨⟨Z176,(R u121 (R u91 Z1265 91) 121),(R u112 Z2462 112),Z3619⟩,⟨Z502,Z1569,(R u56 Z2660 56),Z3854⟩,⟨Z785,Z1818,(R u121 Z2937 121),Z3966⟩,⟨Z1027,(R u56 Z2027 56),(R u112 Z3309 112),(R Z4099 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4152 u62 62),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1103 85),(R (R u43 (R Z2193 u41 41) 43) u59 59),Z3401⟩,⟨(R Z298 u69 69),(R (R u91 (R Z1390 u75 75) 91) u92 92),Z2511,Z3689⟩,⟨(R Z617 u92 92),Z1636,(R Z2698 u120 120),Z3900⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1890 101),(R (R Z3104 u92 92) u122 122),(R Z4013 u62 62)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1157 85),Z2269,Z3467⟩,⟨Z406,(R u85 Z1488 85),(R Z2592 u122 122),Z3746⟩,⟨Z694,(R u101 (R u65 Z1703 65) 101),Z2799,Z3923⟩,⟨(R Z934 u81 81),(R u101 Z1932 101),Z3225,Z4037⟩⟩,⟨⟨Z148,Z1213,(R u43 Z2394 43),Z3543⟩,⟨(R u42 Z474 42),Z1541,Z2647,Z3791⟩,⟨Z747,Z1765,(R u56 Z2873 56),Z3946⟩,⟨(R u28 Z994 28),(R u37 Z1974 37),Z3271,Z4076⟩⟩,⟨⟨Z181,(R u121 (R u91 Z1277 91) 121),(R u112 Z2470 112),Z3637⟩,⟨(R u43 Z519 43),Z1582,(R u56 Z2665 56),Z3861⟩,⟨Z794,Z1843,(R u121 Z2943 121),Z3973⟩,⟨(R Z1036 u92 92),(R u112 Z2046 112),Z3321,Z4106⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z4158 u62 62),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1108 85),(R u43 (R u42 Z2225 42) 43),Z3424⟩,⟨Z309,(R u28 Z1406 28),Z2547,Z3712⟩,⟨Z645,Z1647,(R u37 (R u21 Z2719 21) 37),Z3905⟩,⟨Z901,(R u101 Z1895 101),(R Z3129 u62 62),Z4020⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1168 85),(R Z2299 u41 41),Z3505⟩,⟨(R u65 Z437 65),Z1512,(R Z2616 u59 59),Z3756⟩,⟨Z718,(R u42 Z1726 42),(R u56 Z2811 56),Z3928⟩,⟨(R u91 Z967 91),(R u101 Z1938 101),(R Z3236 u59 59),Z4044⟩⟩,⟨⟨Z157,Z1222,(R u43 Z2401 43),Z3564⟩,⟨(R u42 Z479 42),Z1545,(R u56 Z2652 56),Z3823⟩,⟨(R Z773 u75 75),(R u43 Z1782 43),(R u56 Z2884 56),Z3955⟩,⟨(R u28 Z1007 28),(R u101 Z1995 101),(R u112 Z3293 112),Z4080⟩⟩,⟨⟨Z185,(R u28 Z1299 28),(R u112 Z2476 112),Z3653⟩,⟨(R Z533 u27 27),(R u91 Z1586 91),Z2676,Z3866⟩,⟨Z809,Z1865,(R u121 Z3027 121),Z3978⟩,⟨(R Z1040 u92 92),(R u121 Z2109 121),Z3326,Z4111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4143,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1064 85),(R (R u42 (R Z2140 u41 41) 42) u58 58),Z3337⟩,⟨Z258,(R (R Z1337 u92 92) u122 122),(R u112 Z2482 112),Z3663⟩,⟨Z602,(R u91 Z1596 91),Z2687,Z3881⟩,⟨(R u112 Z816 112),(R u37 Z1873 37),Z3052,Z3987⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4166,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1129,(R u43 Z2233 43),Z3433⟩,⟨Z379,(R u28 Z1411 28),Z2571,Z3719⟩,⟨(R Z669 u69 69),(R Z1658 u92 92),(R u101 (R u85 Z2746 85) 101),Z3915⟩,⟨Z923,(R u37 Z1906 37),Z3155,Z4028⟩⟩,⟨⟨(R u65 Z117 65),(R u56 Z1191 56),(R u42 Z2347 42),Z3515⟩,⟨Z459,Z1532,Z2630,Z3776⟩,⟨Z731,Z1750,Z2850,Z3937⟩,⟨Z972,Z1958,Z3259,Z4065⟩⟩,⟨⟨Z162,Z1235,(R u112 Z2417 112),Z3614⟩,⟨Z496,Z1553,Z2657,Z3830⟩,⟨Z780,(R Z1813 u107 107),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3961⟩,⟨Z1021,Z2011,(R u112 Z3302 112),Z4094⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4148,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u43 Z2188 43),Z3355⟩,⟨Z287,(R u91 Z1385 91),(R u112 Z2486 112),Z3675⟩,⟨(R (R Z614 u75 75) u92 92),Z1606,(R Z2694 u120 120),Z3885⟩,⟨(R u112 Z823 112),(R u37 Z1882 37),(R (R Z3100 u92 92) u122 122),Z4003⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1142 21),(R u112 Z2266 112),Z3458⟩,⟨Z403,(R u85 Z1475 85),(R Z2588 u122 122),Z3733⟩,⟨Z679,(R u37 (R u1 Z1678 1) 37),(R Z2778 u62 62),Z3919⟩,⟨Z929,(R u37 Z1911 37),(R Z3209 u122 122),Z4033⟩⟩,⟨⟨(R Z139 u75 75),(R u56 Z1200 56),(R u112 Z2369 112),Z3525⟩,⟨(R u42 Z469 42),Z1538,Z2644,Z3786⟩,⟨Z743,(R Z1760 u106 106),(R Z2856 u120 120),Z3941⟩,⟨(R Z985 u81 81),(R u37 Z1970 37),Z3263,Z4072⟩⟩,⟨⟨Z177,(R u121 Z1268 121),(R u112 Z2465 112),Z3620⟩,⟨(R Z507 u106 106),Z1573,Z2661,Z3858⟩,⟨Z788,Z1839,(R u121 Z2938 121),Z3967⟩,⟨Z1028,(R u56 Z2030 56),Z3317,(R Z4100 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4153,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1104 85),(R (R u43 (R Z2194 u41 41) 43) u59 59),Z3410⟩,⟨Z300,(R (R u91 (R Z1391 u75 75) 91) u92 92),(R u121 Z2516 121),Z3707⟩,⟨Z619,Z1640,Z2700,Z3901⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1891 101),Z3105,Z4015⟩⟩,⟨⟨Z88,(R u85 Z1159 85),(R (R Z2273 u106 106) u107 107),Z3488⟩,⟨(R u1 Z408 1),Z1496,(R Z2593 u122 122),Z3749⟩,⟨Z697,(R u101 (R u65 Z1704 65) 101),(R Z2802 u120 120),Z3925⟩,⟨Z936,(R u101 Z1934 101),(R Z3232 u59 59),Z4038⟩⟩,⟨⟨Z150,Z1216,(R u43 Z2395 43),Z3555⟩,⟨(R u42 Z475 42),Z1542,(R u56 Z2648 56),Z3792⟩,⟨Z748,(R u43 Z1770 43),(R u56 Z2880 56),Z3949⟩,⟨Z995,Z1983,(R u56 Z3273 56),(R Z4077 u62 62)⟩⟩,⟨⟨Z182,(R u121 Z1280 121),(R u112 Z2472 112),Z3644⟩,⟨(R u43 Z521 43),Z1583,(R u56 Z2666 56),Z3862⟩,⟨Z804,Z1844,(R u121 Z2944 121),Z3974⟩,⟨(R Z1037 u92 92),(R u112 Z2048 112),Z3322,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4159 u62 62),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1109 85),(R u43 (R u42 Z2226 42) 43),Z3425⟩,⟨Z332,(R u28 Z1407 28),(R Z2562 u58 58),Z3713⟩,⟨Z647,(R Z1653 u92 92),(R u37 (R u21 Z2720 21) 37),Z3906⟩,⟨Z903,(R u101 Z1896 101),(R u121 Z3132 121),Z4021⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1169 85),(R u101 Z2304 101),Z3508⟩,⟨(R u65 Z440 65),Z1514,(R Z2618 u59 59),Z3763⟩,⟨Z719,(R u42 Z1727 42),(R u56 Z2813 56),Z3932⟩,⟨Z968,(R u101 Z1939 101),(R Z3237 u59 59),Z4045⟩⟩,⟨⟨Z158,Z1225,(R Z2406 u48 48),Z3569⟩,⟨Z480,Z1546,(R u56 Z2653 56),Z3826⟩,⟨(R Z775 u75 75),(R u43 Z1785 43),(R u56 Z2885 56),Z3956⟩,⟨Z1012,(R u101 Z1996 101),Z3294,Z4087⟩⟩,⟨⟨Z186,(R u28 Z1302 28),(R u112 Z2477 112),Z3654⟩,⟨Z565,Z1587,Z2677,Z3868⟩,⟨(R u112 Z810 112),Z1866,(R u121 (R u91 Z3029 91) 121),(R Z3979 u62 62)⟩,⟨(R Z1041 u92 92),(R (R Z2112 u106 106) u107 107),Z3327,(R Z4112 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4145,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1066 85),(R (R u42 (R Z2141 u41 41) 42) u58 58),Z3339⟩,⟨Z261,(R (R Z1338 u92 92) u122 122),(R u112 Z2483 112),Z3665⟩,⟨Z604,(R u91 Z1597 91),Z2688,Z3882⟩,⟨(R u112 Z819 112),(R u37 Z1874 37),(R (R Z3073 u58 58) u59 59),Z3990⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4167 u62 62),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1131 21),(R u42 Z2237 42),Z3436⟩,⟨Z400,(R u28 Z1412 28),Z2574,Z3721⟩,⟨(R Z670 u69 69),Z1659,Z2753,(R Z3916 u62 62)⟩,⟨Z924,(R u37 Z1907 37),(R Z3205 u122 122),Z4029⟩⟩,⟨⟨(R u65 Z118 65),(R u56 Z1192 56),(R (R Z2353 u48 48) u62 62),Z3519⟩,⟨(R u42 Z463 42),Z1533,Z2636,Z3780⟩,⟨Z735,Z1751,Z2851,(R Z3938 u62 62)⟩,⟨(R u91 Z979 91),(R u37 Z1959 37),Z3260,Z4066⟩⟩,⟨⟨Z172,(R u57 Z1245 57),(R u112 Z2418 112),Z3615⟩,⟨Z497,Z1557,(R u56 Z2658 56),Z3833⟩,⟨Z782,(R Z1815 u107 107),(R u121 Z2935 121),Z3963⟩,⟨Z1022,(R u56 Z2017 56),Z3303,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4149,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1076,(R (R u43 (R Z2191 u41 41) 43) u59 59),Z3357⟩,⟨Z288,(R (R u91 (R Z1388 u75 75) 91) u92 92),(R u112 Z2487 112),Z3680⟩,⟨(R (R Z615 u75 75) u92 92),Z1630,(R Z2695 u120 120),Z3895⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R Z1888 u5 5) 37),(R (R Z3101 u92 92) u122 122),Z4006⟩⟩,⟨⟨(R u65 Z69 65),Z1154,(R u112 Z2267 112),Z3460⟩,⟨Z404,(R u85 Z1478 85),(R Z2589 u122 122),Z3737⟩,⟨Z681,(R u101 (R u65 Z1692 65) 101),Z2796,Z3920⟩,⟨(R Z930 u81 81),(R u37 Z1913 37),(R Z3210 u122 122),Z4035⟩⟩,⟨⟨Z141,(R u56 Z1201 56),(R u112 Z2371 112),Z3536⟩,⟨Z471,Z1539,Z2645,Z3787⟩,⟨Z745,(R Z1762 u106 106),(R u56 Z2861 56),Z3943⟩,⟨Z989,(R u37 Z1971 37),Z3264,Z4073⟩⟩,⟨⟨Z178,(R u121 Z1271 121),(R u112 Z2467 112),Z3632⟩,⟨(R Z510 u106 106),(R Z1574 u27 27),Z2662,Z3859⟩,⟨Z789,Z1841,(R u121 Z2939 121),Z3968⟩,⟨Z1031,(R Z2033 u48 48),Z3318,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4156,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1106 85),(R (R u43 (R Z2196 u41 41) 43) u59 59),Z3412⟩,⟨Z305,(R (R u91 (R Z1392 u75 75) 91) u92 92),(R Z2537 u81 81),Z3708⟩,⟨Z621,Z1641,(R u37 (R u21 Z2710 21) 37),Z3903⟩,⟨Z883,(R u101 Z1892 101),(R u57 Z3117 57),Z4017⟩⟩,⟨⟨(R u1 Z89 1),(R u85 Z1166 85),(R u37 Z2278 37),Z3500⟩,⟨(R u1 Z420 1),Z1500,Z2594,Z3752⟩,⟨Z702,Z1712,(R Z2803 u120 120),Z3926⟩,⟨Z955,(R u101 Z1936 101),(R Z3233 u59 59),Z4042⟩⟩,⟨⟨Z152,Z1219,(R u43 Z2399 43),Z3560⟩,⟨(R u42 Z477 42),Z1543,Z2649,Z3810⟩,⟨Z749,(R u43 Z1773 43),(R u56 Z2881 56),Z3953⟩,⟨(R u28 Z1003 28),(R u101 Z1986 101),(R u56 Z3282 56),Z4078⟩⟩,⟨⟨Z183,Z1288,(R u112 Z2473 112),Z3645⟩,⟨(R u43 Z525 43),(R u91 Z1584 91),Z2667,Z3863⟩,⟨(R u112 Z807 112),Z1856,(R (R u121 Z2945 121) u122 122),Z3975⟩,⟨Z1038,(R u112 Z2052 112),Z3323,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4160,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1110 85),(R u43 (R u42 Z2227 42) 43),Z3427⟩,⟨(R Z349 u69 69),(R u28 Z1408 28),(R Z2563 u58 58),Z3715⟩,⟨Z650,(R Z1654 u92 92),(R u101 (R u85 Z2736 85) 101),Z3910⟩,⟨Z904,(R u101 Z1898 101),(R u121 Z3137 121),Z4022⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1170 85),(R u101 Z2320 101),Z3509⟩,⟨(R u65 Z441 65),Z1527,(R Z2619 u59 59),Z3773⟩,⟨Z720,(R u42 Z1729 42),(R u56 Z2814 56),Z3933⟩,⟨Z969,(R u101 Z1940 101),Z3241,Z4047⟩⟩,⟨⟨Z159,(R Z1230 u120 120),(R u112 Z2411 112),Z3570⟩,⟨Z486,Z1547,(R u56 Z2654 56),Z3827⟩,⟨Z777,Z1788,(R u57 Z2923 57),Z3958⟩,⟨Z1016,(R u101 Z1998 101),(R u112 Z3296 112),Z4088⟩⟩,⟨⟨Z187,(R Z1313 u58 58),(R u112 Z2478 112),Z3656⟩,⟨(R u28 Z568 28),Z1588,Z2681,Z3871⟩,⟨(R u112 Z812 112),Z1868,(R u121 Z3036 121),Z3980⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u42 Z2135 42),Z3328,Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4146 u62 62),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1068 85),(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3341⟩,⟨Z262,(R Z1339 u122 122),(R u112 Z2484 112),Z3668⟩,⟨Z606,(R u91 Z1598 91),Z2689,Z3883⟩,⟨(R u112 Z821 112),(R u37 Z1878 37),Z3095,Z3993⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1133 21),(R u42 Z2238 42),Z3439⟩,⟨Z401,(R u28 Z1413 28),Z2580,Z3722⟩,⟨Z671,(R u37 (R u1 Z1666 1) 37),(R u56 Z2765 56),Z3917⟩,⟨Z925,(R u37 Z1908 37),(R Z3206 u122 122),Z4031⟩⟩,⟨⟨(R u65 Z126 65),(R u56 Z1197 56),(R u112 Z2358 112),Z3521⟩,⟨Z465,Z1536,Z2641,Z3782⟩,⟨Z736,Z1754,(R Z2854 u120 120),Z3939⟩,⟨(R u91 Z980 91),(R u37 Z1960 37),Z3261,Z4067⟩⟩,⟨⟨Z175,(R Z1256 u27 27),(R Z2434 u107 107),Z3617⟩,⟨Z499,Z1563,(R u56 Z2659 56),Z3835⟩,⟨Z783,(R Z1817 u107 107),(R u121 Z2936 121),Z3964⟩,⟨Z1025,(R u56 Z2023 56),(R u112 Z3306 112),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4151,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1080 21),(R u43 (R Z2192 u41 41) 43),Z3394⟩,⟨(R Z296 u69 69),(R (R u91 Z1389 91) u92 92),(R u57 Z2490 57),Z3686⟩,⟨(R (R Z616 u75 75) u92 92),Z1634,(R Z2696 u120 120),Z3897⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1889 101),(R (R Z3102 u92 92) u122 122),Z4011⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1156 85),(R u112 Z2268 112),Z3463⟩,⟨Z405,(R u85 Z1481 85),(R Z2591 u122 122),Z3742⟩,⟨Z684,(R u101 (R u65 Z1698 65) 101),Z2797,Z3922⟩,⟨(R Z932 u81 81),Z1931,Z3211,Z4036⟩⟩,⟨⟨Z146,(R u56 Z1202 56),Z2382,Z3539⟩,⟨(R u42 Z472 42),Z1540,Z2646,Z3789⟩,⟨Z746,(R Z1763 u106 106),(R u56 Z2862 56),Z3944⟩,⟨(R u28 Z991 28),(R u37 Z1972 37),(R u56 Z3269 56),Z4074⟩⟩,⟨⟨Z180,(R u121 (R u91 Z1274 91) 121),(R u112 Z2468 112),Z3635⟩,⟨(R u43 Z516 43),(R u91 Z1580 91),(R u56 Z2664 56),Z3860⟩,⟨Z791,Z1842,(R u121 Z2941 121),Z3969⟩,⟨Z1034,(R u112 Z2042 112),Z3319,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4157,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1107 85),Z2223,Z3420⟩,⟨Z308,(R u28 Z1405 28),Z2541,Z3710⟩,⟨Z622,Z1646,(R u37 (R u21 Z2716 21) 37),Z3904⟩,⟨Z898,(R u101 Z1894 101),(R u57 Z3118 57),Z4019⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1167 85),(R u37 Z2284 37),Z3501⟩,⟨(R Z429 u41 41),Z1503,(R Z2615 u59 59),Z3753⟩,⟨Z710,(R u42 Z1723 42),Z2806,Z3927⟩,⟨(R Z957 u27 27),(R u101 Z1937 101),(R Z3234 u59 59),Z4043⟩⟩,⟨⟨Z154,Z1220,(R u43 Z2400 43),Z3563⟩,⟨(R u42 Z478 42),Z1544,Z2650,Z3816⟩,⟨(R Z772 u75 75),(R u43 Z1774 43),(R u56 Z2882 56),Z3954⟩,⟨(R u28 Z1006 28),(R u101 Z1987 101),Z3291,Z4079⟩⟩,⟨⟨Z184,Z1296,(R u112 Z2474 112),Z3652⟩,⟨(R u43 Z530 43),(R u91 Z1585 91),Z2675,Z3864⟩,⟨Z808,Z1859,(R u121 Z3026 121),Z3976⟩,⟨(R Z1039 u92 92),(R u112 Z2055 112),Z3325,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4161,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1111 85),(R u43 Z2231 43),Z3428⟩,⟨(R Z350 u69 69),(R u28 Z1409 28),(R Z2565 u58 58),Z3716⟩,⟨Z654,(R Z1655 u92 92),(R u101 (R u85 Z2742 85) 101),Z3911⟩,⟨Z920,(R u101 Z1901 101),(R u121 Z3138 121),Z4026⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1171 85),Z2329,Z3510⟩,⟨(R u65 Z450 65),Z1529,Z2624,Z3774⟩,⟨Z723,(R u42 Z1732 42),(R u56 Z2815 56),Z3934⟩,⟨(R u91 Z970 91),(R u101 Z1941 101),Z3246,(R Z4048 u62 62)⟩⟩,⟨⟨Z160,(R Z1231 u120 120),(R u112 Z2412 112),Z3608⟩,⟨Z488,Z1550,Z2655,Z3828⟩,⟨Z778,Z1797,(R u57 Z2925 57),(R Z3959 u62 62)⟩,⟨Z1018,(R u101 Z2000 101),Z3297,Z4089⟩⟩,⟨⟨Z190,Z1331,(R u112 Z2480 112),Z3658⟩,⟨(R u28 Z573 28),(R u91 Z1591 91),Z2682,Z3875⟩,⟨(R u112 Z813 112),Z1869,(R u121 (R u91 Z3038 91) 121),Z3981⟩,⟨(R u85 Z1060 85),(R (R u42 (R Z2138 u41 41) 42) u58 58),Z3331,Z4141⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
